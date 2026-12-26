"""Dataset loading, diff computation, and SHA256SUMS integrity verification for Errata."""
from __future__ import annotations

import difflib
import hashlib
import os
import subprocess
import tomllib
from pathlib import Path

from .models import (
    DevelopmentRecord,
    EditCategory,
    EditDetail,
    EditItem,
    EditSource,
    ListedEdit,
    ReferenceSuiteManifest,
    SelectionManifest,
    SplitName,
    UpstreamSpec,
    VerifyReport,
)


def sha256_file(path: Path) -> str:
    """Compute the lowercase hex SHA-256 digest of a file."""
    hasher = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def resolve_data_dir(override: Path | None = None) -> Path:
    """Locate the Errata dataset root (override, env, CWD/parents, or bundled wheel data)."""
    if override is not None:
        resolved = override.expanduser().resolve()
        if not (resolved / "selection.json").is_file():
            raise FileNotFoundError(f"selection.json not found in {resolved}")
        return resolved

    env_dir = os.environ.get("ERRATA_DATA_DIR")
    if env_dir:
        resolved = Path(env_dir).expanduser().resolve()
        if (resolved / "selection.json").is_file():
            return resolved

    cwd = Path.cwd().resolve()
    for candidate in (cwd, *cwd.parents):
        if (candidate / "selection.json").is_file() and (candidate / "upstreams.toml").is_file():
            return candidate
        nested = candidate / "datasets" / "errata"
        if (nested / "selection.json").is_file() and (nested / "upstreams.toml").is_file():
            return nested

    pkg_root = Path(__file__).resolve().parent
    repo_root = pkg_root.parent.parent
    if (repo_root / "selection.json").is_file() and (repo_root / "upstreams.toml").is_file():
        return repo_root

    bundled = pkg_root / "_bundled_data"
    if (bundled / "selection.json").is_file():
        return bundled

    raise FileNotFoundError(
        "Could not locate Errata dataset directory. Pass --data-dir or set ERRATA_DATA_DIR."
    )


def load_selection(root: Path) -> SelectionManifest:
    """Load and validate selection.json."""
    return SelectionManifest.model_validate_json((root / "selection.json").read_text(encoding="utf-8"))


def load_upstreams(root: Path) -> dict[str, UpstreamSpec]:
    """Load and validate upstreams.toml."""
    raw = tomllib.loads((root / "upstreams.toml").read_text(encoding="utf-8"))
    result: dict[str, UpstreamSpec] = {}
    for name, table in raw.items():
        if not isinstance(table, dict):
            raise ValueError(f"Expected table for upstream {name!r} in upstreams.toml")
        result[name] = UpstreamSpec(
            name=name,
            repository=str(table["repository"]),
            commit=str(table["commit"]),
            workspace=str(table["workspace"]),
            lean_dir=str(table["lean_dir"]),
            toolchain=str(table["toolchain"]),
        )
    return result


def load_reference_suite(root: Path, suite_id: str = "v1-claude-blind-56") -> ReferenceSuiteManifest:
    """Load and validate a versioned blind reference suite manifest."""
    manifest_path = root / "references" / suite_id / "manifest.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Reference suite {suite_id!r} not found at {manifest_path}")
    return ReferenceSuiteManifest.model_validate_json(manifest_path.read_text(encoding="utf-8"))


def apply_sed_program(source_text: str, sed_program: str | None) -> str:
    """Apply a POSIX sed mutation program to source_text, returning the edited text."""
    if not sed_program:
        return source_text
    proc = subprocess.run(
        ["sed", sed_program],
        input=source_text,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout


def render_edit_sources(root: Path, dev: DevelopmentRecord, item: EditItem) -> tuple[str, str, str]:
    """Return (original_source, edited_source, unified_diff) for an Errata item."""
    snap_path = root / dev.snapshot_file
    original = snap_path.read_text(encoding="utf-8")
    edited = apply_sed_program(original, item.sed)
    diff_lines = list(
        difflib.unified_diff(
            original.splitlines(keepends=True),
            edited.splitlines(keepends=True),
            fromfile=f"a/{dev.target_file}",
            tofile=f"b/{dev.target_file}",
            n=4,
        )
    )
    unified = "".join(diff_lines)
    return original, edited, unified


def find_item(selection: SelectionManifest, edit_id: str) -> tuple[EditItem, DevelopmentRecord]:
    """Look up an item and its development by `<dev>/<short-id>` edit_id."""
    devs = {d.name: d for d in selection.developments}
    for item in selection.items:
        if item.edit_id == edit_id:
            return item, devs[item.development]
    raise KeyError(f"Unknown Errata edit id: {edit_id!r}")


def list_edits(
    root: Path,
    *,
    split: SplitName | None = None,
    development: str | None = None,
    category: EditCategory | None = None,
    source: EditSource | None = None,
) -> list[ListedEdit]:
    """List Errata items matching optional filters."""
    selection = load_selection(root)
    devs = {d.name: d for d in selection.developments}
    rows: list[ListedEdit] = []
    for item in selection.items:
        if split is not None and item.split != split:
            continue
        if development is not None and item.development != development:
            continue
        if category is not None and item.category != category:
            continue
        if source is not None and item.source != source:
            continue
        dev = devs[item.development]
        rows.append(
            ListedEdit(
                edit_id=item.edit_id,
                development=item.development,
                split=item.split,
                source=item.source,
                category=item.category,
                upstream=dev.upstream,
                toolchain=dev.toolchain,
                witness_kind=item.witness_kind,
                target_file=item.target_file,
            )
        )
    return rows


def get_edit_detail(root: Path, edit_id: str, *, include_diff: bool = False) -> EditDetail:
    """Return detailed metadata and optional unified diff for a single edit."""
    selection = load_selection(root)
    upstreams = load_upstreams(root)
    item, dev = find_item(selection, edit_id)
    upstream = upstreams[dev.upstream]
    diff_text: str | None = None
    if include_diff:
        _, _, diff_text = render_edit_sources(root, dev, item)
    return EditDetail(item=item, development=dev, upstream=upstream, diff=diff_text)


def compute_checksums(root: Path) -> list[tuple[str, str]]:
    """Return sorted (sha256, relative_posix_path) for all frozen dataset files."""
    targets: list[Path] = []
    for single in ("upstreams.toml", "selection.json", "LICENSE", "NOTICE"):
        p = root / single
        if p.is_file():
            targets.append(p)
    for folder in ("developments", "snapshots", "stage0", "witnesses", "references"):
        base = root / folder
        if base.is_dir():
            for path in sorted(base.rglob("*")):
                if path.is_file():
                    targets.append(path)
    entries: list[tuple[str, str]] = []
    for path in sorted(targets, key=lambda p: p.relative_to(root).as_posix()):
        rel = path.relative_to(root).as_posix()
        entries.append((sha256_file(path), rel))
    return entries


def write_checksums(root: Path) -> Path:
    """Write SHA256SUMS for all frozen dataset files in root."""
    out = root / "SHA256SUMS"
    lines = [f"{digest}  {rel}" for digest, rel in compute_checksums(root)]
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out


def verify_dataset(root: Path) -> VerifyReport:
    """Verify SHA256SUMS, selection.json invariants, sed edits, witnesses, and reference suites."""
    errors: list[str] = []
    selection_path = root / "selection.json"
    selection_digest = sha256_file(selection_path)
    selection = load_selection(root)
    upstreams = load_upstreams(root)

    # 1. Verify SHA256SUMS
    sums_path = root / "SHA256SUMS"
    checksum_count = 0
    if not sums_path.is_file():
        errors.append("Missing SHA256SUMS file.")
    else:
        for line_no, raw_line in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), start=1):
            if not raw_line.strip():
                continue
            parts = raw_line.split("  ", maxsplit=1)
            if len(parts) != 2:
                errors.append(f"Malformed SHA256SUMS line {line_no}: {raw_line!r}")
                continue
            expected, rel = parts
            target = root / rel
            if not target.is_file():
                errors.append(f"SHA256SUMS target missing: {rel}")
                continue
            actual = sha256_file(target)
            if actual != expected:
                errors.append(f"SHA256 mismatch for {rel}: expected {expected}, got {actual}")
            checksum_count += 1

    # 2. Verify developments, snapshots, and upstreams
    devs = {d.name: d for d in selection.developments}
    for dev in selection.developments:
        if dev.upstream not in upstreams:
            errors.append(f"Development {dev.name} references unknown upstream {dev.upstream!r}")
        snap = root / dev.snapshot_file
        if not snap.is_file():
            errors.append(f"Missing snapshot file for {dev.name}: {dev.snapshot_file}")
        elif sha256_file(snap) != dev.snapshot_sha256:
            errors.append(f"Snapshot SHA256 mismatch for {dev.name}: {dev.snapshot_file}")
        if not (root / dev.manifest_file).is_file():
            errors.append(f"Missing development manifest: {dev.manifest_file}")
        else:
            manifest_raw = tomllib.loads((root / dev.manifest_file).read_text(encoding="utf-8"))
            evidence_table = manifest_raw.get("evidence")
            if isinstance(evidence_table, dict) and isinstance(evidence_table.get("file"), str):
                ev_rel = evidence_table["file"]
                if not (root / ev_rel).is_file():
                    errors.append(f"Missing evidence file for {dev.name}: {ev_rel}")

    # 3. Verify every item's sed mutation and witness
    sed_verified = 0
    witnesses_checked = 0
    for item in selection.items:
        item_dev = devs.get(item.development)
        if item_dev is None:
            errors.append(f"Item {item.edit_id} references unknown development {item.development!r}")
            continue
        if item.source != "identity":
            if not item.sed:
                errors.append(f"Non-identity item {item.edit_id} missing sed program")
            else:
                try:
                    orig, edited, _ = render_edit_sources(root, item_dev, item)
                    if orig == edited:
                        errors.append(f"sed edit had no effect on snapshot: {item.edit_id}")
                    else:
                        sed_verified += 1
                except subprocess.CalledProcessError as exc:
                    errors.append(f"sed failed on {item.edit_id}: {exc.stderr.strip()}")
        if item.witness_file is not None:
            wpath = root / item.witness_file
            if not wpath.is_file():
                errors.append(f"Missing witness file for {item.edit_id}: {item.witness_file}")
            else:
                witnesses_checked += 1

    # 4. Verify reference suites
    suites_checked = 0
    refs_dir = root / "references"
    if refs_dir.is_dir():
        for suite_dir in sorted(p for p in refs_dir.iterdir() if p.is_dir()):
            mpath = suite_dir / "manifest.json"
            if not mpath.is_file():
                continue
            suite = load_reference_suite(root, suite_dir.name)
            for entry in suite.entries:
                fpath = root / entry.file
                if not fpath.is_file():
                    errors.append(f"Missing reference file: {entry.file}")
                elif sha256_file(fpath) != entry.sha256:
                    errors.append(f"Reference SHA256 mismatch: {entry.file}")
            suites_checked += 1

    return VerifyReport(
        ok=len(errors) == 0,
        data_dir=str(root),
        selection_sha256=selection_digest,
        checksum_files_checked=checksum_count,
        developments_checked=len(selection.developments),
        items_checked=len(selection.items),
        sed_edits_verified=sed_verified,
        witnesses_checked=witnesses_checked,
        reference_suites_checked=suites_checked,
        errors=errors,
    )
