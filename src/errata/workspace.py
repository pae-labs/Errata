"""Isolated workspace checkout, Mathlib cache sharing, and Lean builds for Errata."""
from __future__ import annotations

import os
import shutil
import subprocess
import time
from pathlib import Path

from .models import CheckoutReceipt, SandboxMode, UpstreamSpec, VersionSide
from .store import apply_sed_program, find_item, load_selection, load_upstreams


def default_cache_dir() -> Path:
    """Return the user's Errata cache directory."""
    override = os.environ.get("ERRATA_CACHE_DIR")
    if override:
        return Path(override).expanduser().resolve()
    return (Path.home() / ".cache" / "errata").resolve()


def resolve_elan_home() -> Path:
    """Locate ELAN_HOME (from environment or ~/.elan)."""
    env_home = os.environ.get("ELAN_HOME")
    if env_home:
        return Path(env_home).expanduser().resolve()
    return (Path.home() / ".elan").resolve()


def env_with_elan() -> dict[str, str]:
    """Return an environment dictionary ensuring ELAN_HOME/bin is on PATH."""
    env = dict(os.environ)
    elan_bin = resolve_elan_home() / "bin"
    if elan_bin.is_dir():
        current_path = env.get("PATH", "")
        parts = current_path.split(os.pathsep) if current_path else []
        if str(elan_bin) not in parts:
            env["PATH"] = os.pathsep.join([str(elan_bin), *parts])
    return env


def require_command(name: str, env: dict[str, str] | None = None) -> str:
    """Resolve an executable on PATH or raise a clear actionable error."""
    found = shutil.which(name, path=(env or os.environ).get("PATH"))
    if found is None:
        raise RuntimeError(
            f"Required executable {name!r} was not found on PATH. "
            "Install git and Lean's toolchain manager elan first."
        )
    return found


def _commit_exists(repo_dir: Path, commit: str) -> bool:
    proc = subprocess.run(
        ["git", "-C", str(repo_dir), "cat-file", "-e", f"{commit}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode == 0


def _resolve_local_upstream_override(upstream: UpstreamSpec) -> Path | None:
    """Check ERRATA_UPSTREAM_ROOT for a pre-cloned local upstream workspace."""
    override_root = os.environ.get("ERRATA_UPSTREAM_ROOT")
    if not override_root:
        return None
    candidate = Path(override_root).expanduser().resolve() / upstream.workspace
    if (candidate / ".git").exists() and _commit_exists(candidate, upstream.commit):
        return candidate
    return None


def ensure_upstream_mirror(upstream: UpstreamSpec, cache_dir: Path | None = None) -> Path:
    """Ensure a local git checkout/mirror of upstream containing the pinned commit."""
    local_override = _resolve_local_upstream_override(upstream)
    if local_override is not None:
        return local_override

    root = cache_dir or default_cache_dir()
    mirror_dir = root / "upstreams" / upstream.workspace
    mirror_dir.parent.mkdir(parents=True, exist_ok=True)
    git_bin = require_command("git")

    if not mirror_dir.exists():
        subprocess.run(
            [git_bin, "clone", "--no-checkout", upstream.repository, str(mirror_dir)],
            check=True,
        )

    if not _commit_exists(mirror_dir, upstream.commit):
        subprocess.run(
            [git_bin, "-C", str(mirror_dir), "fetch", "--all", "--tags"],
            check=True,
        )

    if not _commit_exists(mirror_dir, upstream.commit):
        raise RuntimeError(
            f"Pinned commit {upstream.commit} not found in upstream {upstream.repository}."
        )
    return mirror_dir


def _copy_tree_reflink(src: Path, dst: Path) -> None:
    """Copy a directory tree using CoW reflinks when supported by the filesystem."""
    cp_bin = shutil.which("cp")
    if cp_bin is not None:
        proc = subprocess.run(
            [cp_bin, "-a", "--reflink=auto", str(src), str(dst)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            return
    shutil.copytree(src, dst, symlinks=True)


def _materialize_commit_tree(repo_dir: Path, commit: str, dest_dir: Path) -> None:
    """Export a history-free working tree of `commit` into `dest_dir`."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    git_bin = require_command("git")
    archive = subprocess.Popen(
        [git_bin, "-C", str(repo_dir), "archive", "--format=tar", commit],
        stdout=subprocess.PIPE,
    )
    assert archive.stdout is not None
    extract = subprocess.Popen(
        ["tar", "-xf", "-", "-C", str(dest_dir)],
        stdin=archive.stdout,
    )
    archive.stdout.close()
    extract_rc = extract.wait()
    archive_rc = archive.wait()
    if archive_rc != 0 or extract_rc != 0:
        raise RuntimeError(
            f"Failed to export commit {commit} from {repo_dir} (git={archive_rc}, tar={extract_rc})"
        )


def _resolve_sandbox(mode: SandboxMode) -> str:
    if mode == "none":
        return "none"
    bwrap = shutil.which("bwrap")
    if bwrap is not None:
        return "bwrap"
    if mode == "bwrap":
        raise RuntimeError("Requested --sandbox bwrap, but `bwrap` was not found on PATH.")
    return "none"


def _run_lake_build(lean_root: Path, module_name: str, *, sandbox: str) -> None:
    """Run `lake build <module_name>` inside optional networkless bubblewrap."""
    env = env_with_elan()
    lake_bin = require_command("lake", env)
    cmd: list[str]
    if sandbox == "bwrap":
        bwrap_bin = require_command("bwrap", env)
        cmd = [
            bwrap_bin,
            "--ro-bind",
            "/",
            "/",
            "--dev",
            "/dev",
            "--proc",
            "/proc",
            "--tmpfs",
            "/tmp",
            "--bind",
            str(lean_root),
            str(lean_root),
            "--unshare-net",
            "--chdir",
            str(lean_root),
            lake_bin,
            "build",
            module_name,
        ]
    else:
        cmd = [lake_bin, "build", module_name]
    subprocess.run(cmd, cwd=lean_root, env=env, check=True)


def warmup_upstreams(
    data_dir: Path,
    *,
    upstream_filter: str | None = None,
    fetch_mathlib_cache: bool = True,
    cache_dir: Path | None = None,
) -> list[str]:
    """Fetch pinned upstream repositories and optionally warm shared .lake Mathlib caches."""
    upstreams = load_upstreams(data_dir)
    root = cache_dir or default_cache_dir()
    warmed: list[str] = []

    for name, spec in upstreams.items():
        if upstream_filter is not None and name != upstream_filter:
            continue
        repo_dir = ensure_upstream_mirror(spec, cache_dir=root)
        if fetch_mathlib_cache:
            lake_cache_base = root / "lake-bases" / name
            if not (lake_cache_base / ".lake").is_dir():
                tmp_dir = lake_cache_base.with_suffix(".preparing")
                if tmp_dir.exists():
                    shutil.rmtree(tmp_dir)
                _materialize_commit_tree(repo_dir, spec.commit, tmp_dir)
                lean_root = (tmp_dir / spec.lean_dir).resolve()
                env = env_with_elan()
                lake_bin = require_command("lake", env)
                subprocess.run([lake_bin, "exe", "cache", "get"], cwd=lean_root, env=env, check=True)
                lake_cache_base.parent.mkdir(parents=True, exist_ok=True)
                if lake_cache_base.exists():
                    shutil.rmtree(lake_cache_base)
                shutil.move(str(lean_root), str(lake_cache_base))
                if tmp_dir.exists():
                    shutil.rmtree(tmp_dir)
        warmed.append(name)
    return warmed


def checkout_edit(
    data_dir: Path,
    edit_id: str,
    workspace: Path,
    *,
    side: VersionSide = "edited",
    build: bool = True,
    sandbox_mode: SandboxMode = "auto",
    cache_dir: Path | None = None,
) -> CheckoutReceipt:
    """Materialize an isolated, history-free Lean 4 workspace for one Errata item."""
    started = time.monotonic()
    selection = load_selection(data_dir)
    upstreams = load_upstreams(data_dir)
    item, dev = find_item(selection, edit_id)
    upstream = upstreams[dev.upstream]

    dest = workspace.expanduser().resolve()
    if dest.exists() and any(dest.iterdir()):
        raise FileExistsError(f"Target workspace directory is not empty: {dest}")

    root = cache_dir or default_cache_dir()
    repo_dir = ensure_upstream_mirror(upstream, cache_dir=root)
    _materialize_commit_tree(repo_dir, upstream.commit, dest)
    lean_root = (dest / upstream.lean_dir).resolve()

    # Reuse warmed .lake cache (or local upstream's .lake) via CoW reflink when building
    if build:
        cached_lake = root / "lake-bases" / upstream.name / ".lake"
        local_lake = repo_dir / upstream.lean_dir / ".lake"
        if cached_lake.is_dir() and not (lean_root / ".lake").exists():
            _copy_tree_reflink(cached_lake, lean_root / ".lake")
        elif local_lake.is_dir() and not (lean_root / ".lake").exists():
            _copy_tree_reflink(local_lake, lean_root / ".lake")

    # Apply planted sed mutation if checking out the edited side
    if side == "edited" and item.sed:
        target_path = lean_root / item.target_file
        original = target_path.read_text(encoding="utf-8")
        mutated = apply_sed_program(original, item.sed)
        if mutated == original:
            raise RuntimeError(f"sed edit had no effect on {target_path} for {edit_id}")
        target_path.write_text(mutated, encoding="utf-8")

    resolved_sandbox = _resolve_sandbox(sandbox_mode)
    if build:
        # Derive Lean module name from target_file (strip .lean, replace / with .)
        rel_no_ext = item.target_file[:-5] if item.target_file.endswith(".lean") else item.target_file
        target_module = rel_no_ext.replace("/", ".")
        _run_lake_build(lean_root, target_module, sandbox=resolved_sandbox)

    elapsed = round(time.monotonic() - started, 3)
    receipt = CheckoutReceipt(
        edit_id=item.edit_id,
        development=dev.name,
        split=item.split,
        side=side,
        upstream=upstream.name,
        commit=upstream.commit,
        toolchain=upstream.toolchain,
        target_file=item.target_file,
        workspace=str(dest),
        lean_root=str(lean_root),
        built=build,
        sandbox=resolved_sandbox,
        elapsed_seconds=elapsed,
    )
    (dest / ".errata.json").write_text(receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return receipt
