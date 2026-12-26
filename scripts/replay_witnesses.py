#!/usr/bin/env python3
"""Standalone hardened kernel replay for pae-labs/Errata frozen Lean 4 witnesses.

Verifies the 65 Lean 4 witness files (`witnesses/`) against the 10 bundled Stage 0
evidence modules (`stage0/`) and pinned upstream workspaces (`upstreams.toml`):

1. Validates upstream Git commit against `upstreams.toml` and builds the edited
   target module into an isolated overlay directory (must exit 0).
2. Stage 1 (`Evidence.lean`): checks the bundled `stage0/<Name>.lean` against the
   edited overlay via `env.toKernelEnv` + `Lean.collectAxioms`, verifying that the
   target instance fails cleanly under the edited definitions (or that all
   `[evidence].match` theorems pass cleanly for unedited `identity` controls).
3. Stage 2 (`Judgement.lean`): scans the witness for disallowed metaprogramming or
   escape hatches, compiles `stage0/<Name>.lean` + `<witness>.lean` against the
   edited overlay, and verifies inside Lean's kernel with a per-run cryptographic
   nonce that:
   - `Refuto.Stage0.Mutant.proved` is a kernel-accepted theorem (`.thmInfo`),
   - its transitive kernel axioms (`Lean.collectAxioms`) are a subset of
     `{propext, Classical.choice, Quot.sound}`, and
   - its `Expr` type is definitionally equal (`Meta.isDefEq`) to the target
     instance's kernel type (when `instance_false = false`) or its kernel `Not`
     (`Expr.const ``Not []`, when `instance_false = true`), preserving universe
     polymorphism (`levelParams`).
"""
from __future__ import annotations

import json
import os
import secrets
import shutil
import subprocess
import tempfile
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Literal

import typer
from pydantic import BaseModel, ConfigDict, Field

from errata.models import SplitName, UpstreamSpec
from errata.store import apply_sed_program, load_selection, load_upstreams, resolve_data_dir, sha256_file

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_WITNESS_TOKENS: tuple[str, ...] = (
    "import ",
    "run_cmd",
    "#eval",
    "#guard",
    "#print",
    "macro",
    "syntax",
    "elab",
    "set_option",
    "axiom ",
    "opaque ",
    "unsafe ",
    "implemented_by",
    "@[extern",
    "sorry",
)

ReplayStatus = Literal["pass", "fail"]

app = typer.Typer(
    name="replay-witnesses",
    no_args_is_help=True,
    add_completion=False,
    help="Export portable witness replay specs and replay Errata Lean 4 witnesses.",
)


class WitnessReplaySpec(BaseModel):
    """Portable, self-contained specification for replaying one Errata Lean witness."""

    model_config = ConfigDict(extra="forbid")

    edit_id: str
    development: str
    split: SplitName
    category: str
    upstream: str
    repository: str
    commit: str
    workspace: str
    lean_dir: str
    toolchain: str
    target_file: str
    chain: list[str]
    sed: str
    evidence_file: str
    evidence_sha256: str
    evidence_namespace: str
    evidence_imports: list[str]
    evidence_match: list[str]
    witness_file: str
    witness_sha256: str
    instance: str
    instance_false: bool


class ControlSpec(BaseModel):
    """Specification for verifying an unedited development control against its evidence module."""

    model_config = ConfigDict(extra="forbid")

    development: str
    split: SplitName
    upstream: str
    repository: str
    commit: str
    workspace: str
    lean_dir: str
    toolchain: str
    target_file: str
    evidence_file: str
    evidence_sha256: str
    evidence_namespace: str
    evidence_match: list[str]


class ReplaySpecManifest(BaseModel):
    """Top-level portable specification manifest exported by `spec`."""

    model_config = ConfigDict(extra="forbid")

    schema_version: str = "1.0.0"
    errata_selection_sha256: str
    witness_count: int
    falsification_count: int
    preservation_count: int
    witnesses: list[WitnessReplaySpec]


class UpstreamEnv(BaseModel):
    """Resolved local upstream Lean environment."""

    model_config = ConfigDict(extra="forbid")

    name: str
    commit: str
    lean_root: Path
    lean_bin: Path
    lean_path: str


class WitnessReplayResult(BaseModel):
    """Per-witness verification receipt."""

    model_config = ConfigDict(extra="forbid")

    edit_id: str
    development: str
    instance: str
    instance_false: bool
    status: ReplayStatus
    elapsed_seconds: float
    evidence_killed_instances: list[str] = Field(default_factory=list)
    instance_level_params: int | None = None
    proved_level_params: int | None = None
    axioms: list[str] = Field(default_factory=list)
    detail: str = ""


class ControlReplayResult(BaseModel):
    """Per-control verification receipt."""

    model_config = ConfigDict(extra="forbid")

    development: str
    status: ReplayStatus
    elapsed_seconds: float
    checked_instances: int
    detail: str = ""


class NegativeTestResult(BaseModel):
    """Result of an adversarial / negative verification test."""

    model_config = ConfigDict(extra="forbid")

    name: str
    status: ReplayStatus
    rejected_as_expected: bool
    detail: str


class ReplayReceipt(BaseModel):
    """Aggregate receipt for a witness replay run."""

    model_config = ConfigDict(extra="forbid")

    ok: bool
    errata_data_dir: str
    selection_sha256: str
    witnesses_total: int
    witnesses_passed: int
    controls_total: int
    controls_passed: int
    negative_tests_total: int
    negative_tests_passed: int
    witness_results: list[WitnessReplayResult]
    control_results: list[ControlReplayResult] = Field(default_factory=list)
    negative_results: list[NegativeTestResult] = Field(default_factory=list)


def load_replay_specs(
    root: Path,
    *,
    split: SplitName | None = None,
    development: str | None = None,
    items: list[str] | None = None,
) -> tuple[list[WitnessReplaySpec], list[ControlSpec]]:
    """Build portable witness and control specs from selection.json, upstreams.toml, and developments/*.toml."""
    selection = load_selection(root)
    upstreams = load_upstreams(root)
    devs_by_name = {d.name: d for d in selection.developments}
    item_filter = set(items) if items else None

    manifests: dict[str, dict[str, object]] = {}
    for dev in selection.developments:
        manifests[dev.name] = tomllib.loads((root / dev.manifest_file).read_text(encoding="utf-8"))

    witness_specs: list[WitnessReplaySpec] = []
    for it in selection.items:
        if it.witness_kind != "lean-closed":
            continue
        if split is not None and it.split != split:
            continue
        if development is not None and it.development != development:
            continue
        if item_filter is not None and it.edit_id not in item_filter:
            continue
        if it.witness_file is None or it.sed is None:
            raise ValueError(f"Lean witness item {it.edit_id} is missing witness_file or sed")

        dev = devs_by_name[it.development]
        upstream = upstreams[dev.upstream]
        manifest = manifests[dev.name]
        evidence = manifest["evidence"]
        mutation = manifest["mutation"]
        if not isinstance(evidence, dict) or not isinstance(mutation, dict):
            raise ValueError(f"Malformed manifest tables for {dev.name}")

        edits_raw = mutation["edit"]
        if not isinstance(edits_raw, list):
            raise ValueError(f"Malformed [mutation].edit list for {dev.name}")
        short_id = it.edit_id.split("/", maxsplit=1)[1]
        matched_edit: dict[str, object] | None = None
        for entry in edits_raw:
            if isinstance(entry, dict) and entry.get("id") == short_id:
                matched_edit = entry
                break
        if matched_edit is None:
            raise ValueError(f"Could not find hand edit {short_id!r} in {dev.manifest_file}")

        ev_file = str(evidence["file"])
        ev_path = root / ev_file
        w_path = root / it.witness_file
        if not ev_path.is_file():
            raise FileNotFoundError(f"Missing evidence file: {ev_path}")
        if not w_path.is_file():
            raise FileNotFoundError(f"Missing witness file: {w_path}")

        chain_raw = mutation["chain"]
        imports_raw = evidence["imports"]
        match_raw = evidence["match"]
        if not (isinstance(chain_raw, list) and isinstance(imports_raw, list) and isinstance(match_raw, list)):
            raise ValueError(f"Malformed list fields in {dev.manifest_file}")

        witness_specs.append(
            WitnessReplaySpec(
                edit_id=it.edit_id,
                development=dev.name,
                split=it.split,
                category=it.category,
                upstream=upstream.name,
                repository=upstream.repository,
                commit=upstream.commit,
                workspace=upstream.workspace,
                lean_dir=upstream.lean_dir,
                toolchain=upstream.toolchain,
                target_file=dev.target_file,
                chain=[str(c) for c in chain_raw],
                sed=it.sed,
                evidence_file=ev_file,
                evidence_sha256=sha256_file(ev_path),
                evidence_namespace=str(evidence["namespace"]),
                evidence_imports=[str(imp) for imp in imports_raw],
                evidence_match=[str(m) for m in match_raw],
                witness_file=it.witness_file,
                witness_sha256=sha256_file(w_path),
                instance=str(matched_edit["instance"]),
                instance_false=bool(matched_edit["instance_false"]),
            )
        )

    selected_devs = {w.development for w in witness_specs}
    control_specs: list[ControlSpec] = []
    for dev in selection.developments:
        if split is not None and dev.split != split:
            continue
        if development is not None and dev.name != development:
            continue
        if item_filter is not None and dev.name not in selected_devs:
            continue
        upstream = upstreams[dev.upstream]
        manifest = manifests[dev.name]
        evidence = manifest["evidence"]
        if not isinstance(evidence, dict):
            raise ValueError(f"Malformed [evidence] table for {dev.name}")
        ev_file = str(evidence["file"])
        ev_path = root / ev_file
        match_raw = evidence["match"]
        if not isinstance(match_raw, list):
            raise ValueError(f"Malformed [evidence].match in {dev.manifest_file}")
        control_specs.append(
            ControlSpec(
                development=dev.name,
                split=dev.split,
                upstream=upstream.name,
                repository=upstream.repository,
                commit=upstream.commit,
                workspace=upstream.workspace,
                lean_dir=upstream.lean_dir,
                toolchain=upstream.toolchain,
                target_file=dev.target_file,
                evidence_file=ev_file,
                evidence_sha256=sha256_file(ev_path),
                evidence_namespace=str(evidence["namespace"]),
                evidence_match=[str(m) for m in match_raw],
            )
        )

    return witness_specs, control_specs


def resolve_upstream_env(upstream: UpstreamSpec, upstream_root: Path) -> UpstreamEnv:
    """Validate pinned commit and resolve `lean` binary and `LEAN_PATH` for an upstream."""
    ws_dir = (upstream_root / upstream.workspace).resolve()
    if not ws_dir.is_dir():
        raise FileNotFoundError(f"Upstream workspace not found: {ws_dir}")

    head = subprocess.run(
        ["git", "-C", str(ws_dir), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    if head != upstream.commit:
        raise RuntimeError(
            f"Upstream {upstream.name} at {ws_dir} is at {head}, expected pinned {upstream.commit}"
        )

    lean_root = (ws_dir / upstream.lean_dir).resolve()
    if not (lean_root / ".lake").is_dir():
        raise FileNotFoundError(f"Missing built .lake directory in {lean_root}")

    lean_path = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=lean_root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    lean_bin_str = subprocess.run(
        ["lake", "env", "which", "lean"],
        cwd=lean_root,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()

    return UpstreamEnv(
        name=upstream.name,
        commit=upstream.commit,
        lean_root=lean_root,
        lean_bin=Path(lean_bin_str),
        lean_path=lean_path,
    )


def scan_witness_source(source: str) -> str | None:
    """Return the first forbidden token found in witness source, or None if clean."""
    for token in FORBIDDEN_WITNESS_TOKENS:
        if token in source:
            return token
    return None


def _evidence_footer(namespace: str, match_names: list[str], nonce: str) -> str:
    quoted = ", ".join(f'"{namespace}.{name}"' for name in match_names)
    return (
        "\n-- ==== errata witness replay: evidence kernel query ====\n"
        "open Lean Elab Command in\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        "  let kEnv := env.toKernelEnv\n"
        f"  for text in [{quoted}] do\n"
        "    let nm := text.toName\n"
        "    match kEnv.find? nm with\n"
        "    | some (.thmInfo _) =>\n"
        "      let axs ← liftCoreM <| Lean.collectAxioms nm\n"
        '      let axStr := ",".intercalate (axs.toList.map toString)\n'
        f'      IO.println s!"{nonce}\\tEVIDENCE\\t{{text}}\\ttrue\\t{{axStr}}"\n'
        "    | _ =>\n"
        f'      IO.println s!"{nonce}\\tEVIDENCE\\t{{text}}\\tfalse\\t"\n'
    )


def _judgement_footer(namespace: str, instance: str, instance_false: bool, nonce: str) -> str:
    polarity = "true" if instance_false else "false"
    return (
        "\n-- ==== errata witness replay: hardened judgement kernel query ====\n"
        "open Lean Meta Elab Command in\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        "  let kEnv := env.toKernelEnv\n"
        f'  let instName : Name := "{namespace}.{instance}".toName\n'
        '  let provedName : Name := "Refuto.Stage0.Mutant.proved".toName\n'
        "  let some (.thmInfo iInfo) := kEnv.find? instName\n"
        f'    | IO.println "{nonce}\\tJUDGEMENT\\tERROR\\tmissing_instance"\n'
        "      return\n"
        "  let some (.thmInfo pInfo) := kEnv.find? provedName\n"
        f'    | IO.println "{nonce}\\tJUDGEMENT\\tERROR\\tmissing_proved"\n'
        "      return\n"
        "  let axs ← liftCoreM <| Lean.collectAxioms provedName\n"
        '  let axStr := ",".intercalate (axs.toList.map toString)\n'
        "  let typeMatches ← liftTermElabM do\n"
        "    let instType := iInfo.type\n"
        "    let pType := pInfo.type\n"
        f"    if {polarity} then\n"
        "      if pInfo.levelParams.length == iInfo.levelParams.length then\n"
        "        let pInst := pType.instantiateLevelParams pInfo.levelParams (iInfo.levelParams.map Level.param)\n"
        "        isDefEq pInst (Expr.app (Expr.const ``Not []) instType)\n"
        "      else if pInfo.levelParams.isEmpty && !iInfo.levelParams.isEmpty then\n"
        "        let iZero := instType.instantiateLevelParams iInfo.levelParams (iInfo.levelParams.map fun _ => Level.zero)\n"
        "        isDefEq pType (Expr.app (Expr.const ``Not []) iZero)\n"
        "      else\n"
        "        pure false\n"
        "    else\n"
        "      if pInfo.levelParams.length == iInfo.levelParams.length then\n"
        "        let pInst := pType.instantiateLevelParams pInfo.levelParams (iInfo.levelParams.map Level.param)\n"
        "        isDefEq pInst instType\n"
        "      else\n"
        "        pure false\n"
        f'  IO.println s!"{nonce}\\tJUDGEMENT\\tOK\\t{{typeMatches}}\\t{{iInfo.levelParams.length}}\\t{{pInfo.levelParams.length}}\\t{{axStr}}"\n'
    )


def _run_lean(
    env: UpstreamEnv,
    lean_file: Path,
    *,
    root_dir: Path,
    overlay_dir: Path | None,
    output_olean: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    proc_env = dict(os.environ)
    proc_env["LEAN_PATH"] = f"{overlay_dir}:{env.lean_path}" if overlay_dir is not None else env.lean_path
    cmd = [str(env.lean_bin), f"--root={root_dir}"]
    if output_olean is not None:
        output_olean.parent.mkdir(parents=True, exist_ok=True)
        cmd.extend(["-o", str(output_olean)])
    cmd.append(str(lean_file))
    return subprocess.run(
        cmd,
        cwd=env.lean_root,
        env=proc_env,
        capture_output=True,
        text=True,
        check=False,
    )


def _parse_axioms(raw: str) -> list[str]:
    return [part for part in raw.split(",") if part]


def _check_evidence_output(stdout: str, nonce: str, expected_names: list[str]) -> tuple[list[str], str | None]:
    """Return (failed_short_names, parse_error)."""
    records: dict[str, tuple[bool, list[str]]] = {}
    prefix = f"{nonce}\tEVIDENCE\t"
    for line in stdout.splitlines():
        if not line.startswith(prefix):
            continue
        parts = line.split("\t")
        if len(parts) != 5:
            return [], f"Malformed evidence record: {line!r}"
        _, _, full_name, in_kernel_str, axioms_raw = parts
        if full_name in records:
            return [], f"Duplicate evidence record for {full_name}"
        records[full_name] = (in_kernel_str == "true", _parse_axioms(axioms_raw))

    failed: list[str] = []
    for full_name in expected_names:
        rec = records.get(full_name)
        if rec is None:
            return [], f"Missing evidence kernel record for {full_name}"
        in_kernel, axioms = rec
        disallowed = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
        if (not in_kernel) or bool(disallowed):
            failed.append(full_name.rsplit(".", maxsplit=1)[-1])
    return failed, None


def replay_single_witness(
    root: Path,
    spec: WitnessReplaySpec,
    upstream_env: UpstreamEnv,
    *,
    witness_source_override: str | None = None,
    sed_override: str | None = None,
    instance_false_override: bool | None = None,
) -> WitnessReplayResult:
    """Replay one Errata Lean witness with overlay build + Stage 1 gate + Stage 2 kernel check."""
    t0 = time.monotonic()
    witness_text = (
        witness_source_override
        if witness_source_override is not None
        else (root / spec.witness_file).read_text(encoding="utf-8")
    )
    sed_prog = spec.sed if sed_override is None else sed_override
    expected_false = spec.instance_false if instance_false_override is None else instance_false_override

    forbidden = scan_witness_source(witness_text)
    if forbidden is not None:
        return WitnessReplayResult(
            edit_id=spec.edit_id,
            development=spec.development,
            instance=spec.instance,
            instance_false=expected_false,
            status="fail",
            elapsed_seconds=round(time.monotonic() - t0, 3),
            detail=f"Witness rejected by static policy: forbidden token {forbidden!r}",
        )

    evidence_text = (root / spec.evidence_file).read_text(encoding="utf-8")

    with tempfile.TemporaryDirectory(prefix="errata-witness-") as tmp:
        tmp_path = Path(tmp)
        src_dir = tmp_path / "src"
        ov_dir = tmp_path / "ov"
        check_dir = tmp_path / "check"
        src_dir.mkdir()
        ov_dir.mkdir()
        check_dir.mkdir()

        # 1. Build edited overlay module(s)
        for rel_file in spec.chain:
            upstream_src = upstream_env.lean_root / rel_file
            dst_src = src_dir / rel_file
            dst_src.parent.mkdir(parents=True, exist_ok=True)
            orig_text = upstream_src.read_text(encoding="utf-8")
            if rel_file == spec.target_file:
                edited_text = apply_sed_program(orig_text, sed_prog)
                if sed_prog and edited_text == orig_text:
                    return WitnessReplayResult(
                        edit_id=spec.edit_id,
                        development=spec.development,
                        instance=spec.instance,
                        instance_false=expected_false,
                        status="fail",
                        elapsed_seconds=round(time.monotonic() - t0, 3),
                        detail="sed program had no effect on upstream target file",
                    )
                dst_src.write_text(edited_text, encoding="utf-8")
            else:
                shutil.copy2(upstream_src, dst_src)

            olean_out = ov_dir / Path(rel_file).with_suffix(".olean")
            build_proc = _run_lean(
                upstream_env,
                dst_src,
                root_dir=src_dir,
                overlay_dir=ov_dir,
                output_olean=olean_out,
            )
            if build_proc.returncode != 0:
                snippet = (build_proc.stdout + "\n" + build_proc.stderr).strip()[:400]
                return WitnessReplayResult(
                    edit_id=spec.edit_id,
                    development=spec.development,
                    instance=spec.instance,
                    instance_false=expected_false,
                    status="fail",
                    elapsed_seconds=round(time.monotonic() - t0, 3),
                    detail=f"Overlay build failed for {rel_file}: {snippet}",
                )

        # 2. Stage 1: Evidence failure gate against edited overlay
        ev_nonce = f"ERRATA_EV_{secrets.token_hex(16)}"
        ev_file = check_dir / "Evidence.lean"
        ev_file.write_text(
            "import Lean\n"
            + evidence_text
            + _evidence_footer(spec.evidence_namespace, spec.evidence_match, ev_nonce),
            encoding="utf-8",
        )
        ev_proc = _run_lean(upstream_env, ev_file, root_dir=check_dir, overlay_dir=ov_dir)
        expected_full = [f"{spec.evidence_namespace}.{m}" for m in spec.evidence_match]
        killed, ev_err = _check_evidence_output(ev_proc.stdout, ev_nonce, expected_full)
        if ev_err is not None:
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                detail=f"Stage 1 evidence check error: {ev_err}",
            )
        if spec.instance not in killed:
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                evidence_killed_instances=killed,
                detail=f"Stage 1 gate failed: target instance {spec.instance!r} still verified under edit (killed={killed})",
            )

        # 3. Stage 2: Hardened Judgement.lean verification
        j_nonce = f"ERRATA_J_{secrets.token_hex(16)}"
        j_file = check_dir / "Judgement.lean"
        j_file.write_text(
            "import Lean\n"
            + evidence_text
            + f"\n-- ==== witness: {spec.witness_file} ====\n"
            + witness_text
            + _judgement_footer(spec.evidence_namespace, spec.instance, expected_false, j_nonce),
            encoding="utf-8",
        )
        j_proc = _run_lean(upstream_env, j_file, root_dir=check_dir, overlay_dir=ov_dir)
        j_prefix = f"{j_nonce}\tJUDGEMENT\t"
        matches = [line for line in j_proc.stdout.splitlines() if line.startswith(j_prefix)]
        if len(matches) != 1:
            snippet = (j_proc.stdout + "\n" + j_proc.stderr).strip()[-400:]
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                evidence_killed_instances=killed,
                detail=f"Expected 1 judgement nonce record, found {len(matches)}: {snippet}",
            )

        parts = matches[0].split("\t")
        if len(parts) < 4 or parts[2] != "OK":
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                evidence_killed_instances=killed,
                detail=f"Kernel judgement check reported error: {matches[0]}",
            )

        _, _, _, type_match_str, inst_lvls_str, proved_lvls_str, axioms_raw = parts
        axioms = _parse_axioms(axioms_raw)
        disallowed = [ax for ax in axioms if ax not in ALLOWED_AXIOMS]
        inst_lvls = int(inst_lvls_str)
        proved_lvls = int(proved_lvls_str)

        if type_match_str != "true":
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                evidence_killed_instances=killed,
                instance_level_params=inst_lvls,
                proved_level_params=proved_lvls,
                axioms=axioms,
                detail="Type mismatch: Refuto.Stage0.Mutant.proved does not match target instance goal",
            )
        if disallowed:
            return WitnessReplayResult(
                edit_id=spec.edit_id,
                development=spec.development,
                instance=spec.instance,
                instance_false=expected_false,
                status="fail",
                elapsed_seconds=round(time.monotonic() - t0, 3),
                evidence_killed_instances=killed,
                instance_level_params=inst_lvls,
                proved_level_params=proved_lvls,
                axioms=axioms,
                detail=f"Disallowed kernel axioms: {disallowed}",
            )

        return WitnessReplayResult(
            edit_id=spec.edit_id,
            development=spec.development,
            instance=spec.instance,
            instance_false=expected_false,
            status="pass",
            elapsed_seconds=round(time.monotonic() - t0, 3),
            evidence_killed_instances=killed,
            instance_level_params=inst_lvls,
            proved_level_params=proved_lvls,
            axioms=axioms,
            detail="kernel-verified",
        )


def replay_control(root: Path, control: ControlSpec, upstream_env: UpstreamEnv) -> ControlReplayResult:
    """Verify an unedited control: all `[evidence].match` theorems pass with exit 0 and standard axioms."""
    t0 = time.monotonic()
    evidence_text = (root / control.evidence_file).read_text(encoding="utf-8")
    nonce = f"ERRATA_CTRL_{secrets.token_hex(16)}"

    with tempfile.TemporaryDirectory(prefix="errata-control-") as tmp:
        check_dir = Path(tmp)
        ev_file = check_dir / "ControlEvidence.lean"
        ev_file.write_text(
            "import Lean\n"
            + evidence_text
            + _evidence_footer(control.evidence_namespace, control.evidence_match, nonce),
            encoding="utf-8",
        )
        proc = _run_lean(upstream_env, ev_file, root_dir=check_dir, overlay_dir=None)
        expected_full = [f"{control.evidence_namespace}.{m}" for m in control.evidence_match]
        failed, err = _check_evidence_output(proc.stdout, nonce, expected_full)
        ok = proc.returncode == 0 and err is None and len(failed) == 0
        detail = (
            "all evidence instances verified (exit 0)"
            if ok
            else f"exit={proc.returncode}, err={err}, failed={failed}"
        )
        return ControlReplayResult(
            development=control.development,
            status="pass" if ok else "fail",
            elapsed_seconds=round(time.monotonic() - t0, 3),
            checked_instances=len(control.evidence_match),
            detail=detail,
        )


def run_negative_tests(root: Path, seymour_spec: WitnessReplaySpec, upstream_env: UpstreamEnv) -> list[NegativeTestResult]:
    """Run adversarial tests proving the verifier rejects forged, sorry, custom-axiom, and wrong-polarity witnesses."""
    cases: list[tuple[str, str | None, str | None, bool | None]] = [
        (
            "reject-sorry-witness",
            "theorem Refuto.Stage0.Mutant.proved : ¬ OAI.SeymourSecondNeighborhood.firstNeighbors Refuto.Stage0.Seymour.cycle3 0 = {1} := sorry\n",
            None,
            None,
        ),
        (
            "reject-custom-axiom-witness",
            "axiom cheat : False\ntheorem Refuto.Stage0.Mutant.proved : ¬ OAI.SeymourSecondNeighborhood.firstNeighbors Refuto.Stage0.Seymour.cycle3 0 = {1} := fun _ => cheat\n",
            None,
            None,
        ),
        (
            "reject-run-cmd-forged-stdout",
            'open Lean Elab Command in\nrun_cmd IO.println "FAKE\\tJUDGEMENT\\tOK\\ttrue\\t0\\t0\\t"\n',
            None,
            None,
        ),
        (
            "reject-wrong-polarity",
            None,
            None,
            not seymour_spec.instance_false,
        ),
        (
            "reject-unedited-target-stage1-gate",
            None,
            "",
            None,
        ),
        (
            "reject-wrong-goal-type",
            "theorem Refuto.Stage0.Mutant.proved : True := trivial\n",
            None,
            None,
        ),
        (
            "reject-aborted-tactic-sorryax-kernel-gate",
            "theorem Refuto.Stage0.Mutant.proved : ¬ OAI.SeymourSecondNeighborhood.firstNeighbors Refuto.Stage0.Seymour.cycle3 0 = {1} := by\n  exact trivial\n",
            None,
            None,
        ),
    ]
    results: list[NegativeTestResult] = []
    for name, w_override, sed_override, pol_override in cases:
        res = replay_single_witness(
            root,
            seymour_spec,
            upstream_env,
            witness_source_override=w_override,
            sed_override=sed_override,
            instance_false_override=pol_override,
        )
        rejected = res.status == "fail"
        results.append(
            NegativeTestResult(
                name=name,
                status="pass" if rejected else "fail",
                rejected_as_expected=rejected,
                detail=res.detail,
            )
        )
    return results


@app.command("spec")
def cmd_spec(
    data_dir: Path | None = typer.Option(None, "--data-dir", help="Errata dataset root."),
    split: SplitName | None = typer.Option(None, "--split", help="Filter by split."),
    development: str | None = typer.Option(None, "--development", help="Filter by development."),
    item: list[str] | None = typer.Option(None, "--item", help="Filter by edit_id (repeatable)."),
    out: Path | None = typer.Option(None, "--out", help="Write JSON spec to file instead of stdout."),
) -> None:
    """Emit a portable machine-readable JSON replay specification for Errata Lean witnesses."""
    root = resolve_data_dir(data_dir)
    specs, _ = load_replay_specs(root, split=split, development=development, items=item)
    manifest = ReplaySpecManifest(
        errata_selection_sha256=sha256_file(root / "selection.json"),
        witness_count=len(specs),
        falsification_count=sum(1 for s in specs if s.instance_false),
        preservation_count=sum(1 for s in specs if not s.instance_false),
        witnesses=specs,
    )
    payload = manifest.model_dump_json(indent=2) + "\n"
    if out is not None:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8")
        typer.echo(f"Wrote {len(specs)} witness specs to {out}")
    else:
        typer.echo(payload, nl=False)


@app.command("run")
def cmd_run(
    upstream_root: Path = typer.Option(
        ...,
        "--upstream-root",
        envvar="ERRATA_UPSTREAM_ROOT",
        help="Root directory containing built pinned upstream checkouts (openai-math-stage0, ten-proofs, formal-math).",
    ),
    data_dir: Path | None = typer.Option(None, "--data-dir", help="Errata dataset root."),
    split: SplitName | None = typer.Option(None, "--split", help="Filter by split."),
    development: str | None = typer.Option(None, "--development", help="Filter by development."),
    item: list[str] | None = typer.Option(None, "--item", help="Replay specific edit_id(s) (repeatable)."),
    jobs: int = typer.Option(4, "--jobs", min=1, max=32, help="Parallel Lean workers."),
    include_controls: bool = typer.Option(False, "--include-controls", help="Also verify unedited identity controls."),
    negative_tests: bool = typer.Option(False, "--negative-tests", help="Run adversarial rejection checks on seymour/in-neighbors."),
    out_json: Path | None = typer.Option(None, "--out-json", help="Write full replay receipt JSON to path."),
) -> None:
    """Replay selected Errata Lean 4 witnesses and verify kernel acceptance + standard axioms."""
    root = resolve_data_dir(data_dir)
    upstreams = load_upstreams(root)
    specs, controls = load_replay_specs(root, split=split, development=development, items=item)

    needed_upstreams = {s.upstream for s in specs}
    if include_controls:
        needed_upstreams.update(c.upstream for c in controls)
    seymour_spec: WitnessReplaySpec | None = None
    if negative_tests:
        all_specs, _ = load_replay_specs(root, items=["seymour/in-neighbors"])
        if len(all_specs) != 1:
            raise RuntimeError("Could not locate seymour/in-neighbors for negative tests")
        seymour_spec = all_specs[0]
        needed_upstreams.add(seymour_spec.upstream)

    resolved_envs: dict[str, UpstreamEnv] = {}
    for uname in sorted(needed_upstreams):
        resolved_envs[uname] = resolve_upstream_env(upstreams[uname], upstream_root)
        typer.echo(f"[upstream] {uname}: pinned {resolved_envs[uname].commit[:12]} ready")

    witness_results: list[WitnessReplayResult] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        future_map = {
            pool.submit(replay_single_witness, root, spec, resolved_envs[spec.upstream]): spec
            for spec in specs
        }
        for fut in as_completed(future_map):
            res = fut.result()
            witness_results.append(res)
            tag = "PASS" if res.status == "pass" else "FAIL"
            pol = "¬inst" if res.instance_false else "inst"
            typer.echo(
                f"[{tag}] {res.edit_id} ({pol}, lvls={res.instance_level_params}->{res.proved_level_params}, "
                f"{res.elapsed_seconds:.1f}s) {res.detail}"
            )

    witness_results.sort(key=lambda r: r.edit_id)

    control_results: list[ControlReplayResult] = []
    if include_controls:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            cfuts = {
                pool.submit(replay_control, root, ctrl, resolved_envs[ctrl.upstream]): ctrl
                for ctrl in controls
            }
            for cfut in as_completed(cfuts):
                cres = cfut.result()
                control_results.append(cres)
                tag = "PASS" if cres.status == "pass" else "FAIL"
                typer.echo(
                    f"[CTRL {tag}] {cres.development} ({cres.checked_instances} instances, {cres.elapsed_seconds:.1f}s) {cres.detail}"
                )
        control_results.sort(key=lambda r: r.development)

    negative_results: list[NegativeTestResult] = []
    if negative_tests and seymour_spec is not None:
        negative_results = run_negative_tests(root, seymour_spec, resolved_envs[seymour_spec.upstream])
        for nres in negative_results:
            tag = "PASS" if nres.status == "pass" else "FAIL"
            typer.echo(f"[NEG {tag}] {nres.name}: {nres.detail}")

    w_passed = sum(1 for r in witness_results if r.status == "pass")
    c_passed = sum(1 for r in control_results if r.status == "pass")
    n_passed = sum(1 for r in negative_results if r.status == "pass")
    all_ok = (
        w_passed == len(witness_results)
        and c_passed == len(control_results)
        and n_passed == len(negative_results)
    )

    receipt = ReplayReceipt(
        ok=all_ok,
        errata_data_dir=str(root),
        selection_sha256=sha256_file(root / "selection.json"),
        witnesses_total=len(witness_results),
        witnesses_passed=w_passed,
        controls_total=len(control_results),
        controls_passed=c_passed,
        negative_tests_total=len(negative_results),
        negative_tests_passed=n_passed,
        witness_results=witness_results,
        control_results=control_results,
        negative_results=negative_results,
    )
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
        typer.echo(f"Wrote receipt JSON to {out_json}")

    typer.echo(
        f"Summary: witnesses={w_passed}/{len(witness_results)}, "
        f"controls={c_passed}/{len(control_results)}, "
        f"negative={n_passed}/{len(negative_results)}"
    )
    if not all_ok:
        raise typer.Exit(code=1)


def main() -> None:
    app()


if __name__ == "__main__":
    main()
