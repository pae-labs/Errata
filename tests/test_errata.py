"""Tests for the standalone Errata benchmark package and CLI."""
from __future__ import annotations

import json
import tomllib
from pathlib import Path

from typer.testing import CliRunner

from errata.cli import app
from errata.review import build_review_packet, render_interactive_html, write_review_packet
from errata.store import get_edit_detail, list_edits, load_selection, resolve_data_dir, verify_dataset

runner = CliRunner()


def test_verify_dataset_passes() -> None:
    root = resolve_data_dir()
    report = verify_dataset(root)
    assert report.ok, f"verify errors: {report.errors}"
    assert report.developments_checked == 10
    assert report.items_checked == 110
    assert report.sed_edits_verified == 100
    assert report.reference_suites_checked >= 1


def test_selection_frozen_counts() -> None:
    root = resolve_data_dir()
    sel = load_selection(root)
    assert sel.summary.developments_total == 10
    assert sel.summary.developments_calibration == 2
    assert sel.summary.developments_evaluation == 8
    assert sel.summary.planted_edits_total == 100
    assert sel.summary.planted_edits_calibration == 31
    assert sel.summary.planted_edits_evaluation == 69
    assert sel.summary.controls_total == 10
    assert sel.summary.evaluation_categories.instance_falsifying == 51
    assert sel.summary.evaluation_categories.theorem_equivalent == 13
    assert sel.summary.evaluation_categories.non_equivalent_range_preserving == 5
    assert sel.summary.evaluation_lean_witnessed_instance_falsifying == 48
    assert sel.summary.evaluation_analytical_instance_falsifying == 3


def test_list_and_info_diff() -> None:
    root = resolve_data_dir()
    eval_rows = list_edits(root, split="evaluation")
    assert len(eval_rows) == 77
    detail = get_edit_detail(root, "ramsey/clique-size-four", include_diff=True)
    assert detail.item.category == "instance-falsifying"
    assert detail.diff is not None
    assert "-  " in detail.diff or "- " in detail.diff or "CliqueFree 4" in detail.diff


def test_blind_review_packet_has_zero_leakage(tmp_path: Path) -> None:
    root = resolve_data_dir()
    key_path = tmp_path / "private-key.json"
    out_dir = tmp_path / "packet"
    packet, written = write_review_packet(
        root,
        out_dir,
        scope="track2-packet",
        blind=True,
        seed=42424242,
        emit_key=key_path,
    )
    assert packet.card_count == 45
    assert packet.reference_card_count == 8
    assert packet.packet_id.startswith("errata-blind-")
    assert "42424242" not in packet.packet_id
    assert len(written) == 4
    assert (out_dir / "index.html").is_file()
    assert (out_dir / "review-cards.md").is_file()
    assert (out_dir / "packet.json").is_file()

    # Check that private key covers 100% of boundary strata (13 + 5 + 3 = 21) + 20 witnessed + 4 controls
    key_rows = json.loads(key_path.read_text(encoding="utf-8"))
    assert len(key_rows) == 45
    strata_counts: dict[str, int] = {}
    for row in key_rows:
        strata_counts[row["stratum"]] = strata_counts.get(row["stratum"], 0) + 1
    assert strata_counts["boundary-theorem-equivalent"] == 13
    assert strata_counts["boundary-range-preserving"] == 5
    assert strata_counts["boundary-analytical-zeta23"] == 3
    assert strata_counts["stratified-witnessed-instance-falsifying"] == 20
    assert strata_counts["stratified-unedited-control"] == 4

    # Verify zero answer-key, seed, edit_id, or control-label leakage in blind packet JSON
    packet_text = (out_dir / "packet.json").read_text(encoding="utf-8")
    assert "42424242" not in packet_text
    assert "boundary-theorem-equivalent" not in packet_text
    assert "boundary-range-preserving" not in packet_text
    assert "boundary-analytical-zeta23" not in packet_text
    assert "stratified-witnessed-instance-falsifying" not in packet_text
    assert "stratified-unedited-control" not in packet_text
    assert "witness_file" not in packet_text
    assert "no textual change" not in packet_text
    assert "Refuto.Stage0." not in packet_text
    assert "stage0/" not in packet_text
    for row in key_rows:
        assert row["edit_id"] not in packet_text
    for card in packet.cards:
        assert card.stratum == "blind"
        assert card.card_id.startswith("CARD-")
        if card.original_source == card.edited_source:
            assert card.unified_diff == ""

    # Verify interactive HTML embeds paper theme & light mode
    html_text = render_interactive_html(packet)
    assert "--paper-bg: #fdfcf9;" in html_text
    assert "Export Audit JSON" in html_text
    assert "Refuto.Stage0." not in html_text
    assert "stage0/" not in html_text


def test_cli_smoke() -> None:
    res = runner.invoke(app, ["verify", "--json"])
    assert res.exit_code == 0, res.stdout
    data = json.loads(res.stdout)
    assert data["ok"] is True

    res_list = runner.invoke(app, ["list", "--split", "evaluation", "--category", "theorem-equivalent", "--json"])
    assert res_list.exit_code == 0
    rows = json.loads(res_list.stdout)
    assert len(rows) == 13

    res_info = runner.invoke(app, ["info", "non-sofic/multiplicative-nonstrict", "--diff"])
    assert res_info.exit_code == 0
    assert "theorem-equivalent" in res_info.stdout


def test_single_item_blind_review() -> None:
    root = resolve_data_dir()
    packet, key = build_review_packet(root, edit_id="zeta23/window-right-open", blind=True)
    assert packet.card_count == 1
    assert packet.packet_id.startswith("errata-blind-")
    assert "window-right-open" not in packet.packet_id
    assert "zeta23" not in packet.packet_id
    assert packet.cards[0].card_id == "CARD-001"
    assert key[0]["edit_id"] == "zeta23/window-right-open"


def test_stage0_evidence_files_bundled_and_linked() -> None:
    root = resolve_data_dir()
    sel = load_selection(root)
    sums_paths = {
        line.split("  ", maxsplit=1)[1]
        for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        if line.strip()
    }
    lean_items = [it for it in sel.items if it.witness_kind == "lean-closed"]
    assert len(lean_items) == 65
    polarity_counts = {True: 0, False: 0}
    for dev in sel.developments:
        manifest = tomllib.loads((root / dev.manifest_file).read_text(encoding="utf-8"))
        ev_file = str(manifest["evidence"]["file"])
        assert ev_file.startswith("stage0/")
        assert (root / ev_file).is_file(), f"Missing bundled evidence file: {ev_file}"
        assert ev_file in sums_paths, f"Evidence file missing from SHA256SUMS: {ev_file}"
        edits_by_id = {str(e["id"]): e for e in manifest["mutation"]["edit"]}
        for it in lean_items:
            if it.development != dev.name:
                continue
            short_id = it.edit_id.split("/", maxsplit=1)[1]
            edit = edits_by_id[short_id]
            assert isinstance(edit.get("instance"), str) and edit["instance"]
            assert isinstance(edit.get("proof"), str) and edit["proof"]
            polarity_counts[bool(edit["instance_false"])] += 1
    assert polarity_counts == {True: 60, False: 5}


def test_replay_script_spec_export(tmp_path: Path) -> None:
    import subprocess
    import sys

    root = resolve_data_dir()
    out_spec = tmp_path / "witness-spec.json"
    proc = subprocess.run(
        [sys.executable, str(root / "scripts" / "replay_witnesses.py"), "spec", "--out", str(out_spec)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "Wrote 65 witness specs" in proc.stdout
    data = json.loads(out_spec.read_text(encoding="utf-8"))
    assert data["witness_count"] == 65
    assert data["falsification_count"] == 60
    assert data["preservation_count"] == 5
    assert len(data["witnesses"]) == 65
