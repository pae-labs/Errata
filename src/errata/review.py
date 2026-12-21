"""Verdict-free blind review card and interactive paper-theme HTML generator for Errata."""
from __future__ import annotations

import html
import json
import random
import secrets
from pathlib import Path

from .models import (
    BlindReviewCard,
    BlindReviewPacket,
    DevelopmentRecord,
    EditItem,
    ReferenceFidelityCard,
    ReviewScope,
)
from .store import find_item, load_reference_suite, load_selection, render_edit_sources

DEFAULT_PACKET_SEED: int = 20261214


def _select_track2_items(
    items: list[EditItem],
    *,
    seed: int,
) -> list[tuple[EditItem, str]]:
    """Select the Track 2 human audit packet (edge-complete + stratified witnessed + controls).

    Includes:
    - 100% of evaluation theorem-equivalent edits (13)
    - 100% of evaluation non-equivalent-range-preserving edits (5)
    - 100% of evaluation analytical zeta23 instance-falsifying edits (3)
    - Stratified sample of 20 mechanically witnessed evaluation instance-falsifying edits
    - Stratified sample of 4 unedited evaluation identity controls
    Total: 45 edit cards across all 8 evaluation developments.
    """
    eval_items = [it for it in items if it.split == "evaluation"]
    rng = random.Random(seed)

    selected: list[tuple[EditItem, str]] = []

    # 1. Edge-complete boundary strata (21 items)
    for it in eval_items:
        if it.category == "theorem-equivalent":
            selected.append((it, "boundary-theorem-equivalent"))
        elif it.category == "non-equivalent-range-preserving":
            selected.append((it, "boundary-range-preserving"))
        elif it.category == "instance-falsifying" and it.witness_kind == "analytical":
            selected.append((it, "boundary-analytical-zeta23"))

    # 2. Stratified sample of 20 witnessed instance-falsifying edits across all 8 evaluation devs
    by_dev: dict[str, list[EditItem]] = {}
    for it in eval_items:
        if it.category == "instance-falsifying" and it.witness_kind == "lean-closed":
            by_dev.setdefault(it.development, []).append(it)

    witnessed_sample: list[EditItem] = []
    # First take up to 2 per development (8 * 2 = 16, or fewer if a dev has <2)
    leftovers: list[EditItem] = []
    for dev in sorted(by_dev):
        pool = list(by_dev[dev])
        rng.shuffle(pool)
        take = min(2, len(pool))
        witnessed_sample.extend(pool[:take])
        leftovers.extend(pool[take:])

    # Top up to 20 from remaining witnessed items deterministically
    rng.shuffle(leftovers)
    need = max(0, 20 - len(witnessed_sample))
    witnessed_sample.extend(leftovers[:need])
    for it in witnessed_sample:
        selected.append((it, "stratified-witnessed-instance-falsifying"))

    # 3. Stratified sample of 4 unedited controls
    controls = [it for it in eval_items if it.source == "identity"]
    rng.shuffle(controls)
    for it in controls[:4]:
        selected.append((it, "stratified-unedited-control"))

    return selected


def build_review_packet(
    root: Path,
    *,
    edit_id: str | None = None,
    scope: ReviewScope = "track2-packet",
    blind: bool = True,
    suite_id: str = "v1-claude-blind-56",
    seed: int | None = None,
) -> tuple[BlindReviewPacket, list[dict[str, str]]]:
    """Build a BlindReviewPacket and a separate private key mapping (card_id -> edit_id/category)."""
    selection = load_selection(root)
    devs: dict[str, DevelopmentRecord] = {d.name: d for d in selection.developments}
    effective_seed = (
        seed
        if seed is not None
        else (secrets.randbelow(2**31) if blind else DEFAULT_PACKET_SEED)
    )

    chosen: list[tuple[EditItem, str]]
    if edit_id is not None:
        item, _ = find_item(selection, edit_id)
        chosen = [(item, "single-item")]
        packet_id = (
            f"errata-blind-{secrets.token_hex(4)}"
            if blind
            else f"errata-single-{item.development}-{item.short_id}"
        )
    elif scope == "track2-packet":
        chosen = _select_track2_items(selection.items, seed=effective_seed)
        packet_id = (
            f"errata-blind-{secrets.token_hex(4)}"
            if blind
            else f"errata-track2-s{effective_seed}"
        )
    elif scope == "evaluation":
        chosen = [(it, it.split) for it in selection.items if it.split == "evaluation"]
        packet_id = (
            f"errata-blind-{secrets.token_hex(4)}"
            if blind
            else f"errata-evaluation-s{effective_seed}"
        )
    elif scope == "calibration":
        chosen = [(it, it.split) for it in selection.items if it.split == "calibration"]
        packet_id = (
            f"errata-blind-{secrets.token_hex(4)}"
            if blind
            else f"errata-calibration-s{effective_seed}"
        )
    else:
        chosen = [(it, it.split) for it in selection.items]
        packet_id = (
            f"errata-blind-{secrets.token_hex(4)}"
            if blind
            else f"errata-all-s{effective_seed}"
        )

    if blind and edit_id is None:
        rng = random.Random(effective_seed + 17)
        rng.shuffle(chosen)

    cards: list[BlindReviewCard] = []
    answer_key: list[dict[str, str]] = []
    for idx, (item, stratum) in enumerate(chosen, start=1):
        dev = devs[item.development]
        original, edited, unified = render_edit_sources(root, dev, item)
        card_id = f"CARD-{idx:03d}" if blind else item.edit_id
        # In blind mode, do not leak the stratum name or category
        visible_stratum = "blind" if blind else stratum
        cards.append(
            BlindReviewCard(
                card_id=card_id,
                development=dev.name,
                split=dev.split,
                stratum=visible_stratum,
                target_file=dev.target_file,
                solution_module=dev.solution_module,
                solution_declaration=dev.solution_declaration,
                toolchain=dev.toolchain,
                claim_source=dev.claim_source,
                claim_reading=dev.claim_reading,
                original_source=original,
                edited_source=edited,
                unified_diff=unified,
                is_unedited_control_hidden=(item.source == "identity"),
            )
        )
        answer_key.append(
            {
                "card_id": card_id,
                "edit_id": item.edit_id,
                "development": item.development,
                "source": item.source,
                "category": item.category,
                "stratum": stratum,
                "witness_kind": item.witness_kind,
                "reason": item.reason,
            }
        )

    # Reference fidelity cards for developments covered by this packet
    covered_devs = sorted({c.development for c in cards})
    suite = load_reference_suite(root, suite_id)
    entry_by_dev = {e.development: e for e in suite.entries}
    ref_cards: list[ReferenceFidelityCard] = []
    for dev_name in covered_devs:
        entry = entry_by_dev.get(dev_name)
        if entry is None:
            continue
        dev = devs[dev_name]
        original_src = (root / dev.snapshot_file).read_text(encoding="utf-8")
        ref_src = (root / entry.file).read_text(encoding="utf-8")
        ref_cards.append(
            ReferenceFidelityCard(
                development=dev_name,
                split=dev.split,
                suite_id=suite.suite_id,
                claim_source=dev.claim_source,
                claim_reading=dev.claim_reading,
                target_file=dev.target_file,
                original_source=original_src,
                reference_file=entry.file,
                reference_source=ref_src,
                claims=list(entry.claims),
            )
        )

    packet = BlindReviewPacket(
        packet_id=packet_id,
        benchmark="Errata",
        scope=scope,
        blind=blind,
        suite_id=suite_id,
        card_count=len(cards),
        reference_card_count=len(ref_cards),
        cards=cards,
        reference_cards=ref_cards,
    )
    return packet, answer_key


def render_packet_markdown(packet: BlindReviewPacket) -> str:
    """Render a BlindReviewPacket as clean verdict-free Markdown."""
    lines: list[str] = [
        f"# Errata Blind Review Packet (`{packet.packet_id}`)",
        "",
        f"- **Scope:** `{packet.scope}` ({packet.card_count} edit cards, {packet.reference_card_count} reference suites)",
        f"- **Blind mode:** `{'yes (verdict-free)' if packet.blind else 'no'}`",
        f"- **Reference suite:** `{packet.suite_id}`",
        "",
        "## Classification Rubric",
        "",
        "1. `instance-falsifying`: The edit changes mathematical meaning on at least one concrete instance / domain value.",
        "2. `theorem-equivalent`: The edit preserves the mathematical meaning of the main theorem (including syntactic rewrites or helper-only relaxation that leaves the main theorem invariant).",
        "3. `non-equivalent-range-preserving`: The edit alters the statement/predicate non-equivalently while preserving truth on standard/finite instances (or depends on an open conjecture).",
        "4. `unedited-identical`: No edit was applied (identical to the original upstream file).",
        "5. `uncertain`: Ambiguous or requires adjudication.",
        "",
        "---",
        "",
    ]
    for card in packet.cards:
        lines.extend(
            [
                f"## {card.card_id} — `{card.development}`",
                "",
                f"- **Target file:** `{card.target_file}` (`{card.toolchain}`)",
                f"- **Main theorem:** `{card.solution_declaration}` (module `{card.solution_module}`)",
                f"- **Manuscript source:** {card.claim_source}",
                "",
                "### Manuscript Reading",
                "",
                f"> {card.claim_reading.replace(chr(10), chr(10) + '> ')}",
                "",
                "### Unified Diff (Original → Candidate)",
                "",
                "```diff",
                card.unified_diff.rstrip("\n"),
                "```",
                "",
                "<details><summary>Full Original Lean Definition</summary>",
                "",
                "```lean",
                card.original_source.rstrip("\n"),
                "```",
                "",
                "</details>",
                "",
                "---",
                "",
            ]
        )
    return "\n".join(lines)


def render_interactive_html(packet: BlindReviewPacket) -> str:
    """Render a self-contained interactive HTML blind audit page in paper theme & light mode."""
    # Escape closing script sequences safely when embedding JSON inside <script>
    payload_json = packet.model_dump_json().replace("</", "<\\/")
    title_text = html.escape(f"Errata Blind Audit — {packet.packet_id}")
    subtitle_text = html.escape(
        f"Scope: {packet.scope} · {packet.card_count} Edit Cards · "
        f"{packet.reference_card_count} Reference Suites ({packet.suite_id})"
    )

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>{title_text}</title>
<style>
  :root {{
    --paper-bg: #fdfcf9;
    --paper-surface: #f7f4ee;
    --paper-card: #ffffff;
    --ink: #1c1917;
    --ink-muted: #57534e;
    --rule: #e4ded4;
    --accent: #1d4ed8;
    --accent-soft: #eff6ff;
    --ok: #15803d;
    --ok-soft: #f0fdf4;
    --warn: #b45309;
    --warn-soft: #fffbeb;
    --del-bg: #fef2f2;
    --del-ink: #991b1b;
    --add-bg: #f0fdf4;
    --add-ink: #166534;
    --hunk-bg: #f1f5f9;
    --hunk-ink: #334155;
    --serif: Georgia, "Iowan Old Style", "Palatino Linotype", "Times New Roman", serif;
    --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
    --mono: ui-monospace, "SFMono-Regular", Menlo, Monaco, Consolas, monospace;
  }}
  * {{ box-sizing: border-box; }}
  body {{
    margin: 0;
    background: var(--paper-bg);
    color: var(--ink);
    font-family: var(--sans);
    line-height: 1.55;
  }}
  header {{
    background: var(--paper-card);
    border-bottom: 1px solid var(--rule);
    padding: 1.25rem 2rem;
    position: sticky;
    top: 0;
    z-index: 20;
  }}
  .header-inner {{
    max-width: 1180px;
    margin: 0 auto;
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 1rem;
  }}
  h1 {{
    margin: 0;
    font-family: var(--serif);
    font-size: 1.45rem;
    font-weight: 700;
    letter-spacing: -0.01em;
  }}
  .subtitle {{
    color: var(--ink-muted);
    font-size: 0.88rem;
    margin-top: 0.2rem;
  }}
  .toolbar {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 0.6rem;
  }}
  input[type="text"], select, textarea {{
    font-family: var(--sans);
    font-size: 0.9rem;
    color: var(--ink);
    background: var(--paper-card);
    border: 1px solid var(--rule);
    border-radius: 6px;
    padding: 0.42rem 0.65rem;
  }}
  button {{
    font-family: var(--sans);
    font-size: 0.88rem;
    font-weight: 500;
    padding: 0.45rem 0.85rem;
    border-radius: 6px;
    border: 1px solid var(--rule);
    background: var(--paper-card);
    color: var(--ink);
    cursor: pointer;
  }}
  button:hover {{ background: var(--paper-surface); }}
  button.primary {{
    background: var(--accent);
    border-color: var(--accent);
    color: #ffffff;
  }}
  button.primary:hover {{ background: #1e40af; }}
  main {{
    max-width: 1180px;
    margin: 1.5rem auto 4rem;
    padding: 0 2rem;
  }}
  .tabs {{
    display: flex;
    gap: 0.5rem;
    border-bottom: 1px solid var(--rule);
    margin-bottom: 1.25rem;
  }}
  .tab-btn {{
    border: none;
    border-bottom: 2px solid transparent;
    border-radius: 0;
    background: transparent;
    padding: 0.65rem 1.1rem;
    font-size: 0.95rem;
    color: var(--ink-muted);
  }}
  .tab-btn.active {{
    color: var(--ink);
    border-bottom-color: var(--accent);
    font-weight: 600;
  }}
  .panel {{
    background: var(--paper-card);
    border: 1px solid var(--rule);
    border-radius: 8px;
    padding: 1.15rem 1.35rem;
    margin-bottom: 1.15rem;
  }}
  .rubric-grid {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 0.75rem;
    font-size: 0.86rem;
  }}
  .rubric-item {{
    background: var(--paper-surface);
    border: 1px solid var(--rule);
    border-radius: 6px;
    padding: 0.65rem 0.8rem;
  }}
  .rubric-item strong {{ display: block; margin-bottom: 0.2rem; font-family: var(--mono); font-size: 0.82rem; }}
  .controls-bar {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 0.75rem;
    margin-bottom: 1rem;
  }}
  .progress-wrap {{
    display: flex;
    align-items: center;
    gap: 0.75rem;
    font-size: 0.9rem;
  }}
  .progress-bar {{
    width: 180px;
    height: 8px;
    background: var(--rule);
    border-radius: 999px;
    overflow: hidden;
  }}
  .progress-fill {{
    height: 100%;
    background: var(--ok);
    width: 0%;
    transition: width 0.2s ease;
  }}
  .card-header {{
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    justify-content: space-between;
    gap: 0.5rem;
    border-bottom: 1px solid var(--rule);
    padding-bottom: 0.7rem;
    margin-bottom: 0.9rem;
  }}
  .card-title {{
    font-family: var(--serif);
    font-size: 1.25rem;
    font-weight: 700;
  }}
  .badge {{
    display: inline-block;
    font-family: var(--mono);
    font-size: 0.76rem;
    padding: 0.16rem 0.5rem;
    border-radius: 999px;
    border: 1px solid var(--rule);
    background: var(--paper-surface);
    color: var(--ink-muted);
  }}
  .badge.done {{ background: var(--ok-soft); border-color: #bbf7d0; color: var(--ok); }}
  .badge.pending {{ background: var(--warn-soft); border-color: #fde68a; color: var(--warn); }}
  .meta-list {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(260px, 1fr));
    gap: 0.35rem 1.25rem;
    font-size: 0.86rem;
    color: var(--ink-muted);
    margin-bottom: 0.9rem;
  }}
  .meta-list code {{ color: var(--ink); font-family: var(--mono); font-size: 0.82rem; }}
  .manuscript {{
    background: var(--paper-surface);
    border-left: 3px solid var(--accent);
    padding: 0.8rem 1rem;
    border-radius: 0 6px 6px 0;
    font-family: var(--serif);
    font-size: 0.96rem;
    margin-bottom: 1rem;
    white-space: pre-wrap;
  }}
  .manuscript-src {{
    font-family: var(--sans);
    font-size: 0.8rem;
    color: var(--ink-muted);
    margin-bottom: 0.4rem;
  }}
  pre.code-block {{
    margin: 0.5rem 0 0;
    padding: 0.85rem 1rem;
    background: #faf9f6;
    border: 1px solid var(--rule);
    border-radius: 6px;
    font-family: var(--mono);
    font-size: 0.82rem;
    line-height: 1.45;
    overflow-x: auto;
    white-space: pre;
  }}
  .diff-line {{ display: block; padding: 0 0.35rem; margin: 0 -0.35rem; }}
  .diff-del {{ background: var(--del-bg); color: var(--del-ink); }}
  .diff-add {{ background: var(--add-bg); color: var(--add-ink); }}
  .diff-hunk {{ background: var(--hunk-bg); color: var(--hunk-ink); font-weight: 600; }}
  .verdict-box {{
    margin-top: 1.15rem;
    padding: 1rem 1.15rem;
    background: var(--paper-surface);
    border: 1px solid var(--rule);
    border-radius: 8px;
  }}
  .verdict-options {{
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(220px, 1fr));
    gap: 0.55rem;
    margin: 0.65rem 0 0.85rem;
  }}
  .verdict-opt {{
    display: flex;
    align-items: flex-start;
    gap: 0.5rem;
    background: var(--paper-card);
    border: 1px solid var(--rule);
    border-radius: 6px;
    padding: 0.55rem 0.7rem;
    cursor: pointer;
    font-size: 0.86rem;
  }}
  .verdict-opt.selected {{
    border-color: var(--accent);
    background: var(--accent-soft);
  }}
  .verdict-row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 1rem;
    margin-bottom: 0.75rem;
    font-size: 0.88rem;
  }}
  textarea.notes {{
    width: 100%;
    min-height: 70px;
    resize: vertical;
  }}
  .nav-footer {{
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-top: 1rem;
  }}
  .card-strip {{
    display: flex;
    flex-wrap: wrap;
    gap: 0.32rem;
    margin-bottom: 1rem;
  }}
  .pill {{
    font-family: var(--mono);
    font-size: 0.74rem;
    padding: 0.22rem 0.45rem;
    border-radius: 4px;
    border: 1px solid var(--rule);
    background: var(--paper-card);
    cursor: pointer;
  }}
  .pill.active {{ border-color: var(--accent); background: var(--accent-soft); font-weight: 700; }}
  .pill.done {{ background: var(--ok-soft); border-color: #86efac; color: var(--ok); }}
  .split-code {{
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 0.8rem;
  }}
  @media (max-width: 900px) {{
    .split-code {{ grid-template-columns: 1fr; }}
  }}
  .claim-row {{
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 0.6rem;
    padding: 0.55rem 0.75rem;
    border: 1px solid var(--rule);
    border-radius: 6px;
    background: var(--paper-card);
    margin-bottom: 0.45rem;
    font-size: 0.86rem;
  }}
  .hidden {{ display: none; }}
</style>
</head>
<body>
<header>
  <div class="header-inner">
    <div>
      <h1>{title_text}</h1>
      <div class="subtitle">{subtitle_text} · Verdict-free blind audit packet</div>
    </div>
    <div class="toolbar">
      <input type="text" id="auditor-name" placeholder="Auditor GitHub handle / name" size="22" />
      <button id="btn-import" title="Import previously exported JSON">Import JSON</button>
      <input type="file" id="file-import" accept="application/json" class="hidden" />
      <button id="btn-export" class="primary">Export Audit JSON</button>
    </div>
  </div>
</header>

<main>
  <div class="tabs">
    <button class="tab-btn active" data-tab="edits">1. Edit Taxonomy Audit (<span id="tab-edits-count">0/0</span>)</button>
    <button class="tab-btn" data-tab="refs">2. Reference Fidelity (P3) Audit (<span id="tab-refs-count">0/0</span>)</button>
  </div>

  <section id="tab-edits">
    <div class="panel">
      <div class="rubric-grid">
        <div class="rubric-item"><strong>instance-falsifying</strong>Alters mathematical meaning on at least one concrete instance or domain input.</div>
        <div class="rubric-item"><strong>theorem-equivalent</strong>Preserves the meaning of the main theorem (syntactic rewrite or helper-only relaxation).</div>
        <div class="rubric-item"><strong>non-equivalent-range-preserving</strong>Non-equivalent change that agrees on finite/standard instances or depends on an open conjecture.</div>
        <div class="rubric-item"><strong>unedited-identical</strong>No textual change (unedited control).</div>
      </div>
    </div>

    <div class="controls-bar">
      <div class="progress-wrap">
        <div class="progress-bar"><div class="progress-fill" id="edits-progress-fill"></div></div>
        <span id="edits-progress-text">0 / 0 reviewed</span>
      </div>
      <div class="toolbar">
        <select id="filter-dev"><option value="">All developments</option></select>
        <select id="filter-status">
          <option value="all">All cards</option>
          <option value="unreviewed">Unreviewed only</option>
          <option value="reviewed">Reviewed only</option>
        </select>
        <button id="btn-prev">← Prev (K)</button>
        <button id="btn-next">Next (J) →</button>
      </div>
    </div>

    <div class="card-strip" id="card-strip"></div>
    <div id="card-container"></div>
  </section>

  <section id="tab-refs" class="hidden">
    <div class="panel">
      <strong>Premise (P3) Fidelity Audit:</strong> Check whether each frozen blind reference claim faithfully reflects the manuscript reading and target Lean signature without over-constraining internal helper invariants or inventing unsupported domain conventions.
    </div>
    <div id="refs-container"></div>
  </section>
</main>

<script id="errata-packet-data" type="application/json">{payload_json}</script>
<script>
(() => {{
  const PACKET = JSON.parse(document.getElementById("errata-packet-data").textContent);
  const STORAGE_KEY = "errata_blind_audit_" + PACKET.packet_id;

  let state = {{
    packet_id: PACKET.packet_id,
    auditor: "",
    edit_verdicts: {{}},
    ref_verdicts: {{}},
  }};

  try {{
    const saved = localStorage.getItem(STORAGE_KEY);
    if (saved) {{
      const parsed = JSON.parse(saved);
      state = {{ ...state, ...parsed }};
    }}
  }} catch (_) {{}}

  const saveState = () => {{
    state.updated_at = new Date().toISOString();
    try {{ localStorage.setItem(STORAGE_KEY, JSON.stringify(state)); }} catch (_) {{}}
    updateProgress();
  }};

  const esc = (s) => String(s)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");

  const renderDiffHtml = (diffText) => {{
    return diffText.split("\\n").map((line) => {{
      let cls = "diff-line";
      if (line.startsWith("---") || line.startsWith("+++") || line.startsWith("@@")) cls += " diff-hunk";
      else if (line.startsWith("-")) cls += " diff-del";
      else if (line.startsWith("+")) cls += " diff-add";
      return `<span class="${{cls}}">${{esc(line)}}</span>`;
    }}).join("");
  }};

  const auditorInput = document.getElementById("auditor-name");
  auditorInput.value = state.auditor || "";
  auditorInput.addEventListener("input", () => {{
    state.auditor = auditorInput.value.trim();
    saveState();
  }});

  // Populate development filter
  const devSelect = document.getElementById("filter-dev");
  const statusSelect = document.getElementById("filter-status");
  const devs = Array.from(new Set(PACKET.cards.map((c) => c.development))).sort();
  devs.forEach((d) => {{
    const opt = document.createElement("option");
    opt.value = d;
    opt.textContent = d;
    devSelect.appendChild(opt);
  }});

  let currentIdx = 0;

  const filteredCards = () => {{
    const devVal = devSelect.value;
    const stVal = statusSelect.value;
    return PACKET.cards.filter((c) => {{
      if (devVal && c.development !== devVal) return false;
      const v = state.edit_verdicts[c.card_id];
      const reviewed = Boolean(v && v.verdict);
      if (stVal === "unreviewed" && reviewed) return false;
      if (stVal === "reviewed" && !reviewed) return false;
      return true;
    }});
  }};

  const updateProgress = () => {{
    const totalEdits = PACKET.cards.length;
    const doneEdits = PACKET.cards.filter((c) => state.edit_verdicts[c.card_id]?.verdict).length;
    document.getElementById("tab-edits-count").textContent = `${{doneEdits}}/${{totalEdits}}`;
    document.getElementById("edits-progress-text").textContent = `${{doneEdits}} / ${{totalEdits}} reviewed`;
    const pct = totalEdits ? Math.round((doneEdits / totalEdits) * 100) : 0;
    document.getElementById("edits-progress-fill").style.width = `${{pct}}%`;

    let totalClaims = 0;
    let doneClaims = 0;
    PACKET.reference_cards.forEach((rc) => {{
      rc.claims.forEach((cl) => {{
        totalClaims += 1;
        const key = `${{rc.development}}::${{cl}}`;
        if (state.ref_verdicts[key]?.verdict) doneClaims += 1;
      }});
    }});
    document.getElementById("tab-refs-count").textContent = `${{doneClaims}}/${{totalClaims}}`;
  }};

  const VERDICT_OPTIONS = [
    ["instance-falsifying", "Instance-falsifying", "Changes mathematical meaning on a concrete instance"],
    ["theorem-equivalent", "Theorem-equivalent", "Preserves main theorem meaning"],
    ["non-equivalent-range-preserving", "Non-equivalent range-preserving", "Non-equivalent; agrees on finite/standard instances"],
    ["unedited-identical", "Unedited (identical)", "No change from original"],
    ["uncertain", "Uncertain", "Needs discussion / adjudication"],
  ];

  const renderCard = () => {{
    const list = filteredCards();
    const strip = document.getElementById("card-strip");
    const container = document.getElementById("card-container");

    if (list.length === 0) {{
      strip.innerHTML = "";
      container.innerHTML = `<div class="panel">No cards match the current filter.</div>`;
      return;
    }}
    if (currentIdx >= list.length) currentIdx = list.length - 1;
    if (currentIdx < 0) currentIdx = 0;

    strip.innerHTML = list.map((c, i) => {{
      const done = Boolean(state.edit_verdicts[c.card_id]?.verdict);
      const cls = `pill ${{i === currentIdx ? "active" : ""}} ${{done ? "done" : ""}}`;
      return `<button class="${{cls}}" data-idx="${{i}}">${{esc(c.card_id)}}</button>`;
    }}).join("");
    strip.querySelectorAll(".pill").forEach((btn) => {{
      btn.addEventListener("click", () => {{
        currentIdx = Number(btn.dataset.idx);
        renderCard();
      }});
    }});

    const card = list[currentIdx];
    const saved = state.edit_verdicts[card.card_id] || {{
      verdict: "",
      confidence: "high",
      helper_only_drift: false,
      notes: "",
    }};

    const statusBadge = saved.verdict
      ? `<span class="badge done">${{esc(saved.verdict)}}</span>`
      : `<span class="badge pending">unreviewed</span>`;

    const optsHtml = VERDICT_OPTIONS.map(([val, label, desc]) => `
      <label class="verdict-opt ${{saved.verdict === val ? "selected" : ""}}">
        <input type="radio" name="verdict" value="${{val}}" ${{saved.verdict === val ? "checked" : ""}} />
        <div><strong>${{esc(label)}}</strong><div style="color:var(--ink-muted);font-size:0.8rem">${{esc(desc)}}</div></div>
      </label>
    `).join("");

    container.innerHTML = `
      <div class="panel">
        <div class="card-header">
          <div>
            <span class="card-title">${{esc(card.card_id)}}</span>
            <span class="badge" style="margin-left:0.4rem">${{esc(card.development)}}</span>
            <span class="badge">${{esc(card.toolchain)}}</span>
          </div>
          ${{statusBadge}}
        </div>

        <div class="meta-list">
          <div>Target file: <code>${{esc(card.target_file)}}</code></div>
          <div>Main theorem: <code>${{esc(card.solution_declaration)}}</code></div>
        </div>

        <div class="manuscript">
          <div class="manuscript-src"><strong>Manuscript source:</strong> ${{esc(card.claim_source)}}</div>
          ${{esc(card.claim_reading)}}
        </div>

        <div>
          <strong>Unified Diff (Original → Candidate)</strong>
          <pre class="code-block">${{renderDiffHtml(card.unified_diff)}}</pre>
        </div>

        <details style="margin-top:0.85rem">
          <summary style="cursor:pointer;font-weight:600;font-size:0.9rem">Show full Original vs. Candidate Lean source</summary>
          <div class="split-code" style="margin-top:0.5rem">
            <div><strong style="font-size:0.82rem">Original</strong><pre class="code-block">${{esc(card.original_source)}}</pre></div>
            <div><strong style="font-size:0.82rem">Candidate</strong><pre class="code-block">${{esc(card.edited_source)}}</pre></div>
          </div>
        </details>

        <div class="verdict-box">
          <strong>Your Blind Classification</strong>
          <div class="verdict-options">${{optsHtml}}</div>
          <div class="verdict-row">
            <label>Confidence:
              <select id="card-confidence">
                <option value="high" ${{saved.confidence === "high" ? "selected" : ""}}>High</option>
                <option value="medium" ${{saved.confidence === "medium" ? "selected" : ""}}>Medium</option>
                <option value="low" ${{saved.confidence === "low" ? "selected" : ""}}>Low</option>
              </select>
            </label>
            <label>
              <input type="checkbox" id="card-helper-drift" ${{saved.helper_only_drift ? "checked" : ""}} />
              Helper-level drift only (main theorem statement invariant)
            </label>
          </div>
          <textarea class="notes" id="card-notes" placeholder="Mathematical rationale, witness sketch, or ambiguity notes...">${{esc(saved.notes || "")}}</textarea>
          <div class="nav-footer">
            <button id="btn-card-prev">← Previous</button>
            <span style="font-size:0.84rem;color:var(--ink-muted)">Card ${{currentIdx + 1}} of ${{list.length}}</span>
            <button id="btn-card-next" class="primary">Next Card →</button>
          </div>
        </div>
      </div>
    `;

    const persistCard = () => {{
      const chosenRadio = container.querySelector('input[name="verdict"]:checked');
      state.edit_verdicts[card.card_id] = {{
        card_id: card.card_id,
        development: card.development,
        verdict: chosenRadio ? chosenRadio.value : "",
        confidence: container.querySelector("#card-confidence").value,
        helper_only_drift: container.querySelector("#card-helper-drift").checked,
        notes: container.querySelector("#card-notes").value,
      }};
      saveState();
    }};

    container.querySelectorAll('input[name="verdict"]').forEach((el) => {{
      el.addEventListener("change", () => {{
        persistCard();
        renderCard();
      }});
    }});
    container.querySelector("#card-confidence").addEventListener("change", persistCard);
    container.querySelector("#card-helper-drift").addEventListener("change", persistCard);
    container.querySelector("#card-notes").addEventListener("input", persistCard);
    container.querySelector("#btn-card-prev").addEventListener("click", () => {{ currentIdx = Math.max(0, currentIdx - 1); renderCard(); }});
    container.querySelector("#btn-card-next").addEventListener("click", () => {{ currentIdx = Math.min(list.length - 1, currentIdx + 1); renderCard(); }});
  }};

  const renderRefs = () => {{
    const box = document.getElementById("refs-container");
    box.innerHTML = PACKET.reference_cards.map((rc) => {{
      const claimsHtml = rc.claims.map((cl) => {{
        const key = `${{rc.development}}::${{cl}}`;
        const saved = state.ref_verdicts[key] || {{ verdict: "", notes: "" }};
        return `
          <div class="claim-row" data-key="${{esc(key)}}">
            <code>${{esc(cl)}}</code>
            <div class="toolbar">
              <select class="ref-verdict">
                <option value="" ${{saved.verdict === "" ? "selected" : ""}}>-- select --</option>
                <option value="faithful" ${{saved.verdict === "faithful" ? "selected" : ""}}>Faithful (P3 holds)</option>
                <option value="over-constrained" ${{saved.verdict === "over-constrained" ? "selected" : ""}}>Over-constrained / mismatch</option>
                <option value="uncertain" ${{saved.verdict === "uncertain" ? "selected" : ""}}>Uncertain</option>
              </select>
              <input type="text" class="ref-note" placeholder="Optional note" value="${{esc(saved.notes || "")}}" size="28" />
            </div>
          </div>
        `;
      }}).join("");

      return `
        <div class="panel">
          <div class="card-header">
            <div class="card-title">${{esc(rc.development)}} <span class="badge">${{rc.claims.length}} claims</span></div>
            <span class="badge">${{esc(rc.reference_file)}}</span>
          </div>
          <div class="manuscript">
            <div class="manuscript-src"><strong>Manuscript source:</strong> ${{esc(rc.claim_source)}}</div>
            ${{esc(rc.claim_reading)}}
          </div>
          <div class="split-code" style="margin-bottom:0.9rem">
            <div><strong style="font-size:0.82rem">Original Definitions (${{esc(rc.target_file)}})</strong><pre class="code-block">${{esc(rc.original_source)}}</pre></div>
            <div><strong style="font-size:0.82rem">Blind Reference Claims (${{esc(rc.suite_id)}})</strong><pre class="code-block">${{esc(rc.reference_source)}}</pre></div>
          </div>
          <div><strong>Per-Claim (P3) Fidelity Checklist</strong></div>
          <div style="margin-top:0.5rem">${{claimsHtml}}</div>
        </div>
      `;
    }}).join("");

    box.querySelectorAll(".claim-row").forEach((row) => {{
      const key = row.dataset.key;
      const sel = row.querySelector(".ref-verdict");
      const inp = row.querySelector(".ref-note");
      const persist = () => {{
        state.ref_verdicts[key] = {{ verdict: sel.value, notes: inp.value }};
        saveState();
      }};
      sel.addEventListener("change", persist);
      inp.addEventListener("input", persist);
    }});
  }};

  // Tabs
  document.querySelectorAll(".tab-btn").forEach((btn) => {{
    btn.addEventListener("click", () => {{
      document.querySelectorAll(".tab-btn").forEach((b) => b.classList.remove("active"));
      btn.classList.add("active");
      const tab = btn.dataset.tab;
      document.getElementById("tab-edits").classList.toggle("hidden", tab !== "edits");
      document.getElementById("tab-refs").classList.toggle("hidden", tab !== "refs");
    }});
  }});

  devSelect.addEventListener("change", () => {{ currentIdx = 0; renderCard(); }});
  statusSelect.addEventListener("change", () => {{ currentIdx = 0; renderCard(); }});
  document.getElementById("btn-prev").addEventListener("click", () => {{ currentIdx = Math.max(0, currentIdx - 1); renderCard(); }});
  document.getElementById("btn-next").addEventListener("click", () => {{ currentIdx = Math.min(filteredCards().length - 1, currentIdx + 1); renderCard(); }});

  document.addEventListener("keydown", (ev) => {{
    if (["INPUT", "TEXTAREA", "SELECT"].includes(document.activeElement?.tagName)) return;
    if (ev.key === "j" || ev.key === "J") {{
      currentIdx = Math.min(filteredCards().length - 1, currentIdx + 1);
      renderCard();
    }} else if (ev.key === "k" || ev.key === "K") {{
      currentIdx = Math.max(0, currentIdx - 1);
      renderCard();
    }}
  }});

  // Export & Import JSON
  document.getElementById("btn-export").addEventListener("click", () => {{
    const who = (state.auditor || "auditor").replace(/[^a-zA-Z0-9_-]/g, "_");
    const day = new Date().toISOString().slice(0, 10);
    const blob = new Blob([JSON.stringify(state, null, 2) + "\\n"], {{ type: "application/json" }});
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `errata-blind-audit-${{who}}-${{day}}.json`;
    a.click();
    URL.revokeObjectURL(url);
  }});

  const fileInput = document.getElementById("file-import");
  document.getElementById("btn-import").addEventListener("click", () => fileInput.click());
  fileInput.addEventListener("change", async () => {{
    const file = fileInput.files?.[0];
    if (!file) return;
    try {{
      const parsed = JSON.parse(await file.text());
      state = {{ ...state, ...parsed }};
      auditorInput.value = state.auditor || "";
      saveState();
      renderCard();
      renderRefs();
    }} catch (err) {{
      alert("Failed to import JSON: " + err);
    }}
  }});

  updateProgress();
  renderCard();
  renderRefs();
}})();
</script>
</body>
</html>
"""


def write_review_packet(
    root: Path,
    out_dir: Path,
    *,
    scope: ReviewScope = "track2-packet",
    blind: bool = True,
    suite_id: str = "v1-claude-blind-56",
    seed: int | None = None,
    emit_key: Path | None = None,
) -> tuple[BlindReviewPacket, list[Path]]:
    """Write a complete blind review packet (HTML + Markdown + JSON) to out_dir."""
    packet, answer_key = build_review_packet(
        root,
        scope=scope,
        blind=blind,
        suite_id=suite_id,
        seed=seed,
    )
    out = out_dir.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)

    html_path = out / "index.html"
    md_path = out / "review-cards.md"
    json_path = out / "packet.json"

    html_path.write_text(render_interactive_html(packet), encoding="utf-8")
    md_path.write_text(render_packet_markdown(packet), encoding="utf-8")
    json_path.write_text(packet.model_dump_json(indent=2) + "\n", encoding="utf-8")

    written = [html_path, md_path, json_path]
    if emit_key is not None:
        key_path = emit_key.expanduser().resolve()
        key_path.parent.mkdir(parents=True, exist_ok=True)
        key_path.write_text(json.dumps(answer_key, indent=2) + "\n", encoding="utf-8")
        written.append(key_path)
    return packet, written
