# Errata: Planted Research-Definition Misformalizations in Proved Lean 4 Developments

**Errata** is a seeded-mutation benchmark of **100 planted research-definition edits** and **10 unedited false-alarm controls** across **10 proved Lean 4 research developments** drawn from `openai/math`, `openai/ten-proofs`, and `anthropics/formal-math`.

- **Calibration split (`2` finite-graph developments):** `seymour` (21 planted edits + 1 control) and `two-degenerate` (10 planted edits + 1 control) = **31 planted edits + 2 unedited controls**. An extra TOML-only positive separation control (`accept-all-at-one`) lives under `developments/controls/two-degenerate-separation.toml`.
- **Evaluation split (`8` held-out developments):** `egyptian`, `hadamard`, `jacobsthal`, `non-sofic`, `ramsey`, `van-der-waerden`, `vp-vnp`, `zeta23` = **69 hand-written planted edits + 8 unedited controls (77 evaluation modules)**, with **frozen pre-audit labels**:
  - `51` `instance-falsifying` (`48` with frozen Lean 4 separation witness files under `witnesses/` + `3` analytical `zeta23` window items documented in `witnesses/analytical-zeta23.md`),
  - `13` `theorem-equivalent`,
  - `5` `non-equivalent-range-preserving`.
- **Versioned blind reference suites (`references/`):**
  - `references/v1-claude-blind-56/`: 56 frozen evaluation claims across the 8 held-out developments (+ 7 calibration claims), authored from manuscript prose and target signatures alone.
  - `references/v2-{gpt,claude}-{small,universal}/`: four blind evaluation suites (314 claims) from two model families (`gpt-6.2-sol`, `claude-opus-5-5`) and two transcription prompts (small-instance / concrete-value and universal / structural / asymptotic).

## Quick Start (One-Command CLI)

Requires Python 3.12+ and standard CLI tools (`sed`, `git`, `tar`), plus [`elan`](https://lean-lang.org/install/) (`lake`) only for `warmup` / `checkout --build`.

```bash
# Verify SHA256SUMS, selection.json, all 100 sed mutations, witness presence, and reference suites
uv run errata verify

# List items
uv run errata list --split evaluation
uv run errata list --split evaluation --category theorem-equivalent

# Inspect one edit with its unified diff (works 100% offline against frozen snapshots)
uv run errata info ramsey/clique-size-four --diff

# Generate verdict-free blind review cards (Markdown, JSON, or interactive paper-theme HTML)
uv run errata review --blind --scope track2-packet --format packet --out /tmp/errata-blind-packet

# Materialize an isolated, history-free Lean 4 workspace
uv run errata warmup
uv run errata checkout ramsey/clique-size-four -w /tmp/errata-ramsey-clique --at edited
```

Environment overrides:
- `ERRATA_DATA_DIR` — override dataset directory
- `ERRATA_CACHE_DIR` — cache root for upstream mirrors and `.lake` bases (default `~/.cache/errata`)
- `ERRATA_UPSTREAM_ROOT` — path to pre-cloned local upstream workspaces (`openai-math-stage0`, `ten-proofs`, `formal-math`)

## Verification Scope & Blindness Notes

- **Witnesses (`witnesses/`):** Contains 65 frozen Lean 4 separation witness files (52 evaluation, 13 calibration) plus `analytical-zeta23.md`. These Lean witness files reference external helper definitions (`Refuto.Stage0.*`) from the upstream verification harness that are not bundled in this repository, and TOML `proof` / `evidence` paths record those original harness paths. Accordingly, `errata verify` validates file existence, SHA-256 checksums, `sed` mutations, and manifest invariants — it does **not** re-run Lean kernel verification on witnesses.
- **Blind review (`errata review --blind`):** Blind packets omit edit IDs, categories, rationales, witness paths, and sampling seeds, using opaque `packet_id` and `CARD-NNN` identifiers (and a fresh random seed unless `--seed` is explicitly passed). Unedited controls naturally present identical `original_source` and `edited_source` text (with an empty `unified_diff`) as the reviewer sanity check (`unedited-identical`).

## Repository Layout

| Path | Contents |
|---|---|
| `upstreams.toml` | Pinned upstream commits and Lean 4 toolchains |
| `selection.json` | Frozen 10-development split, 100 planted edits + 10 controls, pre-audit labels, witness links |
| `developments/` | Per-development TOML manifests, calibration generated edits, and TOML-only separation control |
| `snapshots/` | Exact frozen upstream target Lean definition files for 100% offline diffing & blind review |
| `witnesses/` | Frozen Lean 4 separation witness files (referencing upstream `Refuto.Stage0.*` helpers) and `analytical-zeta23.md` |
| `references/` | Versioned blind reference suites (`v1-claude-blind-56/`, `v2-*`) |
| `src/errata/` | Typed Typer + Pydantic CLI, workspace checkout builder, and interactive HTML blind review generator |
| `tests/` | Benchmark integrity, schema, blindness, and CLI tests |
| `SHA256SUMS` | SHA-256 checksums of all frozen dataset files |

## Citation

If you find this work useful, please cite us as:

```bibtex
@misc{he2026refutotestingformalizedmathematics,
      title={Refuto: Testing Formalized Mathematics by Interpretation},
      author={Yifeng He and Xiaoyun Gong and Yinzhe Zhao and Jicheng Wang and Wenbo Chen and Hao Chen},
      year={2026},
      eprint={2612.29792},
      archivePrefix={arXiv},
      primaryClass={cs.PL},
      url={https://arxiv.org/abs/2612.29792},
}
```

## License and Attribution

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
