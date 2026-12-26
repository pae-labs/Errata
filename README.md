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

## Verification Scope, Witness Replay & Blindness Notes

- **Witnesses (`witnesses/`) and Stage 0 evidence modules (`stage0/`):** Contains **65 frozen Lean 4 witness files** (`52` evaluation, `13` calibration) plus `analytical-zeta23.md`, together with the **10 pinned Stage 0 evidence modules** under `stage0/` (byte-identical to `pae-labs/Refuto` freeze `8d6d290`). While **38** of the 65 witnesses reference `Refuto.Stage0.<Dev>.*` helper definitions by name, **all 65** rely on their development's `stage0/<Name>.lean` file to bind the target theorem type (`@<namespace>.<instance>`):
  - **60** falsify a concrete instance under the edit (`instance_false = true`, proving `¬ <instance>`), and
  - **5** confirm that a concrete instance remains true after its original proof breaks (`instance_false = false`: `seymour/loops-allowed`, `vp-vnp/gates-valid-through-s`, `vp-vnp/vnp-bits-flipped`, `zeta23/simple-as-at-most-one`, `zeta23/count-without-multiplicity`).
  - `errata verify` stays 100% offline with zero Lean dependency (validating `SHA256SUMS`, `selection.json`, all 100 `sed` mutations, `stage0/` + `witnesses/` file presence, and reference suites).
  - Remaining historical paths in the frozen TOMLs — seven `stage0/nearmiss/*` proofs (`seymour.toml`, `non-sofic.toml`) and a prose note mentioning `stage0/EgyptianRepeats.lean` (`egyptian.toml`) — are outside the 65 Errata witnesses and are not bundled.
- **Standalone hardened witness replay (`scripts/replay_witnesses.py`):**
  ```bash
  # Export the portable machine-readable JSON replay spec for all 65 Lean witnesses
  uv run python scripts/replay_witnesses.py spec --out /tmp/errata-witness-spec.json

  # Minimal single-witness replay (seymour/in-neighbors + unedited control + adversarial tests)
  uv run python scripts/replay_witnesses.py run \
    --upstream-root /path/to/built/upstreams \
    --item seymour/in-neighbors --include-controls --negative-tests

  # Full 65-witness + 10-control replay across all 4 pinned toolchains
  uv run python scripts/replay_witnesses.py run \
    --upstream-root /path/to/built/upstreams \
    --jobs 8 --include-controls --negative-tests \
    --out-json /tmp/errata-witness-receipt.json
  ```
  - **Upstream preparation & Mathlib caches:** Clone the three repositories pinned in `upstreams.toml` into `--upstream-root` (`openai-math-stage0`, `ten-proofs`, `formal-math`) at their exact commits, then in each upstream `lean_dir` (`openai-math-stage0/lean`, `ten-proofs`, `formal-math/vp-vnp`, `formal-math/zeta23`) fetch precompiled Mathlib `.olean` artifacts with `lake exe cache get` before building the target module (e.g., `lake build OAI.Combinatorics.SecondNeighborhood.Model` for `seymour` only, avoiding full-repo builds when resource-constrained).
  - **Threat model & verification guarantees:** Each witness replay compiles the edited `[mutation].chain` into an isolated overlay (exit 0 required), verifies in Stage 1 (`Evidence.lean`) that the target instance fails under the edited definitions (and passes with exit 0 on unedited controls), statically rejects metaprogramming/escape tokens (`import`, `run_cmd`, `#eval`, `macro`, `syntax`, `elab`, `set_option`, `axiom`, `opaque`, `unsafe`, `sorry`) in the witness file, and verifies in Stage 2 (`Judgement.lean`) with a per-run 128-bit nonce inside `env.toKernelEnv` that `Refuto.Stage0.Mutant.proved` is a kernel theorem (`.thmInfo`), depends only on `{propext, Classical.choice, Quot.sound}` via `Lean.collectAxioms`, and matches the target instance's kernel `Expr` type (or `Expr.const ``Not []` applied to it) while preserving universe parameters (`levelParams`).
- **Blind review (`errata review --blind`):** Blind packets omit edit IDs, categories, rationales, witness paths, `stage0/` evidence files, and sampling seeds, using opaque `packet_id` and `CARD-NNN` identifiers (and a fresh random seed unless `--seed` is explicitly passed). Unedited controls naturally present identical `original_source` and `edited_source` text (with an empty `unified_diff`) as the reviewer sanity check (`unedited-identical`).

## Repository Layout

| Path | Contents |
|---|---|
| `upstreams.toml` | Pinned upstream commits and Lean 4 toolchains |
| `selection.json` | Frozen 10-development split, 100 planted edits + 10 controls, pre-audit labels, witness links |
| `developments/` | Per-development TOML manifests, calibration generated edits, and TOML-only separation control |
| `snapshots/` | Exact frozen upstream target Lean definition files for 100% offline diffing & blind review |
| `stage0/` | 10 pinned Stage 0 Lean 4 evidence/helper modules (`Refuto.Stage0.*`, byte-identical to `8d6d290`) |
| `witnesses/` | 65 frozen Lean 4 witness files (60 instance-falsifying, 5 instance-preserving) and `analytical-zeta23.md` |
| `scripts/replay_witnesses.py` | Standalone hardened Lean kernel witness replay script and portable JSON spec exporter |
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
