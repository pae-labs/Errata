# Blind Reference Suites

Each subdirectory under `references/` is an immutable, versioned blind reference suite authored from manuscript excerpts (`[claim].reading`) and target Lean 4 signatures alone — with zero visibility into planted edits or audit outputs.

- `v1-claude-blind-56/`: Frozen baseline suite (56 evaluation claims across 8 held-out developments + 7 calibration claims across 2 finite-graph developments).
- `v2-gpt-small/`, `v2-gpt-universal/`, `v2-claude-small/`, `v2-claude-universal/`: Blind suites for the 8 evaluation developments (77–80 claims each, 314 total), authored by `gpt-6.2-sol` and `claude-opus-5-5` under a small-instance / concrete-value prompt and a universal / structural / asymptotic prompt.
- Further suites (for example human-authored anchors) follow the same `manifest.json` + `<development>.lean` layout.
