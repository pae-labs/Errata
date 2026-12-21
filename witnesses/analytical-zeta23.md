# Analytical Separation Witnesses for `zeta23` Window Edits

Three `instance-falsifying` edits in the `zeta23` evaluation development lack closed Lean 4 counterexample files because separating them from the manuscript definition requires a nontrivial zero of the Riemann zeta function `ζ(s)`. As noted in `developments/zeta23.toml`, pinned Mathlib does not currently prove that `ζ` has a nontrivial zero, so Lean cannot exhibit one without first proving its existence.

In the upstream definition, the ordinate window is half-open:

```lean
{ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}
```

1. **`zeta23/window-right-open`**: Changes `T₁ < ρ.im ∧ ρ.im ≤ T₂` to `T₁ < ρ.im ∧ ρ.im < T₂` (`(T₁, T₂]` → `(T₁, T₂)`). A nontrivial zero with ordinate `b` lies in neither `(a, b)` nor `(b, c)`, breaking `zerosIn_adjacent` and `counts_additive`.
2. **`zeta23/window-left-closed`**: Changes `T₁ < ρ.im ∧ ρ.im ≤ T₂` to `T₁ ≤ ρ.im ∧ ρ.im ≤ T₂` (`(T₁, T₂]` → `[T₁, T₂]`). A nontrivial zero with ordinate `b` lies in both `[a, b]` and `[b, c]`, and in the empty window `[b, b]`, breaking `zerosIn_adjacent`, `zerosIn_eq_empty_of_le`, and `counts_empty_window`.
3. **`zeta23/window-absolute-ordinate`**: Changes `T₁ < ρ.im ∧ ρ.im ≤ T₂` to `T₁ < abs ρ.im ∧ abs ρ.im ≤ T₂`. The complex conjugate of a nontrivial zero with ordinate in `(T₁, T₂]` has negative ordinate and is erroneously included, breaking `mem_zerosIn_iff`. (All four counting functions double, leaving the asymptotic main statement unchanged.)
