/-- With `√2` in place of `1/√2` in the denominator the constant is `2p/(1 + 2p)` with `p = θ tan θ < 0.61`, so it is below `3/4`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (3 / 4 < cMT ∧ 2 / 3 < 2 - 1 / cMT ∧ 5 / 6 < 3 / 2 - cMT⁻¹ / 2) := by
  rintro ⟨h, -, -⟩
  obtain ⟨hpl, hpu⟩ := Refuto.Stage0.Zeta23.theta_tan_bounds
  have hr : Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hq : Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) =
      2 * (1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2)) := by
    rw [← mul_assoc, ← hr]
  unfold cMT at h
  rw [hq, lt_div_iff₀ (by linarith)] at h
  linarith
