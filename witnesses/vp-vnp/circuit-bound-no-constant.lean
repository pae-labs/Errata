open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- With the bound `n ^ a` on the size, `a ≥ 1` allows no gate at `n = 0`, and `a = 0` bounds the degree by one, while `x ^ 4` has degree four. -/
theorem Refuto.Stage0.Mutant.proved.{u} : ¬ ∀ (F : Type u) [Field F], squarePowers F ∈ VP F := by
  intro h
  obtain ⟨a, ha⟩ := h (ULift.{u} ℚ)
  rcases a with _ | a
  · have h2 := (ha 2).2.1
    change (X () ^ 2 ^ 2 : MvPolynomial Unit (ULift.{u} ℚ)).totalDegree ≤ 2 ^ 0 + 0 at h2
    rw [totalDegree_X_pow] at h2
    omega
  · have h0 := (ha 0).2.2
    change Computes (X () ^ 0 ^ 2 : MvPolynomial Unit (ULift.{u} ℚ)) (0 ^ (a + 1)) at h0
    rw [zero_pow (n := a + 1) (by omega)] at h0
    exact not_computes_zero _ h0
