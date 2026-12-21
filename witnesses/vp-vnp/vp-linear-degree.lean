open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- With a linear bound `a n + a` on the degree, `x ^ (n ^ 2)` fails it at `n = a + 2`. -/
theorem Refuto.Stage0.Mutant.proved.{u} : ¬ ∀ (F : Type u) [Field F], squarePowers F ∈ VP F := by
  intro h
  obtain ⟨a, ha⟩ := h (ULift.{u} ℚ)
  have h2 := (ha (a + 2)).2.1
  change (X () ^ (a + 2) ^ 2 : MvPolynomial Unit (ULift.{u} ℚ)).totalDegree ≤
    a * (a + 2) + a at h2
  rw [totalDegree_X_pow] at h2
  nlinarith
