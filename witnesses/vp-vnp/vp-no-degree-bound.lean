open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- Without the bound on the degree, one variable and `n + 1` gates put `x ^ (2 ^ n)` in VP. -/
theorem Refuto.Stage0.Mutant.proved.{u} : ¬ ∀ (F : Type u) [Field F],
    (∀ n, Fintype.card ((twoPowPowers F).vars n) = 1 ∧
      Computes ((twoPowPowers F).poly n) (n + 1)) ∧ twoPowPowers F ∉ VP F := by
  intro h
  refine (h (ULift.{u} ℚ)).2 ⟨1, fun n => ⟨?_, ?_⟩⟩
  · show Fintype.card Unit ≤ n ^ 1 + 1
    rw [Fintype.card_unit]
    omega
  · rw [pow_one]
    exact computes_pow_two_pow () n
