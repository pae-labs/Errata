open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- With a product over the bit vectors, `g_n = x` and `n` bits give `x ^ (2 ^ n)`. -/
theorem Refuto.Stage0.Mutant.proved.{u} :
    ¬ ∀ (F : Type u) [Field F], twoPowPowers F ∉ VNP F := by
  intro h
  refine h (ULift.{u} ℚ) ⟨fun n => n, fun n => X (Sum.inl ()), ⟨1, fun n => ⟨?_, ?_, ?_⟩⟩,
    fun n => ?_⟩
  · show Fintype.card (Unit ⊕ Fin n) ≤ n ^ 1 + 1
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, pow_one]
    omega
  · show (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin n) (ULift.{u} ℚ)).totalDegree ≤ n ^ 1 + 1
    rw [totalDegree_X]
    omega
  · exact computes_mono ((computes_one_iff _).2 (Or.inl ⟨_, rfl⟩)) (by omega)
  · show (X () ^ 2 ^ n : MvPolynomial Unit (ULift.{u} ℚ)) = ∏ e : Fin n → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) (X (Sum.inl ()))
    simp
