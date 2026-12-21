open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- If the exponent may depend on `n`, then `a = 2 ^ n` allows `2 ^ n` variables. -/
theorem Refuto.Stage0.Mutant.proved.{u} : ¬ ∀ (F : Type u) [Field F],
    (∀ n, ((manyVars F).poly n).totalDegree = 0 ∧ Computes ((manyVars F).poly n) 1) ∧
      manyVars F ∉ VP F := by
  intro h
  obtain ⟨h1, h2⟩ := h (ULift.{u} ℚ)
  refine h2 fun n => ⟨2 ^ n, ?_, ?_, ?_⟩
  · show Fintype.card (Fin (2 ^ n)) ≤ n ^ 2 ^ n + 2 ^ n
    rw [Fintype.card_fin]
    omega
  · rw [(h1 n).1]
    exact Nat.zero_le _
  · have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact computes_mono (h1 n).2 (by omega)
