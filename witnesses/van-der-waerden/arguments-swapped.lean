/-- All `3 ^ 4 = 81` three-colourings of four points have two points of one colour. -/
theorem Refuto.Stage0.Mutant.four_points : ∀ x0 x1 x2 x3 : Fin 3,
    ∃ a < 4, ∃ d < 4, 0 < d ∧ a + d < 4 ∧
      [x0, x1, x2, x3].getD (a + 1 * d) 0 = [x0, x1, x2, x3].getD a 0 := by
  decide

/-- `W 2 3` now reads as three colours and two terms, which four points already force, so it
is at most `4`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ (OAI.QuantitativeVanDerWaerden.W 2 3 = 9) := by
  intro h
  have h4 : OAI.QuantitativeVanDerWaerden.IsRamsey (Fin 3) 2 4 := by
    intro c
    obtain ⟨a, -, d, -, hd, hlt, h1⟩ :=
      Refuto.Stage0.Mutant.four_points (c 0) (c 1) (c 2) (c 3)
    have get : ∀ i < 4, [c 0, c 1, c 2, c 3].getD i 0 = c i := by
      intro i hi
      interval_cases i <;> rfl
    rw [get _ (by omega), get _ (by omega)] at h1
    refine ⟨a, d, hd, by omega, ?_⟩
    intro j hj
    interval_cases j
    · simp
    · exact h1
  have hle : OAI.QuantitativeVanDerWaerden.W 2 3 ≤ 4 := by
    unfold OAI.QuantitativeVanDerWaerden.W
    exact Nat.sInf_le ⟨by norm_num, h4⟩
  omega
