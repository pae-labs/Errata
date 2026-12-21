/-- With the bound `a + 3 * d < 9` the difference is at most `2`, and the colouring has no
monochromatic three-term progression with difference `1` or `2`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.QuantitativeVanDerWaerden.HasMonoAP Refuto.Stage0.VanDerWaerden.c8 3 9 := by
  rintro ⟨a, d, hd, hlt, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have key : ∀ a < 9, ∀ d < 3, 0 < d →
      ¬ (Refuto.Stage0.VanDerWaerden.c8 (a + 1 * d) = Refuto.Stage0.VanDerWaerden.c8 a ∧
        Refuto.Stage0.VanDerWaerden.c8 (a + 2 * d) = Refuto.Stage0.VanDerWaerden.c8 a) := by
    decide
  exact key a (by omega) d (by omega) hd ⟨h1, h2⟩
