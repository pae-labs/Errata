/-- With `d = 0` allowed, the constant progression `0, 0, 0` fits in eight positions. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ OAI.QuantitativeVanDerWaerden.HasMonoAP Refuto.Stage0.VanDerWaerden.c8 3 8 := by
  intro h
  exact h ⟨0, 0, by omega, fun j _ => by simp⟩
