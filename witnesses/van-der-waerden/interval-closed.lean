/-- With `≤ 8` the progression `0, 4, 8` counts as lying inside eight positions. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ OAI.QuantitativeVanDerWaerden.HasMonoAP Refuto.Stage0.VanDerWaerden.c8 3 8 := by
  intro h
  refine h ⟨0, 4, by omega, by omega, ?_⟩
  intro j hj
  interval_cases j <;> decide
