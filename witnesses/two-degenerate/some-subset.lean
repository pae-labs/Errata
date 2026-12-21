/-- The pendant vertex alone is a nonempty set whose vertex has no neighbour inside it. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ TwoDegenerateGraphs.IsTwoDegenerate Refuto.Stage0.TwoDegenerate.k4pendant := by
  intro h
  apply h
  refine ⟨{4}, ⟨4, by simp⟩, 4, by simp, ?_⟩
  rw [Refuto.Stage0.TwoDegenerate.within_eq]
  decide +kernel
