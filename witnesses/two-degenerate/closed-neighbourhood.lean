/-- The centre `0` now counts itself, so it lies in the set and the value is not `{1}`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (TwoDegenerateGraphs.neighborsWithin Refuto.Stage0.TwoDegenerate.star {0, 1} 0 = {1}) := by
  intro h
  have h0 : (0 : Fin 4) ∈
      TwoDegenerateGraphs.neighborsWithin Refuto.Stage0.TwoDegenerate.star {0, 1} 0 := by
    simp [TwoDegenerateGraphs.neighborsWithin]
  rw [h] at h0
  exact absurd h0 (by decide)
