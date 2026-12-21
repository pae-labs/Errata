/-- Every vertex of `K_{3,3}` has at most three neighbours, so it passes the bound `3`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ TwoDegenerateGraphs.IsTwoDegenerate Refuto.Stage0.TwoDegenerate.k33 := by
  intro h
  apply h
  simp only [TwoDegenerateGraphs.IsTwoDegenerate, TwoDegenerateGraphs.IsDegenerate,
    Refuto.Stage0.TwoDegenerate.within_eq]
  decide +kernel
