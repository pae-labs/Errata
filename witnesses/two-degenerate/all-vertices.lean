/-- Every vertex of the whole star would need at most one neighbour, and the centre has three. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ TwoDegenerateGraphs.IsDegenerate 1 Refuto.Stage0.TwoDegenerate.star := by
  intro h
  have h0 := h Finset.univ Finset.univ_nonempty 0 (Finset.mem_univ 0)
  rw [Refuto.Stage0.TwoDegenerate.within_eq] at h0
  revert h0
  decide +kernel
