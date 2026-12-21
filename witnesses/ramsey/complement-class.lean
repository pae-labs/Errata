/-- With one colour every edge of `K_3` is in the colour class, so its complement has no edge and no triangle. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle 3 1 := by
  intro h
  refine h (fun _ => 0) fun c t ht => ?_
  obtain ⟨x, y, z, hxy, -, -, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [SimpleGraph.compl_adj] at hxy
  exact hxy.2 ((SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).2 ⟨hxy.1, Subsingleton.elim _ _⟩)
