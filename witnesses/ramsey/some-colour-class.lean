/-- No edge of `mono3` has colour 1, so the class of colour 1 has no triangle and `mono3` counts as triangle-free. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ ErdosProblems.MulticolourTriangleRamsey.TriangleFree Refuto.Stage0.Ramsey.mono3 := by
  intro h
  refine h ⟨1, fun t ht => ?_⟩
  obtain ⟨x, y, z, hxy, -, -, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  obtain ⟨hne, e⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).1 hxy
  have e' : (0 : Fin 2) = 1 := e
  exact absurd e' (by decide)
