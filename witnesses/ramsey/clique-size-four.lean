/-- Three vertices span no `K_4`, so the one-colour colouring of `K_3` counts as triangle-free. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle 3 1 :=
  fun h => h (fun _ => 0) fun _ => SimpleGraph.cliqueFree_of_card_lt (by simp)
