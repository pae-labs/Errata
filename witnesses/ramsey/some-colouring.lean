/-- The colouring of `K_5` with every edge of colour 0 has a monochromatic triangle, so some colouring has one. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle 5 2 := by
  intro h
  refine h ⟨fun _ => 0, fun hT => ?_⟩
  exact (Refuto.Stage0.Ramsey.triangleFree_iff_no_monochromatic_triangle _).1 hT 0 1 2
    (by decide) (by decide) (by decide) ⟨rfl, rfl⟩
