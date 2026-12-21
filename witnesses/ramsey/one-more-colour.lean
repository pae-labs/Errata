/-- With a second colour allowed, `mixed3` colours `K_3` without a monochromatic triangle. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle 3 1 :=
  fun h => h Refuto.Stage0.Ramsey.mixed3 Refuto.Stage0.Ramsey.mixed3_triangleFree
