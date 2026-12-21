/-- `K_4` with one colour also forces a triangle, so the supremum is at least 4 if the set is bounded and 0 if it is not; it is never 3. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (ErdosProblems.MulticolourTriangleRamsey.triangleRamseyNumber 1 = 3) := by
  intro h
  have h' : sSup {n : ℕ | ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle n 1} = 3 := h
  have h4 : ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle 4 1 :=
    Refuto.Stage0.Ramsey.forces_mono Refuto.Stage0.Ramsey.forces_three_one (by omega)
  by_cases hb : BddAbove {n : ℕ | ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle n 1}
  · have h5 := le_csSup hb
      (show 4 ∈ {n : ℕ | ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle n 1} from h4)
    omega
  · have h0 : sSup {n : ℕ | ErdosProblems.MulticolourTriangleRamsey.ForcesMonochromaticTriangle n 1} = 0 := by
      rw [csSup_of_not_bddAbove hb]
      simp
    omega
