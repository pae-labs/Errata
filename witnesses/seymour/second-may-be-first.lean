/-- In the transitive triangle `2` is reached by `0 → 1 → 2`, and being a first neighbor of `0` no longer excludes it. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.SeymourSecondNeighborhood.secondNeighbors Refuto.Stage0.Seymour.trans3 0 = ∅ := by
  intro h
  have hmem : (2 : Fin 3) ∈ OAI.SeymourSecondNeighborhood.secondNeighbors Refuto.Stage0.Seymour.trans3 0 := by
    unfold OAI.SeymourSecondNeighborhood.secondNeighbors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by decide, 1, show (0 : Fin 3) < 1 by decide, show (1 : Fin 3) < 2 by decide⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem
