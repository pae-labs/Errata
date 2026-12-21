/-- The sink `2` of the transitive triangle has no arc to `1`, and `1` has the in-neighbor `0`, so `1` enters the second neighborhood of `2`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.SeymourSecondNeighborhood.secondNeighbors Refuto.Stage0.Seymour.trans3 2 = ∅ := by
  intro h
  have hmem : (1 : Fin 3) ∈ OAI.SeymourSecondNeighborhood.secondNeighbors Refuto.Stage0.Seymour.trans3 2 := by
    unfold OAI.SeymourSecondNeighborhood.secondNeighbors
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by decide, show ¬ (2 : Fin 3) < 1 by decide, 0, show (0 : Fin 3) < 1 by decide⟩
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem
