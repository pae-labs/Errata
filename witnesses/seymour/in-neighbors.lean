/-- With in-neighbors, the first neighborhood of `0` in the triangle `0 → 1 → 2 → 0` is `{2}`, which does not contain `1`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.SeymourSecondNeighborhood.firstNeighbors Refuto.Stage0.Seymour.cycle3 0 = {1} := by
  intro h
  have hmem : (1 : Fin 3) ∈ OAI.SeymourSecondNeighborhood.firstNeighbors Refuto.Stage0.Seymour.cycle3 0 := by
    rw [h]
    exact Finset.mem_singleton_self 1
  unfold OAI.SeymourSecondNeighborhood.firstNeighbors at hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact absurd (show (0 : Fin 3) = 1 + 1 from hmem) (by decide)
