/-- The empty set is now tested too, and it has no vertex at all. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ TwoDegenerateGraphs.IsDegenerate 0 (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  obtain ⟨v, hv, -⟩ := h ∅ trivial
  exact absurd hv (Finset.notMem_empty v)
