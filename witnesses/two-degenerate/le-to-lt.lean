/-- A single vertex of the edgeless graph would need fewer than `0` neighbours. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ TwoDegenerateGraphs.IsDegenerate 0 (⊥ : SimpleGraph (Fin 3)) := by
  intro h
  obtain ⟨v, -, hv⟩ := h {0} ⟨0, by simp⟩
  exact Nat.not_lt_zero _ hv
