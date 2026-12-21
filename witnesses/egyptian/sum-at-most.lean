/-- The empty sum is `0 ≤ 4/5`, so the expansion with no terms qualifies. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ ∃ n : Fin 0 → ℕ,
      OAI.Problem337.IsEgyptianExpansion (((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) n := by
  intro h
  refine h ⟨Fin.elim0, fun i => i.elim0, Subsingleton.strictMono _, ?_⟩
  norm_num
