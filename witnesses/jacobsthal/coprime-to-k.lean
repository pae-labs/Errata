/-- For `k = 0` the integer must be coprime to `0`, and `5` is not. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 0 1 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 1 (by norm_num) (by simp) 5
  interval_cases i
  revert hc
  decide
