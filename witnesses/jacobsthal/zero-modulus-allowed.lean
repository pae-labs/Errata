/-- With `n = 0` allowed, only `±1` is coprime to the modulus, and `5` is not. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 0 1 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 0 (by simp) 5
  interval_cases i
  revert hc
  decide
