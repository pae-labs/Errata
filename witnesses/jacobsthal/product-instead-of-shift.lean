/-- For `n = 2` and `a = 2` the two integers are `2 · 0` and `2 · 1`, both even. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 1 2 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 2 (by norm_num) (by rw [Nat.prime_two.primeFactors]; rfl) 2
  interval_cases i <;> revert hc <;> decide
