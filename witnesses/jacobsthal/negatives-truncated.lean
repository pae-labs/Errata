/-- `-5` and `-4` are both truncated to `0`, which is not coprime to `2`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 1 2 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 2 (by norm_num) (by rw [Nat.prime_two.primeFactors]; rfl) (-5)
  interval_cases i <;> revert hc <;> decide
