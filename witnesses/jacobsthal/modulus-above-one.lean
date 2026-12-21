/-- No `n > 1` has zero prime factors, so every `m`, even `0`, is a bound for `k = 0`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 0 0 := by
  intro h
  apply h
  intro n hn hk a
  have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  rcases Nat.primeFactors_eq_empty.mp hempty with h0 | h1 <;> omega
