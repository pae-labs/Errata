/-- With `i ≤ m` the interval for `m = 0` still holds one integer, which is coprime to `1`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 0 0 := by
  intro h
  apply h
  intro n hn hk a
  have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
  have h1 : n = 1 := by
    rcases Nat.primeFactors_eq_empty.mp hempty with h0 | h1
    · omega
    · exact h1
  subst h1
  exact ⟨0, le_refl 0, Nat.coprime_one_right _⟩
