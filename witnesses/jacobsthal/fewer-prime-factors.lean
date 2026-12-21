/-- With `ω(n) < 1` only `n = 1` is left, and every integer is coprime to `1`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ¬ OAI.Erdos970.NumberTheoryLean.Targets.IsJacobsthalBound 1 1 := by
  intro h
  apply h
  intro n hn hk a
  have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
  have h1 : n = 1 := by
    rcases Nat.primeFactors_eq_empty.mp hempty with h0 | h1
    · omega
    · exact h1
  subst h1
  exact ⟨0, by norm_num, Nat.coprime_one_right _⟩
