/-- A sum gate may now have itself as its second summand, and `f = 0 + f`: the list `0, x + y` is a circuit with two gates. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (Statement.Computes (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 3 ∧
      ¬ Statement.Computes (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 2) := by
  rintro ⟨-, h⟩
  refine h ⟨fun k => if k = 0 then MvPolynomial.C 0 else MvPolynomial.X 0 + MvPolynomial.X 1,
    fun k hk => ?_, 1, by omega, by simp⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact Or.inr (Or.inl ⟨0, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, 1, by omega, by simp⟩))
