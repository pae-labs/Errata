/-- A product gate now needs two different earlier gates, so with two gates there is no product at all: both entries have degree at most one, and `x * x` has degree two. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (Statement.Computes (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 2 ∧
      ¬ Statement.Computes (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 1) := by
  rintro ⟨⟨l, hl, k, hk, e⟩, -⟩
  have h0 : (l 0).totalDegree ≤ 1 := by
    rcases hl 0 (by omega) with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
    · rw [h, MvPolynomial.totalDegree_X]
    · rw [h, MvPolynomial.totalDegree_C]
      omega
    · omega
    · omega
  have h1 : (l 1).totalDegree ≤ 1 := by
    rcases hl 1 (by omega) with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, -⟩
    · rw [h, MvPolynomial.totalDegree_X]
    · rw [h, MvPolynomial.totalDegree_C]
      omega
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [h]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le h0 h0)
    · omega
  have h2 : (l k).totalDegree = 2 := by
    rw [e, ← pow_two, MvPolynomial.totalDegree_X_pow]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · omega
  · omega
