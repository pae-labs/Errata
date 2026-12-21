/-- The maximum now runs over `a = 1, 2, 3` only, and `1/5`, `2/5 = 1/3 + 1/15`
and `3/5 = 1/2 + 1/10` each have an expansion with at most two terms. -/
theorem Refuto.Stage0.Mutant.proved : ¬ 3 ≤ OAI.Problem337.maxEgyptianLength 5 := by
  have h1 : OAI.Problem337.egyptianLength 1 5 ≤ 1 := by
    refine Refuto.Stage0.EgyptianFractions.length_le_of_expansion ⟨![5], ?_, ?_, ?_⟩
    · intro i
      fin_cases i; simp
    · exact Subsingleton.strictMono _
    · simp
  have h2 : OAI.Problem337.egyptianLength 2 5 ≤ 2 := by
    refine Refuto.Stage0.EgyptianFractions.length_le_of_expansion ⟨![3, 15], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · simp [Fin.sum_univ_two]
      norm_num
  have h3 : OAI.Problem337.egyptianLength 3 5 ≤ 2 := by
    refine Refuto.Stage0.EgyptianFractions.length_le_of_expansion ⟨![2, 10], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · simp [Fin.sum_univ_two]
      norm_num
  have hle : OAI.Problem337.maxEgyptianLength 5 ≤ 2 := by
    unfold OAI.Problem337.maxEgyptianLength
    apply Finset.sup_le
    intro a ha
    have ha4 : a < 4 := by simpa using ha
    interval_cases a <;> simp <;> omega
  omega
