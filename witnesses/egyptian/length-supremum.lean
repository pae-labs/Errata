/-- `4/5 = 1/2 + 1/4 + 1/21 + 1/420` has four terms, so the supremum of the
lengths is not `3` (it is `0`, the lengths being unbounded). -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Problem337.egyptianLength 4 5 = 3 := by
  intro h
  have h4 : 4 ∈ OAI.Problem337.egyptianLengths 4 5 := by
    refine ⟨![2, 4, 21, 420], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · simp [Fin.sum_univ_four]
      norm_num
  rw [OAI.Problem337.egyptianLength] at h
  by_cases hb : BddAbove (OAI.Problem337.egyptianLengths 4 5)
  · have h43 := le_csSup hb h4
    omega
  · rw [csSup_of_not_bddAbove hb, csSup_empty] at h
    simp at h
