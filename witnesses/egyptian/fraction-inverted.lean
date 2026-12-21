/-- The length is now that of `5/4`, and three distinct unit fractions with
denominators at least 2 sum to at most `1/2 + 1/3 + 1/4 < 5/4`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.Problem337.egyptianLength 4 5 = 3 := by
  intro h
  have hne : (OAI.Problem337.egyptianLengths 4 5).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [OAI.Problem337.egyptianLength, hempty, Nat.sInf_empty] at h
    omega
  have hmem : OAI.Problem337.egyptianLength 4 5 ∈ OAI.Problem337.egyptianLengths 4 5 :=
    Nat.sInf_mem hne
  rw [h] at hmem
  obtain ⟨n, h2, hmono, hsum⟩ := hmem
  have h0 := h2 0
  have h01 : n 0 < n 1 := hmono (by decide)
  have h12 : n 1 < n 2 := hmono (by decide)
  have e0 : (1 : ℚ) / (n 0 : ℚ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h0)
  have e1 : (1 : ℚ) / (n 1 : ℚ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n 1))
  have e2 : (1 : ℚ) / (n 2 : ℚ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ n 2))
  rw [Fin.sum_univ_three] at hsum
  norm_num at hsum e0 e1 e2
  linarith
