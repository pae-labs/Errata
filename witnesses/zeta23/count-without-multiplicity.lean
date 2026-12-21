/-- Counting each zero once makes `Ncount` equal to `Ndist`, and the chain `N₀ˢ ≤ N₀* ≤ N_d ≤ N` still holds. -/
theorem Refuto.Stage0.Mutant.proved : ∀ T₁ T₂ : ℝ,
    N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧ N0star T₁ T₂ ≤ Ndist T₁ T₂ ∧ Ndist T₁ T₂ ≤ Ncount T₁ T₂ := by
  intro T₁ T₂
  have hfin := Refuto.Stage0.Zeta23.zerosIn_finite T₁ T₂
  refine ⟨Set.ncard_le_ncard Set.inter_subset_left (hfin.subset Set.inter_subset_left),
    Set.ncard_le_ncard Set.inter_subset_left hfin, ?_⟩
  unfold Ndist Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_ones]
