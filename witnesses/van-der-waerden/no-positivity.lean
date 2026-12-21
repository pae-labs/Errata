/-- With zero colours the empty interval is Ramsey, so without `0 < N` the infimum is `0`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ∀ k : ℕ, OAI.QuantitativeVanDerWaerden.W 0 k = 1 := by
  intro h
  have h0 := h 0
  have hzero : OAI.QuantitativeVanDerWaerden.W 0 0 = 0 := by
    unfold OAI.QuantitativeVanDerWaerden.W
    exact Nat.sInf_eq_zero.mpr (Or.inl fun c => (c 0).elim0)
  omega
