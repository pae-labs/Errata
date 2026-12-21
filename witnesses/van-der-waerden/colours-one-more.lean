/-- A positive infimum of a set of naturals belongs to the set. -/
theorem Refuto.Stage0.Mutant.mem_of_sInf_eq {s : Set ℕ} {n : ℕ} (hn : 0 < n)
    (h : sInf s = n) : n ∈ s := by
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by omega : 0 < sInf s))
  rwa [h] at hmem

/-- `W 0 2` now uses one colour, and one point holds no two-term progression, so it is not `1`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ∀ r : ℕ, OAI.QuantitativeVanDerWaerden.W r 2 = r + 1 := by
  intro h
  have h0 := h 0
  unfold OAI.QuantitativeVanDerWaerden.W at h0
  obtain ⟨-, hR⟩ := Refuto.Stage0.Mutant.mem_of_sInf_eq (by omega) h0
  obtain ⟨a, d, hd, hlt, -⟩ := hR fun _ => 0
  omega
