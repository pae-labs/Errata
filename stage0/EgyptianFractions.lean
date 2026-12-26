import OAI.NumberTheory.EgyptianFractions.Defs

/-!
# Stage 0 evidence: short Egyptian fractions

Small instances checked against the upstream definitions
`IsEgyptianExpansion`, `egyptianLength` and `maxEgyptianLength`. This file
imports the upstream definitions only. The three facts it needs about the
defining infimum and maximum are proved here, so nothing depends on upstream
lemmas or on the module that proves the theorem.

The preprint's introduction defines `N(a, b)`, for `1 ≤ a < b`, as the least
`k` with `a / b = 1 / n₁ + ⋯ + 1 / n_k` and `2 ≤ n₁ < ⋯ < n_k`, and
`N(b) = max_{1 ≤ a < b} N(a, b)`. It also states `N(1, b) = 1` for `b ≥ 2`.
Worked out by hand from that reading: `N(4, 5) = 3`, attained by
`4/5 = 1/2 + 1/4 + 1/20`, with no expansion of length 0, 1 or 2.

This evidence checks the definition of the least length only. It says nothing
about the double-logarithmic bounds of the main theorem.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.EgyptianFractions

open OAI.Problem337

/-! ## Three facts about the definitions -/

/-- The least length is at most any witnessed length. -/
theorem length_le_of_expansion {a b k : ℕ}
    (h : ∃ n : Fin k → ℕ, IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    egyptianLength a b ≤ k :=
  Nat.sInf_le h

/-- If some expansion exists, there is one of the least length. -/
theorem length_attained_of_exists {a b : ℕ}
    (h : ∃ k : ℕ, ∃ n : Fin k → ℕ, IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    ∃ n : Fin (egyptianLength a b) → ℕ, IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n :=
  Nat.sInf_mem h

/-- The maximum over proper numerators bounds each of them. -/
theorem length_le_max {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    egyptianLength a b ≤ maxEgyptianLength b := by
  have h := Finset.le_sup (f := fun a => if 1 ≤ a then egyptianLength a b else 0)
    (Finset.mem_range.mpr hab)
  simpa [maxEgyptianLength, ha] using h

/-! ## Instances -/

/-- `4/5 = 1/2 + 1/4 + 1/20`. -/
theorem expansion_four_fifths :
    IsEgyptianExpansion (((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) ![2, 4, 20] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · simp [Fin.sum_univ_three]
    norm_num

theorem no_expansion_zero :
    ¬ ∃ n : Fin 0 → ℕ, IsEgyptianExpansion (((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) n := by
  rintro ⟨n, -, -, hsum⟩
  norm_num at hsum

/-- One term would need `1 / n = 4 / 5`, that is `4 n = 5`. -/
theorem no_expansion_one :
    ¬ ∃ n : Fin 1 → ℕ, IsEgyptianExpansion (((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) n := by
  rintro ⟨n, h2, -, hsum⟩
  have h0 := h2 0
  have hpos : (0 : ℚ) < n 0 := by exact_mod_cast (by omega : 0 < n 0)
  simp at hsum
  have hq : (4 : ℚ) * n 0 = 5 := by
    field_simp at hsum
    linarith
  have hn : 4 * n 0 = 5 := by exact_mod_cast hq
  omega

/-- Two terms `2 ≤ n₀ < n₁` would need `5 (n₀ + n₁) = 4 n₀ n₁`. That forces
`n₀ = 2`, and then `3 n₁ = 10`. -/
theorem no_expansion_two :
    ¬ ∃ n : Fin 2 → ℕ, IsEgyptianExpansion (((4 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)) n := by
  rintro ⟨n, h2, hmono, hsum⟩
  have h0 := h2 0
  have h1 := h2 1
  have hlt : n 0 < n 1 := hmono (by decide)
  have hp0 : (0 : ℚ) < n 0 := by exact_mod_cast (by omega : 0 < n 0)
  have hp1 : (0 : ℚ) < n 1 := by exact_mod_cast (by omega : 0 < n 1)
  simp [Fin.sum_univ_two] at hsum
  have hq : (5 : ℚ) * (n 0 + n 1) = 4 * n 0 * n 1 := by
    field_simp at hsum
    linarith
  have hn : 5 * (n 0 + n 1) = 4 * n 0 * n 1 := by exact_mod_cast hq
  have hsmall : n 0 ≤ 2 := by
    by_contra hbig
    have h3 : 3 ≤ n 0 := by omega
    nlinarith [Nat.mul_le_mul_right (n 1) h3]
  have h02 : n 0 = 2 := by omega
  rw [h02] at hn
  omega

/-- The upstream least length of `4/5` is `3`. Both bounds go through the two
facts about the defining infimum, not through evaluating `sInf`. -/
theorem egyptianLength_four_fifths : egyptianLength 4 5 = 3 := by
  apply le_antisymm
  · exact length_le_of_expansion ⟨_, expansion_four_fifths⟩
  · obtain ⟨n, hn⟩ :=
      length_attained_of_exists (a := 4) (b := 5) ⟨3, _, expansion_four_fifths⟩
    by_contra hge
    have hlt : egyptianLength 4 5 < 3 := by omega
    clear hge
    generalize egyptianLength 4 5 = k at n hn hlt
    interval_cases k
    · exact no_expansion_zero ⟨n, hn⟩
    · exact no_expansion_one ⟨n, hn⟩
    · exact no_expansion_two ⟨n, hn⟩

/-- The preprint's own example: `N(1, b) = 1` for every `b ≥ 2`. -/
theorem egyptianLength_one (b : ℕ) (hb : 2 ≤ b) : egyptianLength 1 b = 1 := by
  have hexp : IsEgyptianExpansion (((1 : ℕ) : ℚ) / (b : ℚ)) (fun _ : Fin 1 => b) :=
    ⟨fun _ => hb, Subsingleton.strictMono _, by simp⟩
  apply le_antisymm (length_le_of_expansion ⟨_, hexp⟩)
  obtain ⟨n, -, -, hsum⟩ := length_attained_of_exists ⟨1, _, hexp⟩
  by_contra hlt
  have hzero : egyptianLength 1 b = 0 := by omega
  generalize egyptianLength 1 b = k at n hsum hzero
  subst hzero
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp at hsum
  exact hb0 hsum.symm

/-- Link to the quantity in the main theorem: `N(5) ≥ N(4, 5) = 3`. -/
theorem maxEgyptianLength_five_ge : 3 ≤ maxEgyptianLength 5 := by
  rw [← egyptianLength_four_fifths]
  exact length_le_max (by norm_num) (by norm_num)

end Refuto.Stage0.EgyptianFractions

#print axioms Refuto.Stage0.EgyptianFractions.expansion_four_fifths
#print axioms Refuto.Stage0.EgyptianFractions.no_expansion_zero
#print axioms Refuto.Stage0.EgyptianFractions.no_expansion_one
#print axioms Refuto.Stage0.EgyptianFractions.no_expansion_two
#print axioms Refuto.Stage0.EgyptianFractions.egyptianLength_four_fifths
#print axioms Refuto.Stage0.EgyptianFractions.egyptianLength_one
#print axioms Refuto.Stage0.EgyptianFractions.maxEgyptianLength_five_ge
#print axioms Refuto.Stage0.EgyptianFractions.length_le_of_expansion
#print axioms Refuto.Stage0.EgyptianFractions.length_attained_of_exists
#print axioms Refuto.Stage0.EgyptianFractions.length_le_max
