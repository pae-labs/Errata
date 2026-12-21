-- fuzz-upstream: formal-math-zeta23
import ChallengeDeps

namespace Refuto.Fuzz.Oracle.Zeta23
open Classical

-- The window (T₁,T₂] is empty when T₂ ≤ T₁, so it contains no zeros.
theorem zerosIn_eq_empty_of_le :
    ∀ T₁ T₂ : ℝ, T₂ ≤ T₁ → zerosIn T₁ T₂ = ∅ := sorry

-- All four counting functions N, N_d, N₀*, N₀ˢ vanish on an empty window (T₂ ≤ T₁).
theorem counts_vanish_of_le :
    ∀ T₁ T₂ : ℝ, T₂ ≤ T₁ →
      Ncount T₁ T₂ = 0 ∧ Ndist T₁ T₂ = 0 ∧ N0star T₁ T₂ = 0 ∧ N0simple T₁ T₂ = 0 := sorry

-- Characterisation: ρ is counted in the window iff ζ(ρ)=0, 0<β<1 and T₁ < γ ≤ T₂.
theorem mem_zerosIn_iff :
    ∀ (T₁ T₂ : ℝ) (ρ : ℂ), ρ ∈ zerosIn T₁ T₂ ↔
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂) := sorry

-- Monotonicity of the zero set in the window (T₁,T₂].
theorem zerosIn_mono :
    ∀ T₁ T₂ T₁' T₂' : ℝ, T₁' ≤ T₁ → T₂ ≤ T₂' → zerosIn T₁ T₂ ⊆ zerosIn T₁' T₂' := sorry

-- Half-open windows (T₁,T₂] and (T₂,T₃] split (T₁,T₃] disjointly.
theorem zerosIn_split :
    ∀ T₁ T₂ T₃ : ℝ, T₁ ≤ T₂ → T₂ ≤ T₃ →
      zerosIn T₁ T₃ = zerosIn T₁ T₂ ∪ zerosIn T₂ T₃ ∧
      Disjoint (zerosIn T₁ T₂) (zerosIn T₂ T₃) := sorry

-- Trivial zeros −2, −4, … are never counted as nontrivial zeros.
theorem trivial_zero_not_mem :
    ∀ (T₁ T₂ : ℝ) (n : ℕ), (-2 * ((n : ℂ) + 1)) ∉ zerosIn T₁ T₂ := sorry

-- The chain N₀ˢ ≤ N₀* ≤ N_d (for any window with finitely many zeros).
theorem N0simple_le_N0star_le_Ndist :
    ∀ T₁ T₂ : ℝ, (zerosIn T₁ T₂).Finite →
      N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧ N0star T₁ T₂ ≤ Ndist T₁ T₂ := sorry

-- N_d ≤ N: counting with multiplicity m_ρ ≥ 1 dominates counting distinct zeros.
theorem Ndist_le_Ncount :
    ∀ T₁ T₂ : ℝ, (zerosIn T₁ T₂).Finite →
      (∀ ρ ∈ zerosIn T₁ T₂, 1 ≤ zeroMult ρ) → Ndist T₁ T₂ ≤ Ncount T₁ T₂ := sorry

-- The multiplicity m_ρ is the order of vanishing: it is 0 wherever ζ does not vanish.
theorem zeroMult_eq_zero_of_ne_zero :
    ∀ s : ℂ, riemannZeta s ≠ 0 → zeroMult s = 0 := sorry

-- c_MT⁻¹ = 1/2 + (1/√2)·cot(1/√2), and 1/2 < c₁* < 1 (so 2 − c_MT⁻¹ ∈ (0,1)).
theorem cMT_inv_closed_form_and_bounds :
    cMT⁻¹ = 1 / 2 + 1 / Real.sqrt 2 * Real.cot (1 / Real.sqrt 2) ∧
      (1 / 2 : ℝ) < cMT ∧ cMT < 1 := sorry

end Refuto.Fuzz.Oracle.Zeta23
