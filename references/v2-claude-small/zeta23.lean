-- fuzz-upstream: formal-math-zeta23
import ChallengeDeps

namespace Refuto.Fuzz.Oracle.Zeta23
open Classical

-- An empty (degenerate) window T₁ = T₂ contains no zeros: the window is the half-open (T₁, T₂].
theorem zerosIn_degenerate_empty : zerosIn (3 : ℝ) 3 = ∅ := sorry

-- N(T,T) = 0: zeros are counted only for T₁ < γ ≤ T₂, so a degenerate window has count 0.
theorem Ncount_degenerate_zero : Ncount (3 : ℝ) 3 = 0 := sorry

-- N_d and N₀ˢ vanish on a reversed window (T₁ > T₂): no ordinate satisfies T₁ < γ ≤ T₂.
theorem Ndist_N0simple_reversed_zero : Ndist (5 : ℝ) 2 = 0 ∧ N0simple (5 : ℝ) 2 = 0 := sorry

-- The upper endpoint is included: a nontrivial zero with γ = T₂ lies in the window (T₁, T₂].
theorem zerosIn_upper_endpoint_included :
    ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im = 2 → ρ ∈ zerosIn (1 : ℝ) 2 := sorry

-- The lower endpoint is excluded: nothing with γ = T₁ lies in the window (T₁, T₂].
theorem zerosIn_lower_endpoint_excluded :
    ∀ ρ : ℂ, ρ.im = 1 → ρ ∉ zerosIn (1 : ℝ) 2 := sorry

-- The trivial zero −2 is a zero of ζ but is not a nontrivial zero.
theorem neg_two_trivial_not_nontrivial :
    riemannZeta (-2 : ℂ) = 0 ∧ ¬ IsNontrivialZero (-2 : ℂ) := sorry

-- Points outside the open critical strip (here s = 1 and s = 2) are not nontrivial zeros.
theorem one_two_not_nontrivial : ¬ IsNontrivialZero (1 : ℂ) ∧ ¬ IsNontrivialZero (2 : ℂ) := sorry

-- The multiplicity m_ρ is 0 at a non-zero of ζ (ζ(2) = π²/6 ≠ 0).
theorem zeroMult_two_eq_zero : zeroMult (2 : ℂ) = 0 := sorry

-- The Montgomery–Taylor constant c* = 1/(1/2 + 2^{-1/2} cot 2^{-1/2}) ≈ 0.7533 lies in (1/2, 1).
theorem cMT_bounds : (1 / 2 : ℝ) < cMT ∧ cMT < 1 := sorry

-- Consequently the Theorem D proportion 2 − 1/c* is a positive number below 1.
theorem two_sub_inv_cMT_bounds : (0 : ℝ) < 2 - 1 / cMT ∧ 2 - 1 / cMT < 1 := sorry

end Refuto.Fuzz.Oracle.Zeta23
