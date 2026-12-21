-- fuzz-upstream: formal-math-zeta23
import ChallengeDeps

namespace Refuto.Fuzz.Oracle.Zeta23
open Classical

-- A nontrivial zero is a zeta zero whose real part lies in the open critical strip.
theorem nontrivial_zero_iff_open_strip :
    ∀ ρ : ℂ, IsNontrivialZero ρ ↔
      riemannZeta ρ = 0 ∧ ρ.re ∈ Set.Ioo (0 : ℝ) 1 := sorry

-- Window membership uses the ordinate and includes only the upper endpoint.
theorem zeros_in_iff_ordinate_in_ioc :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      ∀ ρ : ℂ, ρ ∈ zerosIn T₁ T₂ ↔
        riemannZeta ρ = 0 ∧ ρ.re ∈ Set.Ioo (0 : ℝ) 1 ∧
          ρ.im ∈ Set.Ioc T₁ T₂ := sorry

-- A nontrivial zero has multiplicity one exactly when the derivative is nonzero.
theorem simple_zero_iff_derivative_ne_zero :
    ∀ ρ : ℂ, IsNontrivialZero ρ →
      (zeroMult ρ = 1 ↔ deriv riemannZeta ρ ≠ 0) := sorry

-- The total count sums the orders of vanishing over the zeros in the window.
theorem total_count_eq_sum_of_orders :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      ∀ h : (zerosIn T₁ T₂).Finite,
        Ncount T₁ T₂ =
          Finset.sum h.toFinset (fun ρ : ℂ => (analyticOrderAt riemannZeta ρ).toNat) := sorry

-- The distinct count gives each zero in the window one contribution.
theorem distinct_count_eq_finset_card :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      ∀ h : (zerosIn T₁ T₂).Finite, Ndist T₁ T₂ = h.toFinset.card := sorry

-- The distinct critical-line count equals the number of ordinates giving a zero at real part one half.
theorem critical_line_count_eq_ordinate_card :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      N0star T₁ T₂ =
        ({t : ℝ | t ∈ Set.Ioc T₁ T₂ ∧ riemannZeta (Complex.mk (1 / 2) t) = 0}).ncard := sorry

-- The simple critical-line count selects the zeros on the line with nonzero derivative.
theorem simple_critical_line_count_eq_card_of_derivative_ne_zero :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      N0simple T₁ T₂ =
        ({ρ : ℂ | ρ ∈ zerosIn T₁ T₂ ∧ ρ.re = (1 : ℝ) / 2 ∧
          deriv riemannZeta ρ ≠ 0}).ncard := sorry

-- Each count is additive when a finite window is split at an interior ordinate.
theorem counts_add_across_adjacent_windows :
    ∀ T₁ T T₂ : ℝ, 0 ≤ T₁ → T₁ < T → T < T₂ →
      (zerosIn T₁ T₂).Finite →
      Ncount T₁ T₂ = Ncount T₁ T + Ncount T T₂ ∧
      Ndist T₁ T₂ = Ndist T₁ T + Ndist T T₂ ∧
      N0star T₁ T₂ = N0star T₁ T + N0star T T₂ ∧
      N0simple T₁ T₂ = N0simple T₁ T + N0simple T T₂ := sorry

-- The simple, critical-line, distinct, and multiplicity counts are ordered in that sequence.
theorem zero_count_hierarchy :
    ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → T₁ < T₂ →
      (zerosIn T₁ T₂).Finite →
      N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧
      N0star T₁ T₂ ≤ Ndist T₁ T₂ ∧
      Ndist T₁ T₂ ≤ Ncount T₁ T₂ := sorry

-- The Montgomery–Taylor proportion bound can be expressed using the cotangent of its window angle.
theorem montgomery_taylor_proportion_le_iff :
    let θ : ℝ := 1 / Real.sqrt 2
    ∀ p : ℝ, p ≤ 2 - 1 / cMT ↔
      p + θ * (Real.cos θ / Real.sin θ) ≤ (3 : ℝ) / 2 := sorry

end Refuto.Fuzz.Oracle.Zeta23
