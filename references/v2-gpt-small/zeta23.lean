-- fuzz-upstream: formal-math-zeta23
import ChallengeDeps

namespace Refuto.Fuzz.Oracle.Zeta23
open Classical

-- The trivial zero at −2 and the pole at 1 are excluded from the nontrivial zeros.
theorem trivial_zero_and_pole_excluded :
    ¬ IsNontrivialZero (-2 : ℂ) ∧ ¬ IsNontrivialZero (1 : ℂ) := sorry

-- A unit window includes a nontrivial zero at its upper endpoint.
theorem unit_window_includes_upper_endpoint (ρ : ℂ) (h : 1 ≤ ρ.im) :
    ρ ∈ zerosIn (ρ.im - 1) ρ.im ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := sorry

-- A unit window excludes a point at its lower endpoint.
theorem unit_window_excludes_lower_endpoint (ρ : ℂ) (h : 0 ≤ ρ.im) :
    ρ ∉ zerosIn ρ.im (ρ.im + 1) := sorry

-- A negative ordinate is excluded from the unit window ending at its absolute value.
theorem unit_window_excludes_negative_ordinate (ρ : ℂ) (h : ρ.im ≤ -1) :
    ρ ∉ zerosIn (-ρ.im - 1) (-ρ.im) := sorry

-- One zero contributes one to the distinct count and its order to the weighted count.
theorem singleton_window_counts (T : ℝ) (ρ : ℂ) (hT : 0 < T)
    (h : zerosIn 0 T = {ρ}) :
    Ndist 0 T = 1 ∧ Ncount 0 T = (analyticOrderAt riemannZeta ρ).toNat := sorry

-- Two distinct zeros contribute two to the distinct count and the sum of their orders to the weighted count.
theorem two_zero_window_counts (T : ℝ) (ρ σ : ℂ) (hT : 0 < T) (hne : ρ ≠ σ)
    (h : zerosIn 0 T = {ρ, σ}) :
    Ndist 0 T = 2 ∧ Ncount 0 T = zeroMult ρ + zeroMult σ := sorry

-- The distinct critical-line count in a singleton window is one exactly at real part one half.
theorem singleton_critical_line_count (T : ℝ) (ρ : ℂ) (hT : 0 < T)
    (h : zerosIn 0 T = {ρ}) :
    N0star 0 T = 1 ↔ ρ.re = (1 / 2 : ℝ) := sorry

-- The simple critical-line count in a singleton window is one exactly when the zero is on the line and ζ′ is nonzero.
theorem singleton_simple_critical_line_count (T : ℝ) (ρ : ℂ) (hT : 0 < T)
    (h : zerosIn 0 T = {ρ}) :
    N0simple 0 T = 1 ↔ ρ.re = (1 / 2 : ℝ) ∧ deriv riemannZeta ρ ≠ 0 := sorry

-- The modulus-one Dirichlet character gives the four zeta counts on a unit window.
theorem modulus_one_unit_window_counts (T : ℝ) (hT : 0 ≤ T) :
    NcountL (1 : DirichletCharacter ℂ 1) T (T + 1) = Ncount T (T + 1) ∧
    NdistL (1 : DirichletCharacter ℂ 1) T (T + 1) = Ndist T (T + 1) ∧
    N0starL (1 : DirichletCharacter ℂ 1) T (T + 1) = N0star T (T + 1) ∧
    N0simpleL (1 : DirichletCharacter ℂ 1) T (T + 1) = N0simple T (T + 1) := sorry

-- The reciprocal Montgomery–Taylor constant is one half plus θ cot θ at θ = 1/√2.
theorem montgomery_taylor_reciprocal :
    cMT⁻¹ = (1 / 2 : ℝ) + (1 / Real.sqrt 2) *
      (Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2)) := sorry

end Refuto.Fuzz.Oracle.Zeta23
