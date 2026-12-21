-- fuzz-upstream: formal-math-zeta23
-- The claims of ../Zeta23.lean, importing ChallengeDeps, the module the planted edits change, in place of Challenge.
import ChallengeDeps

/-!
Source: Alpöge and Furman, “More than two thirds of the zeros of the Riemann
zeta function are simple and on the critical line”, arXiv:2608.13637v2,
https://arxiv.org/pdf/2608.13637v2, §1.1, (1.2), and Lemma 5.6.
The manuscript's Theorem A(i) is `two_thirds_simple_on_critical_line` in
`Challenge` (called Theorem B there): the dyadic simple on-line count is at
least (2/3 − ε) times the multiplicity-weighted count, eventually for every
ε > 0. The manuscript's own Theorem B instead concerns Dirichlet L-functions.

The window is (T₁,T₂] for 0 ≤ T₁ < T₂. At a nontrivial zero the left endpoint
is excluded and the right endpoint is included; negative ordinates are not
folded into the window. The count checks are conditional on a zero or a
hypothetical singleton window, with no certified numerical ordinates or
examples of multiple or off-line zeros. The open strip in the Lean definition
is taken as the domain for the window observations; these checks do not prove
its equivalence to excluding the trivial zeros.

Lemma 5.6 gives `R(ψ_MT) = 1/2 + θ cot θ` for `θ = 1/√2`, where the challenge's
`cMT` is its reciprocal. Equation (1.2) gives the resulting proportion
`2 − R(ψ_MT) = 0.67250…`. These check a neighboring constant, not a finite-T
version of the asymptotic bound or the analytic estimates behind it.
-/

namespace Refuto.Fuzz.Oracle.Zeta23

open Classical

theorem window_endpoints (a b : ℝ) (ρ : ℂ) (ha : 0 ≤ a) (hab : a < b)
    (hρ : IsNontrivialZero ρ) :
    (ρ.im = a → ρ ∉ zerosIn a b) ∧ (ρ.im = b → ρ ∈ zerosIn a b) := sorry

theorem negative_ordinate_excluded (a b : ℝ) (ρ : ℂ) (ha : 0 ≤ a)
    (him : ρ.im < 0) : ρ ∉ zerosIn a b := sorry

theorem singleton_counts (a b : ℝ) (ρ : ℂ) (ha : 0 ≤ a) (hab : a < b)
    (h : zerosIn a b = {ρ}) :
    Ncount a b = zeroMult ρ ∧ Ndist a b = 1 ∧
      N0star a b = (if ρ.re = 1 / 2 then 1 else 0) ∧
      N0simple a b = (if ρ.re = 1 / 2 ∧ zeroMult ρ = 1 then 1 else 0) := sorry

theorem montgomery_taylor_reciprocal :
    cMT⁻¹ = 1 / 2 + (1 / Real.sqrt 2) *
      (Real.cos (1 / Real.sqrt 2) / Real.sin (1 / Real.sqrt 2)) := sorry

theorem montgomery_taylor_proportion :
    (0.67250 : ℝ) < 2 - cMT⁻¹ ∧ 2 - cMT⁻¹ < 0.67251 := sorry

end Refuto.Fuzz.Oracle.Zeta23
