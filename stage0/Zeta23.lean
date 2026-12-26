import ChallengeDeps

/-!
# Stage 0 evidence: two thirds of the zeta zeros are simple and on the critical line

Instances checked against the upstream definitions `IsNontrivialZero`,
`zeroMult`, `zerosIn`, `Ncount`, `Ndist`, `N0star`, `N0simple` and `cMT` of
`ChallengeDeps.lean` (project `zeta23` of `anthropics/formal-math`). This file
imports that module and nothing else. It does not import the module that states
the theorems, and nothing here is derived from the upstream proof.

The reading is the paper's own text: L. Alpöge and R. Furman, "More than two
thirds of the zeros of the Riemann zeta function are simple and on the critical
line", arXiv:2608.13637, Section 1.1. It writes `ρ = β + iγ` for a nontrivial
zero of `ζ(s)` and `m_ρ ≥ 1` for its multiplicity, and defines, for
`0 ≤ T₁ < T₂`,

* `N(T₁, T₂)   = Σ_{T₁ < γ ≤ T₂} m_ρ` (zeros, counted with multiplicity),
* `N_d(T₁, T₂) = #{ρ : T₁ < γ ≤ T₂}` (distinct zeros),
* `N₀*(T₁, T₂) = #{ρ : T₁ < γ ≤ T₂, β = 1/2}` (distinct zeros on the line),
* `N₀ˢ(T₁, T₂) = #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}` (simple zeros on the line),

and notes `N₀ˢ ≤ N₀* ≤ N₀ ≤ N` and `N₀ˢ ≤ Nˢ ≤ N_d ≤ N`. Theorem A(i) reads
"as `T → ∞`, `N₀ˢ(T, 2T) ≥ (2/3 − o(1)) N(T, 2T)`"; with the Montgomery–Taylor
window the constant becomes `2 − c_MT⁻¹ = 0.67250…`, where
`c_MT⁻¹ := 1/2 + (1/√2) cot(1/√2)`. Upstream calls Theorem A(i) "Theorem B".

The objects are transcendental, so there is no finite table to compute. The
expected facts below were worked out by hand from that reading and from
standard facts about `ζ` before being stated against the upstream definitions:

* the trivial zeros `−2, −4, …` are zeros of `ζ`, are simple, and are not
  nontrivial zeros; a zero of `ζ` is nontrivial exactly when it is not one of
  them (functional equation, and `ζ ≠ 0` on `Re s ≥ 1`);
* nontrivial zeros are symmetric under `ρ ↦ conj ρ` and `ρ ↦ 1 − ρ`;
* a zero has multiplicity at least one, a point that is not a zero has
  multiplicity zero, and a zero is simple exactly when `ζ'` does not vanish;
* the windows `(T₁, T₂]` are half-open, so `(a, b]` and `(b, c]` are disjoint
  with union `(a, c]`, and a window with `T₂ ≤ T₁` is empty;
* a window holds finitely many zeros, so no count degenerates;
* `θ = 1/√2`, `sin θ = 0.6496369…`, `cos θ = 0.7602446…`, hence
  `c_MT = 2 θ tan θ / (1 + θ tan θ) = 0.7532960…`, `2 − 1/c_MT = 0.6725007…`
  and `(3 − 1/c_MT)/2 = 0.8362503…`.

No instance exhibits a nontrivial zero: Mathlib does not prove that one
exists. The instances that speak about zeros in a window are therefore general
statements, and an error in the definitions that shows only at an actual zero
(an endpoint of a window, a multiple zero, a zero off the line) cannot be
refuted by Lean here.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.Zeta23

open Complex Set Filter Topology
open scoped ComplexConjugate Real

/-! ## Nontrivial zeros -/

/-- A zero of `ζ` with real part at most `0` is one of the trivial zeros
`−2, −4, …`: by the functional equation
`ζ(1 − u) = 2 (2π)^(−u) Γ(u) cos(πu/2) ζ(u)` with `Re u ≥ 1`, only the cosine
can vanish. -/
theorem trivial_of_zero_of_re_nonpos {ρ : ℂ} (hζ : riemannZeta ρ = 0) (hre : ρ.re ≤ 0) :
    ∃ n : ℕ, ρ = -2 * (n + 1) := by
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hζ
    norm_num at hζ
  have hure : 1 ≤ (1 - ρ).re := by
    rw [sub_re, one_re]
    linarith
  have hu1 : 1 - ρ ≠ 1 := by
    intro h
    exact hρ0 (by linear_combination -h)
  have hun : ∀ n : ℕ, 1 - ρ ≠ -n := by
    intro n h
    have h' := congrArg Complex.re h
    rw [neg_re, natCast_re] at h'
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hun hu1
  rw [sub_sub_cancel, hζ] at hfe
  have hΓ : Gamma (1 - ρ) ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hζu : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hure
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (2 * (π : ℂ)) ^ (-(1 - ρ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => mul_ne_zero two_ne_zero hπ h.1
  have hcos : Complex.cos (π * (1 - ρ) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζu hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have huk : 1 - ρ = 2 * k + 1 := by
    field_simp at hk
    linear_combination hk
  have hk0' : 0 ≤ k := by
    have h' := hure
    rw [huk] at h'
    simpa using h'
  have hk1 : k ≠ 0 := by
    rintro rfl
    exact hu1 (by rw [huk]; simp)
  refine ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have h1 : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have h2 := congrArg (Int.cast : ℤ → ℂ) h1
    push_cast at h2
    exact h2
  rw [hcast]
  linear_combination -huk

/-- `ζ` has no zero on the pole's junk value either: Mathlib sets `ζ(1)` to a
nonzero constant. -/
theorem ne_one_of_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) : ρ ≠ 1 := by
  rintro rfl
  exact riemannZeta_one_ne_zero hζ

/-- The trivial zeros are zeros of `ζ` and are not nontrivial zeros: their real
part `−2(n+1)` is not in `(0, 1)`. -/
theorem trivial_zero_not_nontrivial (n : ℕ) :
    riemannZeta (-2 * (n + 1)) = 0 ∧ ¬ IsNontrivialZero (-2 * (n + 1)) := by
  refine ⟨riemannZeta_neg_two_mul_nat_add_one n, fun h => ?_⟩
  obtain ⟨-, h0, -⟩ := h
  have hre : ((-2 : ℂ) * (n + 1)).re = -2 * (n + 1) := by simp
  rw [hre] at h0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The paper's "nontrivial zero" in its usual meaning: a zero of `ζ` that is
not one of the trivial zeros `−2, −4, …`. Upstream's definition (a zero in the
open strip `0 < Re ρ < 1`) is the same set. The right-hand side is the
hypothesis of Mathlib's `RiemannHypothesis`. -/
theorem isNontrivialZero_iff_not_trivial (ρ : ℂ) :
    IsNontrivialZero ρ ↔ riemannZeta ρ = 0 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
  constructor
  · intro h
    obtain ⟨hζ, h0, h1⟩ := h
    refine ⟨hζ, ?_⟩
    rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * (n + 1)).re = -2 * (n + 1) := by simp
    rw [hre] at h0
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro ⟨hζ, hnt⟩
    have h0 : 0 < ρ.re := by
      by_contra h
      exact hnt (trivial_of_zero_of_re_nonpos hζ (not_lt.mp h))
    have h1 : ρ.re < 1 := by
      by_contra h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
    exact ⟨hζ, by linarith, by linarith⟩

/-- Nontrivial zeros are symmetric about the real axis (`ζ(conj s) = conj ζ(s)`)
and about the point `1/2` (functional equation). -/
theorem isNontrivialZero_symmetries (ρ : ℂ) :
    (IsNontrivialZero (conj ρ) ↔ IsNontrivialZero ρ) ∧
      (IsNontrivialZero (1 - ρ) ↔ IsNontrivialZero ρ) := by
  have hconj : ∀ s : ℂ, IsNontrivialZero s → IsNontrivialZero (conj s) := by
    intro s h
    obtain ⟨hζ, h0, h1⟩ := h
    have hz : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, hζ, map_zero]
    have hre : (conj s).re = s.re := conj_re s
    exact ⟨hz, by rw [hre]; exact h0, by rw [hre]; exact h1⟩
  have hsub : ∀ s : ℂ, IsNontrivialZero s → IsNontrivialZero (1 - s) := by
    intro s h
    obtain ⟨hζ, hnt⟩ := (isNontrivialZero_iff_not_trivial s).mp h
    have h0 : 0 < s.re := by
      by_contra hc
      exact hnt (trivial_of_zero_of_re_nonpos hζ (not_lt.mp hc))
    have h1 : s.re < 1 := by
      by_contra hc
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hc) hζ
    have hsn : ∀ n : ℕ, s ≠ -n := by
      intro n hs
      have h' := congrArg Complex.re hs
      rw [neg_re, natCast_re] at h'
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hfe := riemannZeta_one_sub hsn (ne_one_of_zero hζ)
    rw [hζ, mul_zero] at hfe
    have hre : (1 - s).re = 1 - s.re := by rw [sub_re, one_re]
    have h0' : 0 < (1 - s).re := by rw [hre]; linarith
    have h1' : (1 - s).re < 1 := by rw [hre]; linarith
    exact ⟨hfe, by linarith, by linarith⟩
  refine ⟨⟨fun h => ?_, hconj ρ⟩, ⟨fun h => ?_, hsub ρ⟩⟩
  · simpa using hconj _ h
  · simpa using hsub _ h

/-- Mathlib's formal statement of the Riemann hypothesis says that every
upstream nontrivial zero has real part `1/2`, the condition `N0star` counts. -/
theorem riemannHypothesis_iff_on_line :
    RiemannHypothesis ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re = 1 / 2 := by
  constructor
  · intro h ρ hρ
    obtain ⟨hζ, hnt⟩ := (isNontrivialZero_iff_not_trivial ρ).mp hρ
    exact h ρ hζ hnt (ne_one_of_zero hζ)
  · intro h s hζ hnt _
    exact h s ((isNontrivialZero_iff_not_trivial s).mpr ⟨hζ, hnt⟩)

/-! ## Multiplicity -/

/-- `ζ` vanishes identically near no point, so `analyticOrderAt` is never `⊤`
and `toNat` loses nothing. -/
theorem analyticOrderAt_zeta_ne_top (s : ℂ) : analyticOrderAt riemannZeta s ≠ ⊤ := by
  by_cases hs : s = 1
  · subst hs
    intro h
    obtain ⟨z, hz0, hz1⟩ :=
      ((analyticOrderAt_eq_top.mp h).and riemannZeta_eventually_ne_zero_nhds_one).exists
    exact hz1 hz0
  · have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
      have h0 : analyticOrderAt riemannZeta 2 = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (riemannZeta_ne_zero_of_one_le_re (by simp)))
      rw [h0]
      exact ENat.zero_ne_top
    exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) hs h2

/-- The multiplicity is at least one exactly at the zeros of `ζ`, and zero at
every other point (including the pole). This is the remark in upstream's
docstring of `zeroMult`. -/
theorem one_le_zeroMult_iff (s : ℂ) : 1 ≤ zeroMult s ↔ riemannZeta s = 0 := by
  have key : zeroMult s = 0 ↔ riemannZeta s ≠ 0 := by
    unfold zeroMult
    rw [ENat.toNat_eq_zero]
    constructor
    · rintro (h | h)
      · rcases analyticOrderAt_eq_zero.mp h with hna | hne
        · have hs : s = 1 := by
            by_contra hs
            exact hna (analyticOn_riemannZeta s hs)
          rw [hs]
          exact riemannZeta_one_ne_zero
        · exact hne
      · exact absurd h (analyticOrderAt_zeta_ne_top s)
    · intro h
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr h))
  rw [Nat.one_le_iff_ne_zero, Ne, key, not_not]

/-- A zero is simple in upstream's sense (`zeroMult = 1`) exactly when it is a
zero at which `ζ'` does not vanish. -/
theorem zeroMult_eq_one_iff {s : ℂ} (hs : s ≠ 1) :
    zeroMult s = 1 ↔ riemannZeta s = 0 ∧ deriv riemannZeta s ≠ 0 := by
  have hA : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs
  constructor
  · intro h
    have hζ : riemannZeta s = 0 := (one_le_zeroMult_iff s).mp h.ge
    refine ⟨hζ, fun hd => ?_⟩
    have hord : analyticOrderAt riemannZeta s = 1 := by
      have hc := ENat.natCast_toNat (analyticOrderAt_zeta_ne_top s)
      unfold zeroMult at h
      rw [h] at hc
      exact hc.symm
    have h2 := hA.analyticOrderAt_deriv_add_one
    have hfun : (fun x => riemannZeta x - riemannZeta s) = riemannZeta := by
      funext x
      rw [hζ, sub_zero]
    rw [hfun, hord] at h2
    have h3 : analyticOrderAt (deriv riemannZeta) s = 0 := by
      generalize analyticOrderAt (deriv riemannZeta) s = a at h2
      cases a with
      | top => simp at h2
      | coe a =>
        have h4 : a + 1 = 1 := by exact_mod_cast h2
        have h5 : a = 0 := by omega
        simp [h5]
    exact (hA.deriv.analyticOrderAt_eq_zero.mp h3) hd
  · rintro ⟨hζ, hd⟩
    unfold zeroMult
    rw [hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ hd]
    rfl

/-- `ζ` vanishes to order one at every trivial zero `−2(n+1)`. Near
`u₀ = 2n + 3` the functional equation writes `ζ(1 − u)` as a nonvanishing
analytic factor times `cos(πu/2)`, which has a simple zero at `u₀`. -/
theorem analyticOrderAt_zeta_trivial_zero (n : ℕ) :
    analyticOrderAt riemannZeta (-2 * (n + 1)) = 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set u₀ : ℂ := 2 * n + 3 with hu₀
  have hre : u₀.re = 2 * n + 3 := by simp [hu₀]
  have hu₀1 : u₀ ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hre, one_re] at h'
    linarith
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hev : (riemannZeta ∘ fun u : ℂ => 1 - u) =ᶠ[𝓝 u₀]
      ((fun u : ℂ => 2 * (2 * (π : ℂ)) ^ (-u) * Gamma u * riemannZeta u) *
        fun u : ℂ => Complex.cos (π * u / 2)) := by
    have hopen : IsOpen {u : ℂ | 1 < u.re} := isOpen_lt continuous_const continuous_re
    have hmem : u₀ ∈ {u : ℂ | 1 < u.re} := by
      change 1 < u₀.re
      rw [hre]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change 1 < u.re at hu
    have h1 : ∀ m : ℕ, u ≠ -m := by
      intro m h
      have h' := congrArg Complex.re h
      rw [neg_re, natCast_re] at h'
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h2 : u ≠ 1 := by
      rintro rfl
      simp at hu
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [riemannZeta_one_sub h1 h2]
    ring
  have hΓ : AnalyticAt ℂ Gamma u₀ := by
    have hd : DifferentiableOn ℂ Gamma {u : ℂ | 0 < u.re} := by
      intro u hu
      change 0 < u.re at hu
      refine (differentiableAt_Gamma u fun m h => ?_).differentiableWithinAt
      have h' := congrArg Complex.re h
      rw [neg_re, natCast_re] at h'
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    refine hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) u₀ ?_
    change 0 < u₀.re
    rw [hre]
    linarith
  have hζ : AnalyticAt ℂ riemannZeta u₀ := analyticOn_riemannZeta u₀ hu₀1
  have hp : AnalyticAt ℂ (fun u : ℂ => (2 * (π : ℂ)) ^ (-u)) u₀ := by
    refine AnalyticAt.cpow analyticAt_const analyticAt_id.neg ?_
    rw [mem_slitPlane_iff]
    left
    simp [Real.pi_pos]
  have hA : AnalyticAt ℂ (fun u : ℂ => 2 * (2 * (π : ℂ)) ^ (-u) * Gamma u * riemannZeta u) u₀ :=
    ((analyticAt_const.mul hp).mul hΓ).mul hζ
  have hA0 : (2 * (2 * (π : ℂ)) ^ (-u₀) * Gamma u₀ * riemannZeta u₀) ≠ 0 := by
    have hpow : (2 * (π : ℂ)) ^ (-u₀) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => mul_ne_zero two_ne_zero hπ h.1
    have hΓ0 : Gamma u₀ ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hre]; linarith)
    have hζ0 : riemannZeta u₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hre]; linarith)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ0) hζ0
  have hcosA : AnalyticAt ℂ (fun u : ℂ => Complex.cos (π * u / 2)) u₀ := by fun_prop
  have hcos0 : Complex.cos (π * u₀ / 2) = 0 :=
    Complex.cos_eq_zero_iff.mpr ⟨n + 1, by rw [hu₀]; push_cast; ring⟩
  have hsin : Complex.sin (π * u₀ / 2) ≠ 0 := by
    intro h
    have h' := Complex.sin_sq_add_cos_sq (π * u₀ / 2)
    rw [h, hcos0] at h'
    norm_num at h'
  have hderiv : deriv (fun u : ℂ => Complex.cos (π * u / 2)) u₀ ≠ 0 := by
    have hd : HasDerivAt (fun u : ℂ => Complex.cos (π * u / 2))
        (-Complex.sin (π * u₀ / 2) * (π / 2)) u₀ := by
      have hin : HasDerivAt (fun u : ℂ => (π : ℂ) * u / 2) (π / 2) u₀ := by
        simpa using ((hasDerivAt_id u₀).const_mul (π : ℂ)).div_const 2
      exact (Complex.hasDerivAt_cos (π * u₀ / 2)).comp u₀ hin
    rw [hd.deriv]
    exact mul_ne_zero (neg_ne_zero.mpr hsin) (div_ne_zero hπ two_ne_zero)
  have hordcos : analyticOrderAt (fun u : ℂ => Complex.cos (π * u / 2)) u₀ = 1 :=
    hcosA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hcos0 hderiv
  have hordA : analyticOrderAt
      (fun u : ℂ => 2 * (2 * (π : ℂ)) ^ (-u) * Gamma u * riemannZeta u) u₀ = 0 :=
    hA.analyticOrderAt_eq_zero.mpr hA0
  have hcomp : analyticOrderAt (riemannZeta ∘ fun u : ℂ => 1 - u) u₀ =
      analyticOrderAt riemannZeta (1 - u₀) :=
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)
  have h1u : (-2 : ℂ) * (n + 1) = 1 - u₀ := by
    rw [hu₀]
    ring
  rw [h1u, ← hcomp, analyticOrderAt_congr hev, analyticOrderAt_mul hA hcosA, hordA, hordcos,
    zero_add]

/-- Every trivial zero is a simple zero in upstream's sense. This is the one
place where `zeroMult` can be evaluated at an actual zero of `ζ`. -/
theorem zeroMult_trivial_zero (n : ℕ) : zeroMult (-2 * (n + 1)) = 1 := by
  unfold zeroMult
  rw [analyticOrderAt_zeta_trivial_zero]
  rfl

/-! ## Windows -/

/-- The window `(T₁, T₂]` in the paper's words: the zeros of `ζ` that are not
trivial zeros and whose ordinate `γ` satisfies `T₁ < γ ≤ T₂`. -/
theorem mem_zerosIn_iff (T₁ T₂ : ℝ) (ρ : ℂ) :
    ρ ∈ zerosIn T₁ T₂ ↔
      (riemannZeta ρ = 0 ∧ ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ.im ∈ Set.Ioc T₁ T₂ := by
  change IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂ ↔ _
  rw [isNontrivialZero_iff_not_trivial, mem_Ioc]

/-- A window `(T₁, T₂]` with `T₂ ≤ T₁` is empty. In particular the dyadic
window `(T, 2T]` is empty for `T ≤ 0`, and holds positive ordinates only. -/
theorem zerosIn_eq_empty_of_le {T₁ T₂ : ℝ} (h : T₂ ≤ T₁) : zerosIn T₁ T₂ = ∅ := by
  ext ρ
  simp only [mem_zerosIn_iff, mem_Ioc, mem_empty_iff_false, iff_false]
  rintro ⟨-, h1, h2⟩
  linarith

/-- Adjacent half-open windows partition: `(a, b]` and `(b, c]` are disjoint
and their union is `(a, c]`. -/
theorem zerosIn_adjacent {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    zerosIn a b ∪ zerosIn b c = zerosIn a c ∧ Disjoint (zerosIn a b) (zerosIn b c) := by
  constructor
  · ext ρ
    simp only [mem_union, mem_zerosIn_iff, mem_Ioc]
    constructor
    · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
      · exact ⟨hz, h1, by linarith⟩
      · exact ⟨hz, by linarith, h2⟩
    · rintro ⟨hz, h1, h2⟩
      rcases le_or_gt ρ.im b with h | h
      · exact Or.inl ⟨hz, h1, h⟩
      · exact Or.inr ⟨hz, h, h2⟩
  · rw [Set.disjoint_left]
    intro ρ h1 h2
    rw [mem_zerosIn_iff, mem_Ioc] at h1 h2
    linarith [h1.2.2, h2.2.1]

/-- The zeros in a window are symmetric about the critical line: `ρ` and
`1 − conj ρ` have the same ordinate, so zeros off the line come in pairs
inside one window. -/
theorem zerosIn_reflect (T₁ T₂ : ℝ) (ρ : ℂ) :
    1 - conj ρ ∈ zerosIn T₁ T₂ ↔ ρ ∈ zerosIn T₁ T₂ := by
  have him : (1 - conj ρ).im = ρ.im := by simp
  have hz : IsNontrivialZero (1 - conj ρ) ↔ IsNontrivialZero ρ :=
    ((isNontrivialZero_symmetries (conj ρ)).2).trans (isNontrivialZero_symmetries ρ).1
  change IsNontrivialZero (1 - conj ρ) ∧ T₁ < (1 - conj ρ).im ∧ (1 - conj ρ).im ≤ T₂ ↔
    IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂
  rw [him, hz]

/-- A window holds finitely many zeros, for all real `T₁` and `T₂`. The
definitions do not assume this, and `Set.ncard` and `finsum` return `0` on an
infinite set, so this rules out the degenerate reading of all four counts. -/
theorem zerosIn_finite (T₁ T₂ : ℝ) : (zerosIn T₁ T₂).Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc T₁ T₂) := isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset fun ρ hρ => ?_
  obtain ⟨hz, h1, h2⟩ := hρ
  obtain ⟨hζ, h0, h1'⟩ := hz
  exact ⟨mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩, ⟨h1.le, by linarith⟩⟩, hζ⟩

/-! ## The four counts -/

/-- On an empty window (`T₂ ≤ T₁`, for example the dyadic window with
`T ≤ 0`) all four counts are `0`. -/
theorem counts_empty_window {T₁ T₂ : ℝ} (h : T₂ ≤ T₁) :
    Ncount T₁ T₂ = 0 ∧ Ndist T₁ T₂ = 0 ∧ N0star T₁ T₂ = 0 ∧ N0simple T₁ T₂ = 0 := by
  have he := zerosIn_eq_empty_of_le h
  simp [Ncount, Ndist, N0star, N0simple, he]

/-- Every zero of the window contributes at least one to `Ncount`. -/
theorem one_le_zeroMult_of_mem {T₁ T₂ : ℝ} {ρ : ℂ} (h : ρ ∈ zerosIn T₁ T₂) : 1 ≤ zeroMult ρ :=
  (one_le_zeroMult_iff ρ).mpr ((mem_zerosIn_iff T₁ T₂ ρ).mp h).1.1

/-- The paper's chain `N₀ˢ ≤ N₀* ≤ N_d ≤ N`. The first two steps use that the
larger set is finite (`Set.ncard` of an infinite set is `0`); the last uses
that every zero has multiplicity at least one, and needs finiteness only to
turn `finsum` into a sum. -/
theorem count_chain (T₁ T₂ : ℝ) :
    N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧ N0star T₁ T₂ ≤ Ndist T₁ T₂ ∧
      Ndist T₁ T₂ ≤ Ncount T₁ T₂ := by
  have hfin := zerosIn_finite T₁ T₂
  refine ⟨?_, ?_, ?_⟩
  · exact Set.ncard_le_ncard Set.inter_subset_left (hfin.subset Set.inter_subset_left)
  · exact Set.ncard_le_ncard Set.inter_subset_left hfin
  · unfold Ndist Ncount
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin,
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => one_le_zeroMult_of_mem (hfin.mem_toFinset.mp hρ)

/-- `Ncount` is `0` only when the window holds no zero at all: the left side
of the main inequality cannot vanish by degeneration. -/
theorem Ncount_eq_zero_iff (T₁ T₂ : ℝ) : Ncount T₁ T₂ = 0 ↔ zerosIn T₁ T₂ = ∅ := by
  constructor
  · intro h
    have h1 := (count_chain T₁ T₂).2.2
    have h2 : (zerosIn T₁ T₂).ncard = 0 := by
      have h3 : Ndist T₁ T₂ = (zerosIn T₁ T₂).ncard := rfl
      omega
    exact (Set.ncard_eq_zero (zerosIn_finite T₁ T₂)).mp h2
  · intro h
    simp [Ncount, h]

/-- `N = N_d` on a window exactly when every zero in it is simple: `Ncount`
counts with multiplicity and `Ndist` does not. -/
theorem Ncount_eq_Ndist_iff_all_simple (T₁ T₂ : ℝ) :
    Ncount T₁ T₂ = Ndist T₁ T₂ ↔ ∀ ρ ∈ zerosIn T₁ T₂, zeroMult ρ = 1 := by
  have hfin := zerosIn_finite T₁ T₂
  have hle : ∀ ρ ∈ hfin.toFinset, (fun _ : ℂ => 1) ρ ≤ zeroMult ρ := fun ρ hρ =>
    one_le_zeroMult_of_mem (hfin.mem_toFinset.mp hρ)
  have hiff := Finset.sum_eq_sum_iff_of_le hle
  have hN : Ncount T₁ T₂ = ∑ ρ ∈ hfin.toFinset, zeroMult ρ :=
    finsum_mem_eq_finite_toFinset_sum _ hfin
  have hD : Ndist T₁ T₂ = ∑ _ρ ∈ hfin.toFinset, 1 := by
    unfold Ndist
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
  rw [hN, hD, eq_comm, hiff]
  constructor
  · intro h ρ hρ
    exact (h ρ (hfin.mem_toFinset.mpr hρ)).symm
  · intro h ρ hρ
    exact (h ρ (hfin.mem_toFinset.mp hρ)).symm

/-- The right-hand side of the main inequality in the paper's words: the
number of `ρ` with `ζ(ρ) = 0`, `ζ'(ρ) ≠ 0`, `Re ρ = 1/2` and
`T₁ < Im ρ ≤ T₂`. -/
theorem N0simple_eq_simple_on_line (T₁ T₂ : ℝ) :
    N0simple T₁ T₂ = {ρ : ℂ | riemannZeta ρ = 0 ∧ deriv riemannZeta ρ ≠ 0 ∧ ρ.re = 1 / 2 ∧
      T₁ < ρ.im ∧ ρ.im ≤ T₂}.ncard := by
  unfold N0simple
  congr 1
  ext ρ
  constructor
  · rintro ⟨⟨hmem, hre⟩, hm⟩
    change ρ.re = 1 / 2 at hre
    change zeroMult ρ = 1 at hm
    obtain ⟨⟨hζ, -⟩, him⟩ := (mem_zerosIn_iff T₁ T₂ ρ).mp hmem
    exact ⟨hζ, ((zeroMult_eq_one_iff (ne_one_of_zero hζ)).mp hm).2, hre, him.1, him.2⟩
  · rintro ⟨hζ, hd, hre, h1, h2⟩
    have hnt : IsNontrivialZero ρ := ⟨hζ, by rw [hre]; norm_num, by rw [hre]; norm_num⟩
    exact ⟨⟨⟨hnt, h1, h2⟩, hre⟩, (zeroMult_eq_one_iff (ne_one_of_zero hζ)).mpr ⟨hζ, hd⟩⟩

/-- All four counts are additive over adjacent windows, so the cumulative
count `(0, 2T]` is the cumulative count `(0, T]` plus the dyadic count
`(T, 2T]`. -/
theorem counts_additive {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Ncount a c = Ncount a b + Ncount b c ∧ Ndist a c = Ndist a b + Ndist b c ∧
      N0star a c = N0star a b + N0star b c ∧
        N0simple a c = N0simple a b + N0simple b c := by
  obtain ⟨hU, hD⟩ := zerosIn_adjacent hab hbc
  have h1 := zerosIn_finite a b
  have h2 := zerosIn_finite b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Ncount
    rw [← hU, finsum_mem_union hD h1 h2]
  · unfold Ndist
    rw [← hU, Set.ncard_union_eq hD h1 h2]
  · unfold N0star
    rw [← hU, Set.union_inter_distrib_right,
      Set.ncard_union_eq (hD.mono Set.inter_subset_left Set.inter_subset_left)
        (h1.subset Set.inter_subset_left) (h2.subset Set.inter_subset_left)]
  · unfold N0simple
    rw [← hU, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
      Set.ncard_union_eq
        (hD.mono (Set.inter_subset_left.trans Set.inter_subset_left)
          (Set.inter_subset_left.trans Set.inter_subset_left))
        (h1.subset (Set.inter_subset_left.trans Set.inter_subset_left))
        (h2.subset (Set.inter_subset_left.trans Set.inter_subset_left))]

/-- The Riemann hypothesis says exactly that `N0star` and `Ndist` agree on
every window. If either count degenerated this would be a trivial statement. -/
theorem riemannHypothesis_iff_N0star_eq_Ndist :
    RiemannHypothesis ↔ ∀ T₁ T₂ : ℝ, N0star T₁ T₂ = Ndist T₁ T₂ := by
  rw [riemannHypothesis_iff_on_line]
  constructor
  · intro h T₁ T₂
    unfold N0star Ndist
    congr 1
    exact Set.inter_eq_left.mpr fun ρ hρ => h ρ hρ.1
  · intro h ρ hρ
    have hmem : ρ ∈ zerosIn (ρ.im - 1) ρ.im := ⟨hρ, by linarith, le_refl _⟩
    have heq : zerosIn (ρ.im - 1) ρ.im ∩ {ρ | ρ.re = 1 / 2} = zerosIn (ρ.im - 1) ρ.im :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h (ρ.im - 1) ρ.im).ge
        (zerosIn_finite _ _)
    rw [← heq] at hmem
    exact hmem.2

/-! ## The shape of the main statement -/

/-- For nonnegative `N` and `X`, upstream's `ε`-form of a lower bound is the
paper's "`X(T) ≥ (c − o(1)) N(T)` as `T → ∞`". -/
theorem eps_form_iff_little_o (c : ℝ) (N X : ℝ → ℝ) (hN : ∀ T, 0 ≤ N T) (hX : ∀ T, 0 ≤ X T) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (c - ε) * N T ≤ X T) ↔
      ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ T, (c - δ T) * N T ≤ X T := by
  constructor
  · intro h
    refine ⟨fun T => if N T = 0 then 0 else max 0 (c - X T / N T), ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T₀, hT₀⟩ := h (ε / 2) (by positivity)
      refine ⟨T₀, fun T hT => ?_⟩
      rw [Real.dist_eq, sub_zero]
      split_ifs with h0
      · simpa using hε
      · have hpos : 0 < N T := lt_of_le_of_ne (hN T) (Ne.symm h0)
        have h1 := hT₀ T hT
        have h2 : c - ε / 2 ≤ X T / N T := (le_div_iff₀ hpos).mpr h1
        rw [abs_of_nonneg (le_max_left _ _)]
        have h3 : max 0 (c - X T / N T) ≤ ε / 2 := max_le (by positivity) (by linarith)
        linarith
    · intro T
      dsimp only
      split_ifs with h0
      · rw [h0]
        simpa using hX T
      · have hpos : 0 < N T := lt_of_le_of_ne (hN T) (Ne.symm h0)
        have h1 : c - max 0 (c - X T / N T) ≤ X T / N T := by
          have h2 := le_max_right 0 (c - X T / N T)
          linarith
        calc (c - max 0 (c - X T / N T)) * N T ≤ X T / N T * N T :=
              mul_le_mul_of_nonneg_right h1 hpos.le
          _ = X T := div_mul_cancel₀ _ h0
  · rintro ⟨δ, hδ, h⟩ ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds hε))
    refine ⟨T₀, fun T hT => le_trans ?_ (h T)⟩
    have h1 := hT₀ T hT
    exact mul_le_mul_of_nonneg_right (by linarith) (hN T)

/-- The statement of upstream's `two_thirds_simple_on_critical_line`, written
out here because this file does not import it, is the paper's Theorem A(i):
`N₀ˢ(T, 2T) ≥ (2/3 − o(1)) N(T, 2T)` as `T → ∞`. -/
theorem main_statement_iff_little_o :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        (2 / 3 - ε) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T)) ↔
      ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ T : ℝ, (2 / 3 - δ T) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T) :=
  eps_form_iff_little_o (2 / 3) (fun T => (Ncount T (2 * T) : ℝ))
    (fun T => (N0simple T (2 * T) : ℝ)) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)

/-! ## The Montgomery–Taylor constant -/

/-- `θ² = 1/2` for `θ = 1/√2`. -/
theorem theta_mul_self : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `0.7 < θ < 0.8`. -/
theorem theta_bounds : 7 / 10 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 8 / 10 := by
  have h := theta_mul_self
  have hpos : 0 < 1 / Real.sqrt 2 := by positivity
  constructor <;> nlinarith

/-- Taylor's theorem for `exp(iθ)` with ten terms, at `θ = 1/√2`: the partial
sum is `C + S·θ·i` with `C = 163483/215040` and `S = 5334193/5806080`, and the
remainder is at most `θ¹⁰ · 11/(10!·10) = 11/1161216000 < 10⁻⁸`. -/
theorem trig_theta_bounds :
    |Real.cos (1 / Real.sqrt 2) - 163483 / 215040| ≤ 11 / 1161216000 ∧
      |Real.sin (1 / Real.sqrt 2) - 5334193 / 5806080 * (1 / Real.sqrt 2)| ≤
        11 / 1161216000 := by
  set θ : ℝ := 1 / Real.sqrt 2 with hθ
  have hsq : θ * θ = 1 / 2 := theta_mul_self
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by linarith [theta_bounds.2]
  set x : ℂ := (θ : ℂ) * I with hx
  have hx2 : x ^ 2 = -(1 / 2) := by
    have h1 : (θ : ℂ) * (θ : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, hsq]
      norm_num
    rw [hx, mul_pow, I_sq]
    linear_combination -h1
  have hnorm : ‖x‖ = θ := by
    rw [hx, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hθ0]
  have hb := Complex.exp_bound (x := x) (by rw [hnorm]; exact hθ1) (n := 10) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℂ) =
      ((163483 / 215040 : ℝ) : ℂ) + ((5334193 / 5806080 * θ : ℝ) : ℂ) * I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    rw [hx] at hx2 ⊢
    linear_combination (51557 / 107520 + 471887 / 2903040 * ((θ : ℂ) * I)
      + 2203 / 53760 * ((θ : ℂ) * I) ^ 2 + 11953 / 1451520 * ((θ : ℂ) * I) ^ 3
      + 37 / 26880 * ((θ : ℂ) * I) ^ 4 + 143 / 725760 * ((θ : ℂ) * I) ^ 5
      + 1 / 40320 * ((θ : ℂ) * I) ^ 6 + 1 / 362880 * ((θ : ℂ) * I) ^ 7) * hx2
  have he : ‖x‖ ^ 10 * (((10 : ℕ).succ : ℝ) * (((10 : ℕ).factorial : ℝ) * (10 : ℕ))⁻¹) =
      11 / 1161216000 := by
    have h10 : θ ^ 10 = 1 / 32 := by
      rw [show θ ^ 10 = (θ * θ) ^ 5 by ring, hsq]
      norm_num
    rw [hnorm, h10]
    norm_num [Nat.factorial]
  rw [hsum, he] at hb
  constructor
  · have h := (Complex.abs_re_le_norm _).trans hb
    rw [hx] at h
    simpa [Complex.exp_ofReal_mul_I_re] using h
  · have h := (Complex.abs_im_le_norm _).trans hb
    rw [hx] at h
    simpa [Complex.exp_ofReal_mul_I_im] using h

/-- `θ tan θ` for `θ = 1/√2`, enclosed to seven decimals:
`0.60423009 < θ tan θ < 0.60423014`. -/
theorem theta_tan_bounds :
    60423009 / 100000000 < 1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) ∧
      1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) < 60423014 / 100000000 := by
  obtain ⟨hc, hs⟩ := trig_theta_bounds
  obtain ⟨hθl, hθu⟩ := theta_bounds
  have hsq := theta_mul_self
  set θ : ℝ := 1 / Real.sqrt 2 with hθ
  rw [abs_le] at hc hs
  have hcpos : 0 < Real.cos θ := by linarith [hc.1]
  have hθs : θ * Real.sin θ = 5334193 / 5806080 * (θ * θ)
      + θ * (Real.sin θ - 5334193 / 5806080 * θ) := by ring
  have h1 : -(11 / 1161216000 : ℝ) ≤ θ * (Real.sin θ - 5334193 / 5806080 * θ) := by nlinarith [hs.1]
  have h2 : θ * (Real.sin θ - 5334193 / 5806080 * θ) ≤ 11 / 1161216000 := by nlinarith [hs.2]
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, lt_div_iff₀ hcpos, div_lt_iff₀ hcpos, hθs, hsq]
  constructor
  · nlinarith [hc.2]
  · nlinarith [hc.1]

/-- Upstream's closed form is `2p/(1 + p)` with `p = θ tan θ`, because
`√2 = 2θ`. -/
theorem cMT_eq :
    cMT = 2 * (1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2)) /
      (1 + 1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2)) := by
  have hr : Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  unfold cMT
  congr 1
  rw [← mul_assoc, ← hr]

/-- The paper defines the constant by `c_MT⁻¹ := 1/2 + (1/√2) cot(1/√2)`.
Upstream's closed form `√2 tan θ / (1 + θ tan θ)` is the same number. -/
theorem cMT_inv_eq_paper : cMT⁻¹ = 1 / 2 + 1 / Real.sqrt 2 * Real.cot (1 / Real.sqrt 2) := by
  obtain ⟨hc, hs⟩ := trig_theta_bounds
  obtain ⟨hθl, hθu⟩ := theta_bounds
  have hsq := theta_mul_self
  rw [cMT_eq, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  generalize 1 / Real.sqrt 2 = θ at hc hs hθl hθu hsq ⊢
  rw [abs_le] at hc hs
  have hcpos : Real.cos θ ≠ 0 := by
    have : 0 < Real.cos θ := by linarith [hc.1]
    exact this.ne'
  have hspos : Real.sin θ ≠ 0 := by
    have : 0 < Real.sin θ := by nlinarith [hs.1]
    exact this.ne'
  have hθ0 : θ ≠ 0 := by
    have : 0 < θ := by linarith
    exact this.ne'
  have hden : Real.cos θ + θ * Real.sin θ ≠ 0 := by
    have h1 : 0 < Real.cos θ := by linarith [hc.1]
    have h2 : 0 < Real.sin θ := by nlinarith [hs.1]
    have : 0 < Real.cos θ + θ * Real.sin θ := by positivity
    exact this.ne'
  field_simp
  linear_combination (-2 * Real.cos θ) * hsq

/-- `c_MT = 0.753296…`, and the two proportions of the Montgomery–Taylor form
are `2 − 1/c_MT = 0.67250…` and `(3 − 1/c_MT)/2 = 0.83625…`, the decimals
printed in the paper and in upstream's docstrings. -/
theorem cMT_enclosure :
    (753296 / 1000000 < cMT ∧ cMT < 753297 / 1000000) ∧
      (67250 / 100000 < 2 - 1 / cMT ∧ 2 - 1 / cMT < 67251 / 100000) ∧
        (83625 / 100000 < 3 / 2 - cMT⁻¹ / 2 ∧ 3 / 2 - cMT⁻¹ / 2 < 83626 / 100000) := by
  obtain ⟨hpl, hpu⟩ := theta_tan_bounds
  have hlo : 753296 / 1000000 < cMT := by
    rw [cMT_eq, lt_div_iff₀ (by linarith)]
    linarith
  have hhi : cMT < 753297 / 1000000 := by
    rw [cMT_eq, div_lt_iff₀ (by linarith)]
    linarith
  have hpos : 0 < cMT := by linarith
  have h1 : 1 / cMT < 1 / (753296 / 1000000) := one_div_lt_one_div_of_lt (by norm_num) hlo
  have h2 : 1 / (753297 / 1000000) < 1 / cMT := one_div_lt_one_div_of_lt hpos hhi
  have hinv : cMT⁻¹ = 1 / cMT := (one_div cMT).symm
  rw [hinv]
  norm_num at h1 h2
  refine ⟨⟨hlo, hhi⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The Montgomery–Taylor proportions beat the plain ones, which is what the
paper's title "more than two thirds" rests on: `2/3 < 2 − 1/c_MT` and
`5/6 < (3 − 1/c_MT)/2`. Both say `3/4 < c_MT`. -/
theorem montgomery_taylor_beats_two_thirds :
    3 / 4 < cMT ∧ 2 / 3 < 2 - 1 / cMT ∧ 5 / 6 < 3 / 2 - cMT⁻¹ / 2 := by
  obtain ⟨⟨hlo, -⟩, ⟨h1, -⟩, ⟨h2, -⟩⟩ := cMT_enclosure
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Refuto.Stage0.Zeta23

#print axioms Refuto.Stage0.Zeta23.trivial_zero_not_nontrivial
#print axioms Refuto.Stage0.Zeta23.isNontrivialZero_iff_not_trivial
#print axioms Refuto.Stage0.Zeta23.isNontrivialZero_symmetries
#print axioms Refuto.Stage0.Zeta23.riemannHypothesis_iff_on_line
#print axioms Refuto.Stage0.Zeta23.one_le_zeroMult_iff
#print axioms Refuto.Stage0.Zeta23.zeroMult_eq_one_iff
#print axioms Refuto.Stage0.Zeta23.zeroMult_trivial_zero
#print axioms Refuto.Stage0.Zeta23.mem_zerosIn_iff
#print axioms Refuto.Stage0.Zeta23.zerosIn_eq_empty_of_le
#print axioms Refuto.Stage0.Zeta23.zerosIn_adjacent
#print axioms Refuto.Stage0.Zeta23.zerosIn_reflect
#print axioms Refuto.Stage0.Zeta23.zerosIn_finite
#print axioms Refuto.Stage0.Zeta23.counts_empty_window
#print axioms Refuto.Stage0.Zeta23.count_chain
#print axioms Refuto.Stage0.Zeta23.Ncount_eq_zero_iff
#print axioms Refuto.Stage0.Zeta23.Ncount_eq_Ndist_iff_all_simple
#print axioms Refuto.Stage0.Zeta23.N0simple_eq_simple_on_line
#print axioms Refuto.Stage0.Zeta23.counts_additive
#print axioms Refuto.Stage0.Zeta23.riemannHypothesis_iff_N0star_eq_Ndist
#print axioms Refuto.Stage0.Zeta23.main_statement_iff_little_o
#print axioms Refuto.Stage0.Zeta23.cMT_inv_eq_paper
#print axioms Refuto.Stage0.Zeta23.cMT_enclosure
#print axioms Refuto.Stage0.Zeta23.montgomery_taylor_beats_two_thirds
