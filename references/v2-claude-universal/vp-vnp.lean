-- fuzz-upstream: formal-math-vp-vnp
import Statement

namespace Refuto.Fuzz.Oracle.VpVnp
open MvPolynomial Statement

-- Auxiliary families: the zero polynomial on `n` variables, the zero polynomial on `2 ^ n` variables,
-- and the single-variable power `x ^ (2 ^ n)`.
noncomputable def zeroFamily (F : Type) [Field F] : Family F :=
  { vars := fun n => Fin n, poly := fun _ => 0 }

noncomputable def wideFamily (F : Type) [Field F] : Family F :=
  { vars := fun n => Fin (2 ^ n), poly := fun _ => 0 }

noncomputable def powFamily (F : Type) [Field F] : Family F :=
  { vars := fun _ => Fin 1, poly := fun n => (X (0 : Fin 1) : MvPolynomial (Fin 1) F) ^ (2 ^ n) }

-- Circuit size is an upper bound: a circuit with at most `s` gates also counts as one with at most `t ≥ s` gates.
theorem computes_mono :
    ∀ {R : Type} [CommSemiring R] {V : Type} (f : MvPolynomial V R) (s t : ℕ),
      Computes f s → s ≤ t → Computes f t := sorry

-- Every circuit has at least one gate (the polynomial computed is an entry of the list).
theorem not_computes_zero_gates :
    ∀ {R : Type} [CommSemiring R] {V : Type} (f : MvPolynomial V R), ¬ Computes f 0 := sorry

-- A product gate may use the same earlier entry twice, so repeated squaring gives x^(2^n) with n + 1 gates.
theorem computes_X_pow_two_pow :
    ∀ {R : Type} [CommSemiring R] {V : Type} (v : V) (n : ℕ),
      Computes ((X v : MvPolynomial V R) ^ (2 ^ n)) (n + 1) := sorry

-- Sum gates: concatenating two circuits and adding one gate computes the sum.
theorem computes_add :
    ∀ {R : Type} [CommSemiring R] {V : Type} (f g : MvPolynomial V R) (s t : ℕ),
      Computes f s → Computes g t → Computes (f + g) (s + t + 1) := sorry

-- PERM_m is a sum of products of m variables, so its total degree is at most m.
theorem perm_totalDegree_le :
    ∀ (F : Type) [Field F] (m : ℕ), (perm F m).totalDegree ≤ m := sorry

-- HC_m is a sum of products of m variables, so its total degree is at most m.
theorem hc_totalDegree_le :
    ∀ (F : Type) [Field F] (m : ℕ), (hc F m).totalDegree ≤ m := sorry

-- The zero family on polynomially many variables is in VP (one constant gate, degree 0).
theorem zeroFamily_mem_VP : ∀ (F : Type) [Field F], zeroFamily F ∈ VP F := sorry

-- The number of variables counts the whole variable set, even unused variables: 2^n variables is not in VP.
theorem wideFamily_not_mem_VP : ∀ (F : Type) [Field F], wideFamily F ∉ VP F := sorry

-- VP needs polynomially bounded degree: x^(2^n) has small circuits but exponential degree, so it is not in VP.
theorem powFamily_not_mem_VP : ∀ (F : Type) [Field F], powFamily F ∉ VP F := sorry

-- VP ⊆ VNP, taking r(n) = 0 and g_n the renamed f_n (proof of Corollary L.3).
theorem VP_subset_VNP : ∀ (F : Type) [Field F], VP F ⊆ VNP F := sorry

end Refuto.Fuzz.Oracle.VpVnp
