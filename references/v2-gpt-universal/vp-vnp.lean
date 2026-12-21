-- fuzz-upstream: formal-math-vp-vnp
import Statement

namespace Refuto.Fuzz.Oracle.VpVnp
open MvPolynomial Statement

noncomputable def permutation_exponents {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Fin m × Fin m) →₀ ℕ :=
  ∑ i : Fin m, Finsupp.single (i, σ i) 1

noncomputable def squaring_family (F : Type*) [CommSemiring F] : Family F where
  vars := fun _ => Fin 1
  poly := fun n => (X (0 : Fin 1) : MvPolynomial (Fin 1) F) ^ (2 ^ n : ℕ)

-- A circuit with at most one gate computes a variable or a constant, and either requires a gate.
theorem computes_at_most_one_gate {R : Type*} {V : Type} [CommSemiring R]
    (f : MvPolynomial V R) (s : ℕ) (hs : s ≤ 1) :
    Computes f s ↔
      0 < s ∧ ((∃ v : V, f = X v) ∨ (∃ a : R, f = C a)) := sorry

-- One additional gate can add or multiply an earlier gate by itself.
theorem computes_repeated_inputs {R : Type*} {V : Type} [CommSemiring R]
    (f : MvPolynomial V R) (s : ℕ) (hf : Computes f s) :
    Computes (f + f) (s + 1) ∧ Computes (f * f) (s + 1) := sorry

-- Each permutation monomial has coefficient one in the permanent, and all other coefficients vanish.
theorem permanent_coefficients {F : Type*} [CommSemiring F]
    (m : ℕ) (d : (Fin m × Fin m) →₀ ℕ) :
    coeff d (perm F m) = (by
      classical
      exact if (∃ σ : Equiv.Perm (Fin m), d = permutation_exponents σ) then 1 else 0) := sorry

-- Each permutation consisting of one cycle contributes its monomial with coefficient one.
theorem hamiltonian_cycle_coefficients {F : Type*} [CommSemiring F]
    (m : ℕ) (hm : 0 < m) (d : (Fin m × Fin m) →₀ ℕ) :
    coeff d (hc F m) = (by
      classical
      exact if (∃ σ : Equiv.Perm (Fin m),
        σ.IsCycleOn Set.univ ∧ d = permutation_exponents σ) then 1 else 0) := sorry

-- When the matrix size is two to the power k cubed, the cube root of its base-two logarithm is k.
theorem beyond_on_powers_of_two (k a s : ℕ) (hk : 0 < k) :
    Beyond (a : ℝ) (2 ^ (k ^ 3)) s ↔ (2 ^ (k ^ 3) : ℕ) ^ (a * k) < s := sorry

-- Lifting an exact circuit to constant Laurent series gives an approximation with the same gate bound.
theorem approximates_of_computes {F : Type*} {V : Type} [Field F]
    (f : MvPolynomial V F) (s : ℕ) (hf : Computes f s) :
    Approximates f s := sorry

-- For a constant family, VP membership depends exactly on the size of the ambient variable sets.
theorem constant_family_vp_iff {F : Type*} [CommSemiring F]
    (f : Family F) (hf : ∀ n : ℕ, ∃ a : F, f.poly n = C a) :
    f ∈ VP F ↔ ∃ a : ℕ, ∀ n : ℕ, Fintype.card (f.vars n) ≤ n ^ a + a := sorry

-- Every VP family has a VNP witness with zero Boolean variables.
theorem vp_subset_vnp {F : Type*} [CommSemiring F] :
    VP F ⊆ VNP F := sorry

-- Boolean summation preserves the witness's polynomial bounds on total degree and ambient variable count.
theorem vnp_variable_and_degree_bounds {F : Type*} [CommSemiring F]
    (f : Family F) (hf : f ∈ VNP F) :
    ∃ a : ℕ, ∀ n : ℕ,
      Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a := sorry

-- Iterated squaring uses one gate per squaring, and its exponential total degree excludes it from VPBar.
theorem squaring_family_circuit_size_and_nonmembership {F : Type*} [Field F] :
    (∀ n : ℕ, Computes ((squaring_family F).poly n) (n + 1)) ∧
      squaring_family F ∉ VPBar F := sorry

end Refuto.Fuzz.Oracle.VpVnp
