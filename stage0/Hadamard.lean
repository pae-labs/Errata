import OAI.LinearAlgebra.CirculantHadamard.Model

/-!
# Stage 0 evidence: circulant Hadamard matrices

Small instances checked against the upstream definitions `IsCirculant`,
`IsSignHadamard` and `ExistsRealCirculantHadamard`. This file imports the
upstream definitions only; it does not import upstream lemmas or the module
that proves the classification theorem, so nothing here is derived from them.

The preprint's introduction defines a real Hadamard matrix of order `n` as a
matrix with entries in `{-1, 1}` and `H Hᵀ = n I`, and calls it circulant if
`H i j = h ((j - i) mod n)` for some signs `h`, so that every row is a cyclic
shift of the first. The expected values below were worked out by hand from
that reading before being stated against the upstream definitions.

The order-four witness is the preprint's own example, so it is a weak test.
The order-two non-existence is independent of the preprint's proof.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.Hadamard

open OAI.CirculantHadamard

/-- First row of the order-four witness. Its cyclic autocorrelation is
`[4, 0, 0, 0]`. -/
def row4 : Fin 4 → ℝ := ![1, 1, 1, -1]

/-- The matrix whose row `i` is `h` shifted `i` places to the right, written
out here from the preprint's reading. -/
def rowCirculant {n : ℕ} (h : Fin n → ℝ) : RealMatrix n := fun i j => h (j - i)

@[simp] theorem rowCirculant_apply {n : ℕ} (h : Fin n → ℝ) (i j : Fin n) :
    rowCirculant h i j = h (j - i) := rfl

/-- The order-four witness. -/
def H4 : RealMatrix 4 := rowCirculant row4

/-- The witness written out entry by entry: each row is the previous one
shifted right. -/
theorem H4_eq_literal :
    H4 = !![1, 1, 1, -1; -1, 1, 1, 1; 1, -1, 1, 1; 1, 1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem H4_isCirculant : IsCirculant H4 :=
  ⟨row4, fun _ _ => rfl⟩

/-- The Gram matrix of the order-four witness is `4 • I`. -/
theorem H4_gram : H4 * H4.transpose = (4 : ℝ) • (1 : RealMatrix 4) := by
  rw [H4_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem H4_isSignHadamard : IsSignHadamard H4 := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [H4_eq_literal]
    fin_cases i <;> fin_cases j <;> simp [IsSign]
  · rw [H4_gram]
    norm_num

/-- A satisfying instance of the existence predicate at order four. -/
theorem exists_order_four : ExistsRealCirculantHadamard 4 :=
  ⟨H4, H4_isCirculant, H4_isSignHadamard⟩

/-- In an order-two circulant matrix with first row `[a, b]`, the inner
product of the two rows is `2ab`. -/
theorem order_two_offdiag_gram (h : Fin 2 → ℝ) :
    (rowCirculant h * (rowCirculant h).transpose) 0 1 = 2 * (h 0 * h 1) := by
  have hneg : (-1 : Fin 2) = 1 := by decide
  simp [Matrix.mul_apply, Fin.sum_univ_two, hneg]
  ring

/-- No order-two instance: the off-diagonal Gram entry is `2ab = ±2`, not `0`.
Proved from the definitions, without the classification theorem. -/
theorem not_exists_order_two : ¬ ExistsRealCirculantHadamard 2 := by
  rintro ⟨H, ⟨h, hH⟩, hsign, hgram⟩
  have hrow : H = rowCirculant h := by
    ext i j
    exact hH i j
  subst hrow
  have h01 := congrFun (congrFun hgram 0) 1
  rw [order_two_offdiag_gram] at h01
  have ha : IsSign (h 0) := by simpa using hsign 0 0
  have hb : IsSign (h 1) := by simpa using hsign 0 1
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rw [ha, hb] at h01 <;> simp at h01

end Refuto.Stage0.Hadamard

#print axioms Refuto.Stage0.Hadamard.H4_eq_literal
#print axioms Refuto.Stage0.Hadamard.H4_isCirculant
#print axioms Refuto.Stage0.Hadamard.H4_gram
#print axioms Refuto.Stage0.Hadamard.H4_isSignHadamard
#print axioms Refuto.Stage0.Hadamard.exists_order_four
#print axioms Refuto.Stage0.Hadamard.order_two_offdiag_gram
#print axioms Refuto.Stage0.Hadamard.not_exists_order_two
