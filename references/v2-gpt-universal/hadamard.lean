-- fuzz-upstream: openai-math
-- fuzz-open: OAI.CirculantHadamard Refuto.Fuzz.Oracle.CirculantHadamard
import OAI.LinearAlgebra.CirculantHadamard.Model

namespace Refuto.Fuzz.Oracle.CirculantHadamard
open OAI.CirculantHadamard

def reference_circulant_matrix {n : ℕ} (h : Fin n → ℝ) : RealMatrix n :=
  fun i j => h (j - i)

-- A real number is a sign exactly when its square is one.
theorem real_sign_iff_square_eq_one :
    ∀ x : ℝ, IsSign x ↔ x ^ 2 = (1 : ℝ) := sorry

-- Each entry of a circulant matrix is determined by the cyclic offset in its first row.
theorem circulant_iff_first_row_offsets :
    ∀ (n : ℕ) [NeZero n] (H : RealMatrix n),
      IsCirculant H ↔ ∀ i j : Fin n, H i j = H 0 (j - i) := sorry

-- Circulancy is equivalent to invariance under simultaneous cyclic shifts of both indices.
theorem circulant_iff_simultaneous_shift_invariance :
    ∀ (n : ℕ) [NeZero n] (H : RealMatrix n),
      IsCirculant H ↔
        ∀ i j t : Fin n, H (i + t) (j + t) = H i j := sorry

-- Sign entries give each row squared length n, so the remaining Hadamard condition is pairwise row orthogonality.
theorem sign_hadamard_iff_orthogonal_sign_rows :
    ∀ (n : ℕ) [NeZero n] (H : RealMatrix n),
      IsSignHadamard H ↔
        (∀ i j : Fin n, IsSign (H i j)) ∧
          (∀ i j : Fin n, i ≠ j →
            Finset.univ.sum (fun k : Fin n => H i k * H j k) = (0 : ℝ)) := sorry

-- A cyclic generator gives a Hadamard matrix exactly when it consists of signs and every nonzero shift has zero autocorrelation.
theorem generated_circulant_hadamard_iff_zero_autocorrelation :
    ∀ (n : ℕ) [NeZero n] (h : Fin n → ℝ),
      IsSignHadamard (reference_circulant_matrix h) ↔
        (∀ k : Fin n, IsSign (h k)) ∧
          (∀ t : Fin n, t ≠ 0 →
            Finset.univ.sum (fun k : Fin n => h k * h (k + t)) = (0 : ℝ)) := sorry

-- Multiplying individual rows and columns by signs preserves the Hadamard property.
theorem sign_hadamard_closed_under_row_and_column_signs :
    ∀ (n : ℕ) [NeZero n] (H : RealMatrix n) (r c : Fin n → ℝ),
      IsSignHadamard H →
      (∀ i : Fin n, IsSign (r i)) →
      (∀ j : Fin n, IsSign (c j)) →
      IsSignHadamard (fun i j : Fin n => r i * H i j * c j) := sorry

-- The common row sum of a circulant Hadamard matrix has square equal to its order.
theorem circulant_hadamard_row_sum_squared :
    ∀ (n : ℕ) [NeZero n] (H : RealMatrix n),
      IsCirculant H → IsSignHadamard H →
        ∀ i : Fin n, (Finset.univ.sum (fun j : Fin n => H i j)) ^ 2 = (n : ℝ) := sorry

-- Existence is equivalent to the existence of a sign sequence with vanishing autocorrelation at every nonzero cyclic shift.
theorem exists_circulant_hadamard_iff_sign_sequence :
    ∀ (n : ℕ) [NeZero n],
      ExistsRealCirculantHadamard n ↔
        ∃ h : Fin n → ℝ,
          (∀ k : Fin n, IsSign (h k)) ∧
            (∀ t : Fin n, t ≠ 0 →
              Finset.univ.sum (fun k : Fin n => h k * h (k + t)) = (0 : ℝ)) := sorry

-- A constant matrix is Hadamard exactly when it has order one and its entry is a sign.
theorem constant_matrix_hadamard_iff :
    ∀ (n : ℕ) [NeZero n] (a : ℝ),
      IsSignHadamard (fun _ _ : Fin n => a) ↔ n = 1 ∧ IsSign a := sorry

end Refuto.Fuzz.Oracle.CirculantHadamard
