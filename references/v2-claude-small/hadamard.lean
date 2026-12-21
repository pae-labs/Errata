-- fuzz-upstream: openai-math
-- fuzz-open: OAI.CirculantHadamard Refuto.Fuzz.Oracle.CirculantHadamard
import OAI.LinearAlgebra.CirculantHadamard.Model

namespace Refuto.Fuzz.Oracle.CirculantHadamard
open OAI.CirculantHadamard

-- Explicit circulant matrix of order 4 with first row (1, 1, 1, -1).
def h4 : RealMatrix 4 := Matrix.of fun i j => if j - i = (3 : Fin 4) then (-1 : ℝ) else 1

-- Sylvester's Hadamard matrix of order 2.
def sylv2 : RealMatrix 2 := !![(1 : ℝ), 1; 1, -1]

-- The all-ones matrix of order 4.
def ones4 : RealMatrix 4 := Matrix.of fun _ _ => (1 : ℝ)

-- Signs are exactly 1 and -1: both 1 and -1 are signs, and 0 is not.
theorem isSign_values : IsSign (1 : ℝ) ∧ IsSign (-1 : ℝ) ∧ ¬ IsSign (0 : ℝ) := sorry

-- The trivial order-1 matrix (1) is a circulant Hadamard matrix.
theorem exists_circulant_hadamard_one : ExistsRealCirculantHadamard 1 := sorry

-- No circulant Hadamard matrix of order 2 exists: its rows are (a,b) and (b,a), with inner product 2ab ≠ 0.
theorem not_exists_circulant_hadamard_two : ¬ ExistsRealCirculantHadamard 2 := sorry

-- No ±1 Hadamard matrix of order 3 exists, so there is no circulant one either (row inner products are odd).
theorem not_exists_circulant_hadamard_three : ¬ ExistsRealCirculantHadamard 3 := sorry

-- The matrix with first row (1,1,1,-1), whose rows are its cyclic shifts, is circulant.
theorem h4_isCirculant : IsCirculant h4 := sorry

-- That order-4 matrix is a sign Hadamard matrix: H Hᵀ = 4 I.
theorem h4_isSignHadamard : IsSignHadamard h4 := sorry

-- A circulant Hadamard matrix of order 4 exists.
theorem exists_circulant_hadamard_four : ExistsRealCirculantHadamard 4 := sorry

-- Sylvester's 2×2 matrix [[1,1],[1,-1]] is a sign Hadamard matrix of order 2.
theorem sylv2_isSignHadamard : IsSignHadamard sylv2 := sorry

-- Sylvester's 2×2 matrix is not circulant, because its diagonal entries 1 and -1 differ.
theorem sylv2_not_isCirculant : ¬ IsCirculant sylv2 := sorry

-- The all-ones 4×4 matrix is a circulant sign matrix but not Hadamard, since H Hᵀ ≠ 4 I.
theorem ones4_circulant_not_hadamard : IsCirculant ones4 ∧ ¬ IsSignHadamard ones4 := sorry

end Refuto.Fuzz.Oracle.CirculantHadamard
