-- fuzz-upstream: openai-math
-- fuzz-open: OAI.QuantitativeVanDerWaerden Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
import OAI.Combinatorics.ProgressionColoring.Model

namespace Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
open OAI.QuantitativeVanDerWaerden

-- Explicit 2-colouring 0,0,1,1,0,0,1,1,… (period 4); on {0,…,7} it has no monochromatic 3-term AP.
def blockColoring : ℕ → Fin 2 := fun n => if n % 4 < 2 then 0 else 1

-- Explicit 2-colouring separating position 0 from all later positions.
def firstApart : ℕ → Fin 2 := fun n => if n = 0 then 0 else 1

-- W_r(1) = 1: a single term is always a monochromatic progression, and N must be positive.
theorem W_two_one : W 2 1 = 1 := sorry

-- W_1(k) = k: with one colour, the first length that fits a k-term progression is k.
theorem W_one_three : W 1 3 = 3 := sorry

-- With one colour, length 2 is too short for a 3-term progression (the difference must be positive).
theorem not_isRamsey_one_three_two : ¬ IsRamsey (Fin 1) 3 2 := sorry

-- W_r(2) = r + 1 for r = 2.
theorem W_two_two : W 2 2 = 3 := sorry

-- W_r(2) = r + 1 for r = 3.
theorem W_three_two : W 3 2 = 4 := sorry

-- Difference zero is not allowed: two distinct colours on {0,1} give no monochromatic 2-term AP.
theorem firstApart_no_monoAP : ¬ HasMonoAP firstApart 2 2 := sorry

-- Every 2-colouring of a length-3 interval has a monochromatic 2-term AP (pigeonhole).
theorem isRamsey_two_two_three : IsRamsey (Fin 2) 2 3 := sorry

-- The colouring 00110011 of length 8 avoids monochromatic 3-term APs, so W_2(3) > 8.
theorem blockColoring_no_monoAP : ¬ HasMonoAP blockColoring 3 8 := sorry

-- Hence length 8 is not Ramsey for 2 colours and 3 terms.
theorem not_isRamsey_two_three_eight : ¬ IsRamsey (Fin 2) 3 8 := sorry

-- W_2(3) = 9, the classical value stated in the manuscript.
theorem W_two_three : W 2 3 = 9 := sorry

end Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
