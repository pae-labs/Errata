-- fuzz-upstream: openai-math
-- fuzz-open: OAI.QuantitativeVanDerWaerden Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
import OAI.Combinatorics.ProgressionColoring.Model

namespace Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
open OAI.QuantitativeVanDerWaerden

-- IsRamsey is monotone in the interval length: a longer interval still forces a monochromatic progression.
theorem isRamsey_mono_length :
    ∀ (α : Type) (k N M : ℕ), N ≤ M → IsRamsey α k N → IsRamsey α k M := sorry

-- IsRamsey is monotone in the number of terms: forcing k+1 terms also forces k terms.
theorem isRamsey_mono_terms :
    ∀ (α : Type) (k N : ℕ), IsRamsey α (k + 1) N → IsRamsey α k N := sorry

-- More colours make the Ramsey property harder: r+1 colours forcing implies r colours forcing.
theorem isRamsey_mono_colours :
    ∀ (r k N : ℕ), IsRamsey (Fin (r + 1)) k N → IsRamsey (Fin r) k N := sorry

-- The Ramsey property only depends on the number of colours (invariance under relabelling colours).
theorem isRamsey_equiv_invariant :
    ∀ (α β : Type) (e : α ≃ β) (k N : ℕ), IsRamsey α k N ↔ IsRamsey β k N := sorry

-- With one colour, an interval of length N forces k terms exactly when k ≤ N (so W_1(k) = k).
theorem isRamsey_one_colour_iff :
    ∀ (k N : ℕ), 1 ≤ k → (IsRamsey (Fin 1) k N ↔ k ≤ N) := sorry

-- W_1(k) = k for every positive k.
theorem W_one_colour :
    ∀ k : ℕ, 1 ≤ k → W 1 k = k := sorry

-- W_r(1) = 1 for every positive number of colours.
theorem W_one_term :
    ∀ r : ℕ, 1 ≤ r → W r 1 = 1 := sorry

-- W_r(2) = r + 1 (pigeonhole), for every positive number of colours.
theorem W_two_terms :
    ∀ r : ℕ, 1 ≤ r → W r 2 = r + 1 := sorry

-- Block-colouring lower bound: any forcing length N satisfies r(k-1) < N, for r ≥ 1, k ≥ 2.
theorem isRamsey_lower_bound :
    ∀ (r k N : ℕ), 1 ≤ r → 2 ≤ k → IsRamsey (Fin r) k N → r * (k - 1) < N := sorry

-- W is the least forcing length: any positive forcing length bounds W from above.
theorem W_le_of_isRamsey :
    ∀ (r k N : ℕ), 0 < N → IsRamsey (Fin r) k N → W r k ≤ N := sorry

end Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
