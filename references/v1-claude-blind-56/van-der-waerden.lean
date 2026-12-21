-- fuzz-upstream: openai-math
-- fuzz-open: OAI.QuantitativeVanDerWaerden Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
-- The claims of ../QuantitativeVanDerWaerden.lean, importing OAI.Combinatorics.ProgressionColoring.Model, the module the planted edits change, in place of ComparatorChallenges.QuantitativeVanDerWaerden.
import OAI.Combinatorics.ProgressionColoring.Model

/-!
OpenAI, *Quantitative Superexponential Bounds for van der Waerden Numbers*
(September 23, 2026), §1, p. 1, interval definition and Theorem 1.1;
Appendix A, p. 22, Theorem A.1 and its boundary cases.

Subtracting one from each manuscript position replaces [1, N] by
[0, N). The progression must have positive difference and exactly the
requested number of terms. On the first nine positions the independent
word below is 010110100: (3, 4) is monochromatic but (3, 4, 5) is not, and
(2, 5, 8) is a monochromatic triple only once position 8 is included.
To see why the two-colour threshold is nine, the length-eight prefix
avoids all triples (steps 1, 2, and 3); at length nine, each of the
512 binary words meets one of the 16 triples (starts 0 through 6, 4, 2,
and 0 for steps 1 through 4 respectively).

These are finite checks of the threshold used in Theorem 1.1, including
positive-parameter boundary values. They do not check the large-length
estimate, the logarithmic exponent, or conventions at zero parameters.
-/
namespace Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden

open OAI.QuantitativeVanDerWaerden

def twoColourWord (i : ℕ) : Fin 2 :=
  if i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 then 1 else 0

theorem pair_does_not_read_third_term :
    MonoAP twoColourWord 2 3 1 ∧ ¬ MonoAP twoColourWord 3 3 1 := sorry

theorem length_eight_prefix_avoids_triples : ¬ HasMonoAP twoColourWord 3 8 := sorry

theorem length_nine_prefix_has_triple : HasMonoAP twoColourWord 3 9 := sorry

theorem length_nine_forces_a_triple : IsRamsey (Fin 2) 3 9 := sorry

theorem two_colour_triple_threshold_agrees : W 2 3 = 9 := sorry

theorem one_term_threshold_agrees : W 3 1 = 1 := sorry

theorem two_term_threshold_agrees : W 3 2 = 4 := sorry

theorem one_colour_threshold_agrees : W 1 5 = 5 := sorry

end Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
