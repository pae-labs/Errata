-- fuzz-upstream: openai-math
-- fuzz-open: OAI.QuantitativeVanDerWaerden Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
import OAI.Combinatorics.ProgressionColoring.Model

namespace Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
open OAI.QuantitativeVanDerWaerden

def paired_colouring (n : ℕ) : Fin 2 :=
  if n % 4 < 2 then 0 else 1

-- A one-term progression is monochromatic even when its next point has a different colour.
theorem mono_ap_singleton_at_zero :
    MonoAP (fun n : ℕ => if n = 0 then (1 : Fin 2) else 0) 1 0 1 := sorry

-- The progression with indices 1, 3, and 5 uses exactly those three points.
theorem mono_ap_three_terms_with_step_two :
    MonoAP (fun n : ℕ => if n = 1 ∨ n = 3 ∨ n = 5 then (1 : Fin 2) else 0)
      3 1 2 := sorry

-- A different colour on the third term prevents monochromaticity.
theorem mono_ap_checks_the_third_term :
    ¬ MonoAP (fun n : ℕ => if n = 5 then (1 : Fin 2) else 0) 3 1 2 := sorry

-- The colouring 00110011 avoids monochromatic three-term progressions on eight points.
theorem paired_colouring_avoids_three_terms_at_eight :
    ¬ HasMonoAP paired_colouring 3 8 := sorry

-- The ninth point completes a monochromatic progression at indices 0, 4, and 8.
theorem paired_colouring_has_three_terms_at_nine :
    HasMonoAP paired_colouring 3 9 := sorry

-- Three points in two colours always contain a monochromatic pair.
theorem two_colours_force_a_pair_at_three :
    IsRamsey (Fin 2) 2 3 := sorry

-- One point forces a one-term progression with four colours.
theorem w_four_colours_one_term :
    W 4 1 = 1 := sorry

-- Four points are the least length forcing a pair with three colours.
theorem w_three_colours_two_terms :
    W 3 2 = 4 := sorry

-- With one colour, four points are the least length supporting four terms.
theorem w_one_colour_four_terms :
    W 1 4 = 4 := sorry

-- Nine points are the least length forcing three terms with two colours.
theorem w_two_colours_three_terms :
    W 2 3 = 9 := sorry

end Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
