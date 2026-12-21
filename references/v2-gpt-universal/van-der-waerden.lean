-- fuzz-upstream: openai-math
-- fuzz-open: OAI.QuantitativeVanDerWaerden Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
import OAI.Combinatorics.ProgressionColoring.Model

namespace Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
open OAI.QuantitativeVanDerWaerden

-- Extending a progression by one term requires the new term to have the starting colour.
theorem mono_ap_succ_iff {α : Type*} (c : ℕ → α) {k a d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    MonoAP c (k + 1) a d ↔ MonoAP c k a d ∧ c (a + k * d) = c a := sorry

-- Existence of a monochromatic progression depends only on the first N colours.
theorem has_mono_ap_prefix_congr {α : Type*} (c c' : ℕ → α) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) (h : ∀ i < N, c i = c' i) :
    HasMonoAP c k N ↔ HasMonoAP c' k N := sorry

-- A two-term monochromatic progression is a pair of distinct positions with the same colour.
theorem has_mono_ap_two_iff {α : Type*} (c : ℕ → α) {N : ℕ}
    (hN : 0 < N) :
    HasMonoAP c 2 N ↔ ∃ i j : ℕ, i < j ∧ j < N ∧ c i = c j := sorry

-- When the interval has at most k positions, a k-term progression must fill it in order.
theorem has_mono_ap_of_interval_le_length_iff {α : Type*} (c : ℕ → α) {k N : ℕ}
    (hk : 0 < k) (hN : 0 < N) (hNk : N ≤ k) :
    HasMonoAP c k N ↔ N = k ∧ ∀ i < k, c i = c 0 := sorry

-- Giving each of r consecutive blocks of size k − 1 its own colour avoids k-term progressions.
theorem consecutive_block_coloring_avoids_mono_ap {r k : ℕ}
    (hr : 0 < r) (hk : 1 < k) :
    ¬ HasMonoAP
      (fun i : ℕ => (⟨(i / (k - 1)) % r, Nat.mod_lt _ hr⟩ : Fin r))
      k (r * (k - 1)) := sorry

-- A Ramsey guarantee persists with fewer colours, shorter progressions, and larger intervals.
theorem is_ramsey_mono {r s k l N M : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hN : 0 < N)
    (hrs : r ≤ s) (hkl : k ≤ l) (hNM : N ≤ M) :
    IsRamsey (Fin s) l N → IsRamsey (Fin r) k M := sorry

-- Once a positive Ramsey interval exists, the positive Ramsey lengths are exactly those at or above W.
theorem is_ramsey_iff_w_le {r k N : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hN : 0 < N)
    (hex : ∃ M : ℕ, 0 < M ∧ IsRamsey (Fin r) k M) :
    IsRamsey (Fin r) k N ↔ W r k ≤ N := sorry

-- With any positive number of colours, a single position forces a one-term progression.
theorem w_length_one {r : ℕ} (hr : 0 < r) :
    W r 1 = 1 := sorry

-- The first interval that forces a repeated colour has r + 1 positions.
theorem w_length_two {r : ℕ} (hr : 0 < r) :
    W r 2 = r + 1 := sorry

-- With one colour, k consecutive positions form the first possible k-term progression.
theorem w_one_color {k : ℕ} (hk : 0 < k) :
    W 1 k = k := sorry

end Refuto.Fuzz.Oracle.QuantitativeVanDerWaerden
