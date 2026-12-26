import OAI.Combinatorics.ProgressionColoring.Model

/-!
# Stage 0 evidence: quantitative lower bounds for van der Waerden numbers

Small instances checked against the upstream definitions `MonoAP`, `HasMonoAP`,
`IsRamsey` and `W`. This file imports the upstream definitions only; it does
not import the module that proves the theorem, so nothing here is derived from
it.

The preprint's introduction (first paragraph) reads: for positive integers `r`
and `k`, `W_r(k)` is the least positive integer `N` such that every map
`[N] → [r]` is constant on some arithmetic progression
`a, a+d, …, a+(k-1)d` with `a, d ≥ 1` and `a+(k-1)d ≤ N`, where
`[N] = {1, …, N}`, and using fewer than `r` colours is allowed. So `r` is the
number of colours, `k` the number of terms, the common difference is positive,
and `W_r(k)` is the first length at which a monochromatic progression is forced
(not the last length at which it can be avoided). The upstream `W r k` takes
the arguments in the same order and uses positions `0, …, N-1` instead of
`1, …, N`.

The expected values below were worked out by hand from that reading before
being stated against the upstream definitions:

* `W_r(1) = 1`: a single point is a one-term progression.
* `W_r(2) = r + 1`: `r` points can receive `r` different colours; among
  `r + 1` points two share a colour, and any two points are a two-term
  progression.
* `W_1(k) = k`: with one colour the only requirement is that `k` terms fit,
  and the shortest progression is `1, 2, …, k`.
* `W_2(3) = 9`: the colouring `0,0,1,1,0,0,1,1` of eight points has no
  monochromatic three-term progression (each colour class is `{x, x+1, x+4,
  x+5}`), and the classical value of the two-colour, three-term van der
  Waerden number is 9.

The preprint restricts `r` and `k` to positive integers. The instances
`W_length_zero`, `W_zero_colours`, `isRamsey_zero_colours_zero`,
`W_eq_zero_iff` and `sInf_infinite_colours` record what the upstream
definition does outside that range; their expected values are the literal
extension of the preprint's sentence (an empty progression fits in one point;
there is no map into an empty colour set; "least positive" excludes `N = 0`).

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.VanDerWaerden

open OAI.QuantitativeVanDerWaerden

/-- The period-four colouring `0,0,1,1,0,0,1,1,0,…` of positions `0,1,2,…`. -/
def c8 : ℕ → Fin 2 := fun n => if n % 4 < 2 then 0 else 1

/-! ## Helpers: only the defining infimum is unfolded -/

/-- A longer interval is still Ramsey. -/
theorem isRamsey_mono {α : Type*} {k N M : ℕ} (h : IsRamsey α k N) (hNM : N ≤ M) :
    IsRamsey α k M := by
  intro c
  obtain ⟨a, d, hd, hlt, hm⟩ := h c
  exact ⟨a, d, hd, by omega, hm⟩

/-- `W r k = n` when `n` is Ramsey and `n - 1` is not. -/
theorem W_eq_of {r k n : ℕ} (hn : 0 < n) (h : IsRamsey (Fin r) k n)
    (h' : ¬ IsRamsey (Fin r) k (n - 1)) : W r k = n := by
  unfold W
  apply le_antisymm
  · exact Nat.sInf_le ⟨hn, h⟩
  · refine le_csInf ⟨n, hn, h⟩ ?_
    rintro m ⟨-, hm⟩
    by_contra hlt
    exact h' (isRamsey_mono hm (by omega))

/-- `W r k = 1` when the one-point interval is Ramsey. -/
theorem W_eq_one_of {r k : ℕ} (h : IsRamsey (Fin r) k 1) : W r k = 1 := by
  unfold W
  apply le_antisymm
  · exact Nat.sInf_le ⟨one_pos, h⟩
  · exact le_csInf ⟨1, one_pos, h⟩ fun _ hm => hm.1

/-! ## `MonoAP`: `k` terms starting at `a` with difference `d` -/

/-- Positions `0, 4, 8` all have colour `0`. -/
theorem c8_monoAP_step_four : MonoAP c8 3 0 4 := by
  intro j hj
  interval_cases j <;> decide

/-- A two-term progression looks at two positions only: `0, 1` have colour
`0`, and position `2` (colour `1`) is not consulted. -/
theorem c8_monoAP_pair : MonoAP c8 2 0 1 := by
  intro j hj
  interval_cases j <;> decide

/-- Positions `0, 1, 2` have colours `0, 0, 1`. -/
theorem c8_not_monoAP_consecutive : ¬ MonoAP c8 3 0 1 := by
  intro h
  exact absurd (h 2 (by norm_num)) (by decide)

/-! ## `HasMonoAP`: the progression must fit inside the first `N` positions -/

/-- Nine positions `0, …, 8` contain the progression `0, 4, 8`. -/
theorem c8_hasMonoAP_nine : HasMonoAP c8 3 9 :=
  ⟨0, 4, by omega, by omega, c8_monoAP_step_four⟩

/-- Eight positions `0, …, 7` contain no monochromatic three-term progression
with positive difference: the last term must be at most `7`, and a difference
of `0` does not count. -/
theorem c8_not_hasMonoAP_eight : ¬ HasMonoAP c8 3 8 := by
  rintro ⟨a, d, hd, hlt, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have key : ∀ a < 8, ∀ d < 4, 0 < d → a + 2 * d < 8 →
      ¬ (c8 (a + 1 * d) = c8 a ∧ c8 (a + 2 * d) = c8 a) := by decide
  exact key a (by omega) d (by omega) hd (by omega) ⟨h1, h2⟩

/-! ## `IsRamsey` and `W` for two colours and three terms: the value 9 -/

/-- Eight points can be two-coloured without a monochromatic three-term
progression. -/
theorem not_isRamsey_two_three_eight : ¬ IsRamsey (Fin 2) 3 8 :=
  fun h => c8_not_hasMonoAP_eight (h c8)

/-- All `2 ^ 9 = 512` colourings of nine points, as nine colour variables. -/
theorem nine_points : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin 2,
    ∃ a < 9, ∃ d < 5, 0 < d ∧ a + 2 * d < 9 ∧
      [x0, x1, x2, x3, x4, x5, x6, x7, x8].getD (a + 1 * d) 0
        = [x0, x1, x2, x3, x4, x5, x6, x7, x8].getD a 0 ∧
      [x0, x1, x2, x3, x4, x5, x6, x7, x8].getD (a + 2 * d) 0
        = [x0, x1, x2, x3, x4, x5, x6, x7, x8].getD a 0 := by
  decide

/-- Every two-colouring of nine points has a monochromatic three-term
progression. -/
theorem isRamsey_two_three_nine : IsRamsey (Fin 2) 3 9 := by
  intro c
  obtain ⟨a, -, d, -, hd, hlt, h1, h2⟩ :=
    nine_points (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)
  have get : ∀ i < 9,
      [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8].getD i 0 = c i := by
    intro i hi
    interval_cases i <;> rfl
  rw [get _ (by omega), get _ (by omega)] at h1 h2
  refine ⟨a, d, hd, by omega, ?_⟩
  intro j hj
  interval_cases j
  · simp
  · exact h1
  · exact h2

/-- The two-colour, three-term van der Waerden number is `9`, not `8`. -/
theorem W_two_three : W 2 3 = 9 :=
  W_eq_of (by norm_num) isRamsey_two_three_nine not_isRamsey_two_three_eight

/-! ## Closed forms in the smallest cases -/

/-- One-term progressions: `W_r(1) = 1`. -/
theorem W_length_one (r : ℕ) : W r 1 = 1 := by
  apply W_eq_one_of
  intro c
  refine ⟨0, 1, by omega, by omega, ?_⟩
  intro j hj
  interval_cases j
  simp

/-- Two-term progressions: `W_r(2) = r + 1` by the pigeonhole principle. The
first argument of `W` is the number of colours. -/
theorem W_length_two (r : ℕ) : W r 2 = r + 1 := by
  rcases r with _ | r
  · apply W_eq_one_of
    intro c
    exact (c 0).elim0
  · apply W_eq_of (Nat.succ_pos _)
    · intro c
      obtain ⟨x, y, hxy, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (r + 1 + 1) => c i.val) (by simp)
      have hx := x.isLt
      have hy := y.isLt
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨x.val, y.val - x.val, by omega, by omega, ?_⟩
        intro j hj
        interval_cases j
        · simp
        · have : x.val + 1 * (y.val - x.val) = y.val := by omega
          rw [this]
          exact hc.symm
      · refine ⟨y.val, x.val - y.val, by omega, by omega, ?_⟩
        intro j hj
        interval_cases j
        · simp
        · have : y.val + 1 * (x.val - y.val) = x.val := by omega
          rw [this]
          exact hc
    · intro h
      obtain ⟨a, d, hd, hlt, hm⟩ :=
        h (fun n => ⟨n % (r + 1), Nat.mod_lt n (Nat.succ_pos r)⟩)
      have h1 : (a + 1 * d) % (r + 1) = a % (r + 1) :=
        congrArg Fin.val (hm 1 (by norm_num))
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega

/-- One colour: `W_1(k) = k` for `k ≥ 1`, the second argument of `W` being the
number of terms. -/
theorem W_one_colour (k : ℕ) (hk : 0 < k) : W 1 k = k := by
  apply W_eq_of hk
  · intro c
    refine ⟨0, 1, by omega, by omega, ?_⟩
    intro j _
    exact Subsingleton.elim _ _
  · intro h
    obtain ⟨a, d, hd, hlt, -⟩ := h (fun _ => 0)
    nlinarith [Nat.sub_add_cancel hk, Nat.mul_le_mul_left (k - 1) hd]

/-! ## Outside the preprint's range `r, k ≥ 1` -/

/-- Zero terms: `k - 1` is the truncated natural-number subtraction, so the
bound reads `a < N` and the empty progression fits in one point. The literal
extension of the preprint's sentence gives the same value `1`. -/
theorem W_length_zero (r : ℕ) : W r 0 = 1 := by
  apply W_eq_one_of
  intro c
  exact ⟨0, 1, by omega, by omega, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- Zero colours: there is no colouring at all, so every positive `N`
qualifies and the least one is `1`. -/
theorem W_zero_colours (k : ℕ) : W 0 k = 1 := by
  apply W_eq_one_of
  intro c
  exact (c 0).elim0

/-- With zero colours even the empty interval is Ramsey; `W 0 k` is `1` and
not `0` only because the definition asks for a positive `N`. -/
theorem isRamsey_zero_colours_zero (k : ℕ) : IsRamsey (Fin 0) k 0 :=
  fun c => (c 0).elim0

/-- The value `0` is the junk value of the infimum: `W r k = 0` exactly when
no positive interval is Ramsey, that is, when van der Waerden's theorem fails
for `r` and `k`. -/
theorem W_eq_zero_iff (r k : ℕ) :
    W r k = 0 ↔ ∀ N, 0 < N → ¬ IsRamsey (Fin r) k N := by
  unfold W
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (h | h) N hN hR
    · exact absurd h.1 (lt_irrefl 0)
    · exact (Set.eq_empty_iff_forall_notMem.mp h) N ⟨hN, hR⟩
  · intro h
    right
    exact Set.eq_empty_iff_forall_notMem.mpr fun N hN => h N hN.1 hN.2

/-- The junk value in an actual instance: with infinitely many colours the
identity colouring has no monochromatic pair, no interval is Ramsey, and the
infimum used to define `W` is `0`. -/
theorem sInf_infinite_colours : sInf {N : ℕ | 0 < N ∧ IsRamsey ℕ 2 N} = 0 := by
  have h : {N : ℕ | 0 < N ∧ IsRamsey ℕ 2 N} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro N ⟨-, hR⟩
    obtain ⟨a, d, hd, -, hm⟩ := hR id
    have h1 := hm 1 (by norm_num)
    simp only [id] at h1
    omega
  rw [h, Nat.sInf_empty]

end Refuto.Stage0.VanDerWaerden

#print axioms Refuto.Stage0.VanDerWaerden.c8_monoAP_step_four
#print axioms Refuto.Stage0.VanDerWaerden.c8_monoAP_pair
#print axioms Refuto.Stage0.VanDerWaerden.c8_not_monoAP_consecutive
#print axioms Refuto.Stage0.VanDerWaerden.c8_hasMonoAP_nine
#print axioms Refuto.Stage0.VanDerWaerden.c8_not_hasMonoAP_eight
#print axioms Refuto.Stage0.VanDerWaerden.not_isRamsey_two_three_eight
#print axioms Refuto.Stage0.VanDerWaerden.isRamsey_two_three_nine
#print axioms Refuto.Stage0.VanDerWaerden.W_two_three
#print axioms Refuto.Stage0.VanDerWaerden.W_length_one
#print axioms Refuto.Stage0.VanDerWaerden.W_length_two
#print axioms Refuto.Stage0.VanDerWaerden.W_one_colour
#print axioms Refuto.Stage0.VanDerWaerden.W_length_zero
#print axioms Refuto.Stage0.VanDerWaerden.W_zero_colours
#print axioms Refuto.Stage0.VanDerWaerden.isRamsey_zero_colours_zero
#print axioms Refuto.Stage0.VanDerWaerden.W_eq_zero_iff
#print axioms Refuto.Stage0.VanDerWaerden.sInf_infinite_colours
