import Statement

/-!
# Stage 0 evidence: VP ≠ VNP over every field

Small instances checked against the upstream definitions `Computes`, `Family`,
`VP`, `VNP` and `Separation` of `Statement.lean`, and a few against `perm`,
`hc` and `Beyond`, which the other targets of the same project use. This file
imports the statement module only. It does not import the module that proves
the theorems, so nothing here is derived from the upstream proof.

The reading is the paper's own text: "VP ≠ VNP over every field" (Claude,
Anthropic), `paper.pdf` in the upstream release, Section 1 and Section 1.3.

* An arithmetic circuit over a commutative ring `R` is a finite list of
  polynomials over `R`, each of which is a variable, a constant from `R`, or
  the sum or the product of two earlier entries of the list, which may be the
  same entry. The entries are the gates, the circuit computes each polynomial
  in the list, and its size is the length of the list, so variables and
  constants count as gates.
* A family `(f_n)` over a field is in VP if the number of variables of `f_n`,
  its degree and the size of the smallest circuit that computes it are all
  bounded by polynomials in `n`.
* The family is in VNP if `f_n(x) = ∑_{e ∈ {0,1}^{r(n)}} g_n(x, e)` for some
  family `(g_n)` in VP. "Clearly VP ⊆ VNP", by `r(n) = 0` (proof of
  Corollary L.3).
* `PERM_m = ∑_{σ ∈ S_m} ∏_i x_{i,σ(i)}`, and `HC_m` is the same sum over the
  `(m - 1)!` cyclic permutations.
* Corollary 1.2: over every field, VP is a proper subset of VNP.

All expected values were worked out by hand from this reading before being
stated against the upstream definitions. Three choices of reading are used.
"Bounded by a polynomial in `n`" is read as "at most `n ^ a + a` for some
natural number `a`", which is what upstream writes; every polynomial bound is
of this form for a large enough `a`. "The number of variables of `f_n`" is the
size of the variable set that `f_n` comes with, not the number of variables
that occur in it; `manyVars_not_mem_VP` and `manyVars_not_mem_VNP` record what
this excludes. "Its degree" is the total degree.

The target says that VP is a proper subset of VNP. The errors to look for are
a `VP` that is too small, a `VNP` that is too large, and an inclusion that
holds for the wrong reason; the negative instances for `VP` and `VNP` and the
exact circuit sizes test that.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.VpVnp

open MvPolynomial Statement

universe u

/-! ## Circuits -/

section Circuits

variable {R : Type u} {V : Type} [CommSemiring R]

/-- The paper's circuit, word for word: a finite list of polynomials, each of
which is a variable, a constant, or the sum or the product of two earlier
entries, which may be the same entry. -/
def IsCircuit (L : List (MvPolynomial V R)) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length),
    (∃ v : V, L[k] = X v) ∨ (∃ a : R, L[k] = C a) ∨
    (∃ (i j : ℕ) (hi : i < k) (hj : j < k), L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ (i j : ℕ) (hi : i < k) (hj : j < k), L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

/-- The empty circuit computes nothing: no polynomial has a circuit with no
gates. -/
theorem not_computes_zero (f : MvPolynomial V R) : ¬ Computes f 0 := by
  rintro ⟨l, -, k, hk, -⟩
  exact Nat.not_lt_zero k hk

/-- The circuits with one gate compute exactly the variables and the
constants. -/
theorem computes_one_iff (f : MvPolynomial V R) :
    Computes f 1 ↔ (∃ v : V, f = X v) ∨ ∃ a : R, f = C a := by
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    obtain rfl : k = 0 := by omega
    rcases hl 0 (by omega) with h | h | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · omega
    · omega
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨fun _ => X v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by omega, rfl⟩
    · exact ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by omega, rfl⟩

/-- The circuits with two gates: the first gate `g` is a variable or a
constant, and the second is a variable, a constant, `g + g` or `g * g`. -/
theorem computes_two_iff (f : MvPolynomial V R) :
    Computes f 2 ↔ ∃ g : MvPolynomial V R, ((∃ v : V, g = X v) ∨ ∃ a : R, g = C a) ∧
      (f = g ∨ (∃ v : V, f = X v) ∨ (∃ a : R, f = C a) ∨ f = g + g ∨ f = g * g) := by
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    have h0 : (∃ v : V, l 0 = X v) ∨ ∃ a : R, l 0 = C a := by
      rcases hl 0 (by omega) with h | h | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · omega
      · omega
    refine ⟨l 0, h0, ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Or.inl rfl
    · rcases hl 1 (by omega) with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro ⟨g, hg, hf⟩
    refine ⟨fun k => if k = 0 then g else f, fun k hk => ?_, 1, by omega, by simp⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rcases hg with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (by simpa using h))
    · rcases hf with h | h | h | h | h
      · rcases hg with ⟨v, hv⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨v, by simp [h, hv]⟩
        · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, 0, by omega, by simpa using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, 0, by omega, by simpa using h⟩))

/-- "At most `s` gates": a circuit can be padded with constant gates. The
entries of the upstream list from index `s` on are not constrained, so the
padding has to be made here. -/
theorem computes_mono {f : MvPolynomial V R} {s t : ℕ} (h : Computes f s) (hst : s ≤ t) :
    Computes f t := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun m => if m < s then l m else C 0, fun m _ => ?_, k, by omega, if_pos hk⟩
  by_cases hm : m < s
  · rcases hl m hm with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, by beta_reduce; rw [if_pos hm, h]⟩
    · exact Or.inr (Or.inl ⟨a, by beta_reduce; rw [if_pos hm, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        beta_reduce; rw [if_pos hm, if_pos (hi.trans hm), if_pos (hj.trans hm), h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        beta_reduce; rw [if_pos hm, if_pos (hi.trans hm), if_pos (hj.trans hm), h]⟩))
  · exact Or.inr (Or.inl ⟨0, if_neg hm⟩)

/-- `Computes f s` says exactly that some circuit in the paper's sense, a
finite list of length `s`, has `f` among its entries. -/
theorem computes_iff_circuit (f : MvPolynomial V R) (s : ℕ) :
    Computes f s ↔ ∃ L : List (MvPolynomial V R), IsCircuit L ∧ L.length = s ∧ f ∈ L := by
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    refine ⟨(List.range s).map l, fun m hm => ?_, by simp, ?_⟩
    · have hm' : m < s := by simpa using hm
      rcases hl m hm' with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact Or.inl ⟨v, by simpa using h⟩
      · exact Or.inr (Or.inl ⟨a, by simpa using h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hi, hj, by simpa using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, hi, hj, by simpa using h⟩))
    · exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  · rintro ⟨L, hL, rfl, hf⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    have key : ∀ m (hm : m < L.length), L.getD m 0 = L[m] := fun m hm => by simp [hm]
    refine ⟨fun m => L.getD m 0, fun m hm => ?_, k, hk, key k hk⟩
    rcases hL m hm with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, j, hi, hj, h⟩ | ⟨i, j, hi, hj, h⟩
    · exact Or.inl ⟨v, by beta_reduce; rw [key m hm, h]⟩
    · exact Or.inr (Or.inl ⟨a, by beta_reduce; rw [key m hm, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        beta_reduce; rw [key m hm, key i (hi.trans hm), key j (hj.trans hm), h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        beta_reduce; rw [key m hm, key i (hi.trans hm), key j (hj.trans hm), h]⟩))

/-- `x ^ m` with `m + 1` gates: the list `1, x, x ^ 2, ..., x ^ m`. -/
theorem computes_pow (v : V) (m : ℕ) : Computes (X v ^ m : MvPolynomial V R) (m + 1) := by
  refine ⟨fun k => X v ^ k, fun k _ => ?_, m, by omega, rfl⟩
  rcases k with _ | _ | k
  · exact Or.inr (Or.inl ⟨1, by simp⟩)
  · exact Or.inl ⟨v, by simp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, 1, by omega, by
      show X v ^ (k + 1 + 1) = X v ^ (k + 1) * X v ^ 1
      rw [pow_one, ← pow_succ]⟩))

/-- `x ^ (2 ^ n)` with `n + 1` gates, by squaring `n` times. -/
theorem computes_pow_two_pow (v : V) (n : ℕ) :
    Computes (X v ^ 2 ^ n : MvPolynomial V R) (n + 1) := by
  refine ⟨fun k => X v ^ 2 ^ k, fun k _ => ?_, n, by omega, rfl⟩
  rcases k with _ | k
  · exact Or.inl ⟨v, by simp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, k, by omega, by
      show X v ^ 2 ^ (k + 1) = X v ^ 2 ^ k * X v ^ 2 ^ k
      rw [← pow_add, ← two_mul, ← pow_succ']⟩))

/-- A circuit keeps its size when its variables are renamed. -/
theorem computes_rename {W : Type} (φ : V → W) {f : MvPolynomial V R} {s : ℕ}
    (h : Computes f s) : Computes (rename φ f) s := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun m => rename φ (l m), fun m hm => ?_, k, hk, rfl⟩
  rcases hl m hm with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨φ v, by show rename φ (l m) = _; rw [h, rename_X]⟩
  · exact Or.inr (Or.inl ⟨a, by show rename φ (l m) = _; rw [h, rename_C]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
      show rename φ (l m) = rename φ (l i) + rename φ (l j); rw [h, map_add]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
      show rename φ (l m) = rename φ (l i) * rename φ (l j); rw [h, map_mul]⟩))

/-- `x_0 + ... + x_{n-1}` with `2 n + 1` gates: the constant `0`, then in turn
a variable and the sum so far. -/
theorem computes_sum_vars (n : ℕ) :
    Computes (∑ i : Fin n, (X i : MvPolynomial (Fin n) R)) (2 * n + 1) := by
  let x : ℕ → MvPolynomial (Fin n) R := fun j => if h : j < n then X ⟨j, h⟩ else 0
  let l : ℕ → MvPolynomial (Fin n) R := fun k =>
    if k % 2 = 1 then x (k / 2) else ∑ i ∈ Finset.range (k / 2), x i
  have even : ∀ j, l (2 * j) = ∑ i ∈ Finset.range j, x i := fun j => by
    have h1 : ¬ (2 * j) % 2 = 1 := by omega
    have h2 : (2 * j) / 2 = j := by omega
    show (if (2 * j) % 2 = 1 then _ else _) = _
    rw [if_neg h1, h2]
  have odd : ∀ j, l (2 * j + 1) = x j := fun j => by
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    show (if (2 * j + 1) % 2 = 1 then _ else _) = _
    rw [if_pos h1, h2]
  refine ⟨l, fun k hk => ?_, 2 * n, by omega, ?_⟩
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rcases j with _ | j
      · exact Or.inr (Or.inl ⟨0, by rw [even]; simp⟩)
      · refine Or.inr (Or.inr (Or.inl ⟨2 * j, by omega, 2 * j + 1, by omega, ?_⟩))
        rw [even, even, odd, Finset.sum_range_succ]
    · have hj : j < n := by omega
      exact Or.inl ⟨⟨j, hj⟩, by rw [odd]; exact dif_pos hj⟩
  · rw [even, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => dif_pos i.2

/-- A gate may use the same earlier gate twice: `x * x` has a circuit with two
gates, `x` and `x * x`, and none with one gate. -/
theorem computes_square : Computes (X 0 * X 0 : MvPolynomial (Fin 2) ℚ) 2 ∧
    ¬ Computes (X 0 * X 0 : MvPolynomial (Fin 2) ℚ) 1 := by
  constructor
  · exact (computes_two_iff _).2 ⟨X 0, Or.inl ⟨0, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rw [computes_one_iff]
    rintro (⟨w, h⟩ | ⟨a, h⟩)
    · have := congrArg totalDegree h
      rw [← pow_two, totalDegree_X_pow, totalDegree_X] at this
      omega
    · have := congrArg totalDegree h
      rw [← pow_two, totalDegree_X_pow, totalDegree_C] at this
      omega

/-- Every polynomial of a circuit with two gates is a polynomial in one
variable: its value depends on one coordinate only. -/
theorem one_coordinate_of_computes_two {f : MvPolynomial (Fin 2) ℚ} (h : Computes f 2) :
    ∃ w : Fin 2, ∀ x y : Fin 2 → ℚ, x w = y w → eval x f = eval y f := by
  obtain ⟨g, hg, hf⟩ := (computes_two_iff f).1 h
  have hX : ∀ v : Fin 2, ∃ w : Fin 2, ∀ x y : Fin 2 → ℚ, x w = y w →
      eval x (X v : MvPolynomial (Fin 2) ℚ) = eval y (X v) :=
    fun v => ⟨v, fun x y hxy => by simpa using hxy⟩
  have hC : ∀ a : ℚ, ∃ w : Fin 2, ∀ x y : Fin 2 → ℚ, x w = y w →
      eval x (C a : MvPolynomial (Fin 2) ℚ) = eval y (C a) :=
    fun a => ⟨0, fun x y _ => by simp⟩
  have hg' : ∃ w : Fin 2, ∀ x y : Fin 2 → ℚ, x w = y w → eval x g = eval y g := by
    rcases hg with ⟨v, rfl⟩ | ⟨a, rfl⟩
    exacts [hX v, hC a]
  rcases hf with rfl | ⟨v, rfl⟩ | ⟨a, rfl⟩ | rfl | rfl
  · exact hg'
  · exact hX v
  · exact hC a
  · obtain ⟨w, hw⟩ := hg'
    exact ⟨w, fun x y hxy => by rw [map_add, map_add, hw x y hxy]⟩
  · obtain ⟨w, hw⟩ := hg'
    exact ⟨w, fun x y hxy => by rw [map_mul, map_mul, hw x y hxy]⟩

/-- `x + y` has a circuit with three gates, `x`, `y`, `x + y`, and none with
two: with two gates the second is a variable, a constant, or twice or the
square of the first. -/
theorem computes_add : Computes (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 3 ∧
    ¬ Computes (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 2 := by
  constructor
  · refine ⟨fun k => if k = 0 then X 0 else if k = 1 then X 1 else X 0 + X 1,
      fun k hk => ?_, 2, by omega, by simp⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, 1, by omega, by simp⟩))
  · intro h
    obtain ⟨w, hw⟩ := one_coordinate_of_computes_two h
    fin_cases w
    · have := hw ![0, 1] ![0, 0] rfl
      simp at this
    · have := hw ![1, 0] ![0, 0] rfl
      simp at this

/-- The same for the product `x * y`: three gates and not two. -/
theorem computes_mul : Computes (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 3 ∧
    ¬ Computes (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 2 := by
  constructor
  · refine ⟨fun k => if k = 0 then X 0 else if k = 1 then X 1 else X 0 * X 1,
      fun k hk => ?_, 2, by omega, by simp⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, 1, by omega, by simp⟩))
  · intro h
    obtain ⟨w, hw⟩ := one_coordinate_of_computes_two h
    fin_cases w
    · have := hw ![1, 1] ![1, 0] rfl
      simp at this
    · have := hw ![1, 1] ![0, 1] rfl
      simp at this

end Circuits

/-! ## Families and VP -/

/-- No polynomial bound `n ^ a + a` holds for `2 ^ n`. -/
theorem exists_lt_two_pow (a : ℕ) : ∃ n, n ^ a + a < 2 ^ n := by
  refine ⟨2 ^ (2 * a + 2), ?_⟩
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : (2 * a + 2) * a + 1 ≤ 2 ^ (2 * a + 2) := by
    have e : 2 ^ (2 * a + 2) = 4 * (2 ^ a * 2 ^ a) := by ring
    rw [e]
    nlinarith [Nat.mul_le_mul h1 h1]
  have h3 : (2 ^ (2 * a + 2)) ^ a = 2 ^ ((2 * a + 2) * a) := (pow_mul _ _ _).symm
  have h4 : a < 2 ^ ((2 * a + 2) * a) :=
    lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  calc (2 ^ (2 * a + 2)) ^ a + a
      < 2 ^ ((2 * a + 2) * a) + 2 ^ ((2 * a + 2) * a) := by rw [h3]; omega
    _ = 2 ^ ((2 * a + 2) * a + 1) := by ring
    _ ≤ 2 ^ 2 ^ (2 * a + 2) := Nat.pow_le_pow_right (by norm_num) h2

/-- The family `x ^ (n ^ 2)` in one variable. -/
noncomputable def squarePowers (F : Type u) [CommSemiring F] : Family F where
  vars _ := Unit
  poly n := X () ^ n ^ 2

/-- The family `x ^ (2 ^ n)` in one variable. -/
noncomputable def twoPowPowers (F : Type u) [CommSemiring F] : Family F where
  vars _ := Unit
  poly n := X () ^ 2 ^ n

/-- The family `x_0 + ... + x_{n-1}`, in `n` variables. -/
noncomputable def sumVars (F : Type u) [CommSemiring F] : Family F where
  vars n := Fin n
  poly n := ∑ i : Fin n, X i

/-- The zero polynomial, taken in `2 ^ n` variables. -/
noncomputable def manyVars (F : Type u) [CommSemiring F] : Family F where
  vars n := Fin (2 ^ n)
  poly _ := 0

/-- `x ^ (n ^ 2)` is in VP with `a = 2`: one variable, degree `n ^ 2`, and
`n ^ 2 + 1` gates. -/
theorem squarePowers_mem_VP (F : Type u) [Field F] : squarePowers F ∈ VP F := by
  refine ⟨2, fun n => ⟨?_, ?_, ?_⟩⟩
  · show Fintype.card Unit ≤ n ^ 2 + 2
    rw [Fintype.card_unit]
    omega
  · show (X () ^ n ^ 2 : MvPolynomial Unit F).totalDegree ≤ n ^ 2 + 2
    rw [totalDegree_X_pow]
    omega
  · exact computes_mono (computes_pow () (n ^ 2)) (by omega)

/-- `x_0 + ... + x_{n-1}` is in VP with `a = 2`: `n` variables, degree at most
one, and `2 n + 1 ≤ n ^ 2 + 2` gates. -/
theorem sumVars_mem_VP (F : Type u) [Field F] : sumVars F ∈ VP F := by
  refine ⟨2, fun n => ?_⟩
  have hn : 2 * n ≤ n ^ 2 + 1 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num
    · nlinarith
  refine ⟨?_, ?_, ?_⟩
  · show Fintype.card (Fin n) ≤ n ^ 2 + 2
    rw [Fintype.card_fin]
    omega
  · show (∑ i : Fin n, (X i : MvPolynomial (Fin n) F)).totalDegree ≤ n ^ 2 + 2
    exact (totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le).trans (by omega)
  · exact computes_mono (computes_sum_vars n) (by omega)

/-- `x ^ (2 ^ n)` has one variable and a circuit with `n + 1` gates, and it is
not in VP: its degree `2 ^ n` is not polynomially bounded. -/
theorem twoPowPowers_not_mem_VP (F : Type u) [Field F] :
    (∀ n, Fintype.card ((twoPowPowers F).vars n) = 1 ∧
      Computes ((twoPowPowers F).poly n) (n + 1)) ∧ twoPowPowers F ∉ VP F := by
  refine ⟨fun n => ⟨Fintype.card_unit, computes_pow_two_pow () n⟩, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨n, hn⟩ := exists_lt_two_pow a
  have h := (ha n).2.1
  change (X () ^ 2 ^ n : MvPolynomial Unit F).totalDegree ≤ n ^ a + a at h
  rw [totalDegree_X_pow] at h
  omega

/-- The zero polynomial has degree zero and a circuit with one gate, and as a
polynomial in `2 ^ n` variables it is not in VP: upstream counts the variables
the polynomial comes with, whether or not they occur in it. -/
theorem manyVars_not_mem_VP (F : Type u) [Field F] :
    (∀ n, ((manyVars F).poly n).totalDegree = 0 ∧ Computes ((manyVars F).poly n) 1) ∧
      manyVars F ∉ VP F := by
  refine ⟨fun _ => ⟨totalDegree_zero, (computes_one_iff _).2 (Or.inr ⟨0, C_0.symm⟩)⟩, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨n, hn⟩ := exists_lt_two_pow a
  have h := (ha n).1
  change Fintype.card (Fin (2 ^ n)) ≤ n ^ a + a at h
  rw [Fintype.card_fin] at h
  omega

/-! ## VNP -/

/-- The paper's sum `∑_{e ∈ {0,1}^r} g(x, e)`: the variables `x` stay, and the
`i`-th of the last `r` variables is given the number `e i ∈ {0, 1}`. -/
noncomputable def bitSum {F : Type u} [CommSemiring F] {V : Type} (r : ℕ)
    (g : MvPolynomial (V ⊕ Fin r) F) : MvPolynomial V F :=
  ∑ e : Fin r → Fin 2, aeval (Sum.elim X fun i => ((e i : ℕ) : MvPolynomial V F)) g

/-- Upstream writes the bits as Booleans; it is the same sum. -/
theorem bitSum_eq {F : Type u} [CommSemiring F] {V : Type} (r : ℕ)
    (g : MvPolynomial (V ⊕ Fin r) F) :
    bitSum r g = ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g := by
  have h : ∀ b : Fin 2, ((b : ℕ) : MvPolynomial V F) = if finTwoEquiv b then 1 else 0 := by
    intro b
    fin_cases b <;> simp [finTwoEquiv]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => finTwoEquiv) _ _ fun e => ?_
  have h2 : (fun i => ((e i : ℕ) : MvPolynomial V F)) =
      fun i => if (Equiv.piCongrRight (fun _ => finTwoEquiv) e) i then 1 else 0 :=
    funext fun i => h (e i)
  rw [h2]

/-- `f ∈ VNP` says what the paper says: `f_n = ∑_{e ∈ {0,1}^{r(n)}} g_n(x, e)`
for a family `g` in VP whose variables are those of `f_n` and `r(n)` more. -/
theorem mem_VNP_iff {F : Type u} [CommSemiring F] (f : Family F) :
    f ∈ VNP F ↔ ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
      ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = bitSum (r n) (g n) := by
  constructor
  · rintro ⟨r, g, hg, h⟩
    refine ⟨r, g, hg, fun n => ?_⟩
    rw [bitSum_eq]
    with_reducible exact h n
  · rintro ⟨r, g, hg, h⟩
    refine ⟨r, g, hg, fun n => ?_⟩
    have hn := h n
    rw [bitSum_eq] at hn
    with_reducible exact hn

/-- With no bits the sum has one term, `g` itself. -/
theorem bitSum_zero {F : Type u} [CommSemiring F] {V : Type} (p : MvPolynomial V F) :
    bitSum 0 (rename Sum.inl p) = p := by
  unfold bitSum
  rw [Fintype.sum_unique, aeval_rename]
  simp

/-- A summand that does not involve the bits is counted once for each of the
`2 ^ r` bit vectors. -/
theorem bitSum_const {F : Type u} [CommSemiring F] {V : Type} (r : ℕ) (p : MvPolynomial V F) :
    bitSum r (rename Sum.inl p) = 2 ^ r * p := by
  have h : ∀ e : Fin r → Fin 2,
      aeval (Sum.elim X fun i => ((e i : ℕ) : MvPolynomial V F)) (rename Sum.inl p) = p :=
    fun e => by rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
  simp only [bitSum, h, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- One bit: `∑_{e ∈ {0,1}} (x + e) = x + (x + 1) = 2 x + 1`. -/
theorem bitSum_one_bit :
    bitSum 1 (X (Sum.inl ()) + X (Sum.inr 0) : MvPolynomial (Unit ⊕ Fin 1) ℚ) =
      2 * X () + 1 := by
  have h : (Finset.univ : Finset (Fin 1 → Fin 2)) = {![0], ![1]} := by decide
  unfold bitSum
  rw [h, Finset.sum_pair (by decide)]
  simp
  ring

/-- VP ⊆ VNP, by taking no bits, as the paper says. -/
theorem VP_subset_VNP (F : Type u) [CommSemiring F] : VP F ⊆ VNP F := by
  rintro f ⟨a, ha⟩
  rw [mem_VNP_iff]
  refine ⟨fun _ => 0, fun n => rename Sum.inl (f.poly n), ⟨a, fun n => ⟨?_, ?_, ?_⟩⟩,
    fun n => (bitSum_zero _).symm⟩
  · show Fintype.card (f.vars n ⊕ Fin 0) ≤ n ^ a + a
    simpa using (ha n).1
  · exact (totalDegree_rename_le _ _).trans (ha n).2.1
  · exact computes_rename _ (ha n).2.2

/-- Substituting polynomials of degree at most one does not raise the degree. -/
theorem totalDegree_aeval_le {F : Type u} [CommSemiring F] {V W : Type}
    (σ : V → MvPolynomial W F) (hσ : ∀ v, (σ v).totalDegree ≤ 1) (p : MvPolynomial V F) :
    (aeval σ p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  exact (totalDegree_pow _ _).trans (by nlinarith [hσ i])

/-- VNP is not everything: a family in VNP has polynomially many variables and
polynomial degree, because the sum over the bits has at most the degree of
its summand `g`, and `g` is in VP. -/
theorem VNP_bounds {F : Type u} [Field F] {f : Family F} (h : f ∈ VNP F) :
    ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧
      (f.poly n).totalDegree ≤ n ^ a + a := by
  obtain ⟨r, g, ⟨a, ha⟩, hf⟩ := h
  refine ⟨a, fun n => ⟨?_, ?_⟩⟩
  · have h1 := (ha n).1
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ a + a at h1
    rw [Fintype.card_sum] at h1
    omega
  · have h2 : (g n).totalDegree ≤ n ^ a + a := (ha n).2.1
    rw [hf n]
    refine (totalDegree_finsetSum_le fun e _ => ?_).trans h2
    refine totalDegree_aeval_le _ (fun v => ?_) _
    rcases v with v | i
    · exact (totalDegree_X v).le
    · show (if e i then (1 : MvPolynomial (f.vars n) F) else 0).totalDegree ≤ 1
      split <;> simp

/-- `x ^ (2 ^ n)` is not in VNP either: its degree is too large. -/
theorem twoPowPowers_not_mem_VNP (F : Type u) [Field F] : twoPowPowers F ∉ VNP F := by
  intro h
  obtain ⟨a, ha⟩ := VNP_bounds h
  obtain ⟨n, hn⟩ := exists_lt_two_pow a
  have h2 := (ha n).2
  change (X () ^ 2 ^ n : MvPolynomial Unit F).totalDegree ≤ n ^ a + a at h2
  rw [totalDegree_X_pow] at h2
  omega

/-- The zero polynomial in `2 ^ n` variables is not in VNP either: `g_n` has
at least the variables of `f_n`. So this family does not separate the two
classes. -/
theorem manyVars_not_mem_VNP (F : Type u) [Field F] : manyVars F ∉ VNP F := by
  intro h
  obtain ⟨a, ha⟩ := VNP_bounds h
  obtain ⟨n, hn⟩ := exists_lt_two_pow a
  have h1 := (ha n).1
  change Fintype.card (Fin (2 ^ n)) ≤ n ^ a + a at h1
  rw [Fintype.card_fin] at h1
  omega

/-! ## The separation statement -/

/-- `Separation` unfolds to: over every field, VP is contained in VNP and some
family of VNP is not in VP. -/
theorem separation_iff :
    Separation.{u} ↔ ∀ (F : Type u) [Field F], VP F ⊆ VNP F ∧ ∃ f ∈ VNP F, f ∉ VP F := by
  refine forall_congr' fun F => forall_congr' fun _ => ?_
  rw [Set.ssubset_def, Set.not_subset]

/-- The inclusion always holds, so `Separation` says exactly that over every
field some family of VNP is not in VP. -/
theorem separation_iff_exists :
    Separation.{u} ↔ ∀ (F : Type u) [Field F], ∃ f ∈ VNP F, f ∉ VP F := by
  rw [separation_iff]
  exact ⟨fun h F _ => (h F).2, fun h F _ => ⟨VP_subset_VNP F, h F⟩⟩

/-! ## The permanent and the Hamiltonian cycle polynomial -/

/-- Upstream writes the permanent with `x_{σ(i), i}`, the paper with
`x_{i, σ(i)}`. The two sums agree, as Appendix Q of the paper says. -/
theorem perm_eq_paper (F : Type u) [CommSemiring F] (m : ℕ) :
    perm F m = ∑ σ : Equiv.Perm (Fin m), ∏ i, X (i, σ i) := by
  unfold perm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  exact Fintype.prod_equiv σ _ _ fun i => by simp

/-- `PERM_2 = x_{11} x_{22} + x_{12} x_{21}`. -/
theorem perm_two (F : Type u) [CommSemiring F] :
    perm F 2 = X (0, 0) * X (1, 1) + X (0, 1) * X (1, 0) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [perm, h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, mul_comm]

/-- Ryser's formula for `m = 2`, as printed in the proof of Corollary L.3:
`PERM_2 = ∑_{e ∈ {0,1}^2} (1 - 2 e_1)(1 - 2 e_2)(e_1 x_{11} + e_2 x_{12})(e_1 x_{21} + e_2 x_{22})`.
The four terms are `0`, `-x_{11} x_{21}`, `-x_{12} x_{22}` and
`(x_{11} + x_{12})(x_{21} + x_{22})`. -/
theorem perm_two_ryser :
    perm ℚ 2 = bitSum 2
      ((1 - 2 * X (Sum.inr 0)) * (1 - 2 * X (Sum.inr 1)) *
        ((X (Sum.inr 0) * X (Sum.inl (0, 0)) + X (Sum.inr 1) * X (Sum.inl (0, 1))) *
          (X (Sum.inr 0) * X (Sum.inl (1, 0)) + X (Sum.inr 1) * X (Sum.inl (1, 1))))) := by
  have h : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    decide
  rw [perm_two]
  unfold bitSum
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp [map_ofNat]
  ring

/-- For permutations of `Fin m`, "a cycle on the whole set" means that every
point is carried to every other by some power. -/
theorem isCycleOn_univ_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.IsCycleOn Set.univ ↔ ∀ x y, σ.SameCycle x y := by
  simp [Equiv.Perm.IsCycleOn, Set.bijOn_univ]

/-- A permutation of at least two points with a fixed point is not a cycle on
the whole set. -/
theorem not_isCycleOn_of_fixed {m : ℕ} (σ : Equiv.Perm (Fin m)) (x y : Fin m) (hxy : x ≠ y)
    (hx : σ x = x) : ¬ σ.IsCycleOn Set.univ := fun h =>
  hxy (((isCycleOn_univ_iff σ).1 h x y).eq_of_left hx)

/-- `HC_0 = 1`: the empty permutation counts as a cycle. The paper's `(m - 1)!`
has no meaning at `m = 0`; Appendix Q records this value. -/
theorem hc_zero (F : Type u) [CommSemiring F] : hc F 0 = 1 := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin 0), σ.IsCycleOn Set.univ :=
    fun σ => Equiv.Perm.isCycleOn_of_subsingleton σ _
  simp [hc, h]

/-- `HC_1 = x_{11}`: the identity is the one cyclic permutation of one point,
in agreement with `(1 - 1)! = 1`. -/
theorem hc_one (F : Type u) [CommSemiring F] : hc F 1 = X (0, 0) := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin 1), σ.IsCycleOn Set.univ :=
    fun σ => Equiv.Perm.isCycleOn_of_subsingleton σ _
  simp [hc, h]

/-- `HC_2 = x_{12} x_{21}`: of the two permutations only the transposition is
cyclic, in agreement with `(2 - 1)! = 1`. -/
theorem hc_two (F : Type u) [CommSemiring F] : hc F 2 = X (0, 1) * X (1, 0) := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin 2), σ.IsCycleOn Set.univ ↔ σ = Equiv.swap 0 1 := by
    intro σ
    constructor
    · intro hσ
      have hfix : ∀ τ : Equiv.Perm (Fin 2), τ = Equiv.swap 0 1 ∨ τ 0 = 0 := by decide
      rcases hfix σ with h | h
      · exact h
      · exact absurd hσ (not_isCycleOn_of_fixed σ 0 1 (by decide) h)
    · rintro rfl
      rw [isCycleOn_univ_iff]
      have hpow : ∀ x y : Fin 2, ∃ i : Fin 2,
          ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ^ (i : ℕ)) x = y := by decide
      intro x y
      obtain ⟨i, hi⟩ := hpow x y
      exact ⟨(i : ℕ), by simpa using hi⟩
  have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) => σ.IsCycleOn Set.univ) =
      {Equiv.swap 0 1} := by
    ext σ
    simp [h]
  rw [hc, hfilter, Finset.sum_singleton]
  simp [Fin.prod_univ_two]

/-- `HC_3 = x_{12} x_{23} x_{31} + x_{13} x_{32} x_{21}`: the two 3-cycles, in
agreement with `(3 - 1)! = 2`. -/
theorem hc_three (F : Type u) [CommSemiring F] :
    hc F 3 = X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2, 1) := by
  classical
  have h : ∀ σ : Equiv.Perm (Fin 3), σ.IsCycleOn Set.univ ↔
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    intro σ
    constructor
    · intro hσ
      have hfix : ∀ τ : Equiv.Perm (Fin 3), τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
          τ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ τ 0 = 0 ∨ τ 1 = 1 ∨ τ 2 = 2 := by decide
      rcases hfix σ with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hσ (not_isCycleOn_of_fixed σ 0 1 (by decide) h)
      · exact absurd hσ (not_isCycleOn_of_fixed σ 1 0 (by decide) h)
      · exact absurd hσ (not_isCycleOn_of_fixed σ 2 0 (by decide) h)
    · have hpow : ∀ τ : Equiv.Perm (Fin 3), τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
          τ = Equiv.swap 1 2 * Equiv.swap 0 1 →
          ∀ x y : Fin 3, ∃ i : Fin 3, (τ ^ (i : ℕ)) x = y := by decide
      intro hσ
      rw [isCycleOn_univ_iff]
      intro x y
      obtain ⟨i, hi⟩ := hpow σ hσ x y
      exact ⟨(i : ℕ), by simpa using hi⟩
  have hne : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ.IsCycleOn Set.univ) =
      {Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    ext σ
    simp [h]
  have h10 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  have h11 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
  have h12 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  have h20 : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  have h21 : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
  have h22 : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  rw [hc, hfilter, Finset.sum_pair hne, Fin.prod_univ_three, Fin.prod_univ_three,
    h10, h11, h12, h20, h21, h22]

/-! ## The bound -/

/-- At `m = 2`: `log₂ 2 = 1`, so the bound `m ^ (c (log₂ m)^(1/3))` is `2 ^ c`. -/
theorem beyond_two (c : ℝ) (s : ℕ) : Beyond c 2 s ↔ (2 : ℝ) ^ c < s := by
  simp [Beyond]

/-- At `m = 256` and `c = 1`: `log₂ 256 = 8` and `8 ^ (1/3) = 2`, so the bound
is `256 ^ 2 = 65536`. -/
theorem beyond_256 (s : ℕ) : Beyond 1 256 s ↔ 65536 < s := by
  have h1 : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have h2 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (256 : ℝ) ^ ((1 : ℝ) * 2) = 65536 := by norm_num
  simp only [Beyond, Nat.cast_ofNat, h1, h2, h3]
  exact Nat.ofNat_lt_cast

end Refuto.Stage0.VpVnp

#print axioms Refuto.Stage0.VpVnp.not_computes_zero
#print axioms Refuto.Stage0.VpVnp.computes_one_iff
#print axioms Refuto.Stage0.VpVnp.computes_two_iff
#print axioms Refuto.Stage0.VpVnp.computes_mono
#print axioms Refuto.Stage0.VpVnp.computes_iff_circuit
#print axioms Refuto.Stage0.VpVnp.computes_square
#print axioms Refuto.Stage0.VpVnp.computes_add
#print axioms Refuto.Stage0.VpVnp.computes_mul
#print axioms Refuto.Stage0.VpVnp.squarePowers_mem_VP
#print axioms Refuto.Stage0.VpVnp.sumVars_mem_VP
#print axioms Refuto.Stage0.VpVnp.twoPowPowers_not_mem_VP
#print axioms Refuto.Stage0.VpVnp.manyVars_not_mem_VP
#print axioms Refuto.Stage0.VpVnp.mem_VNP_iff
#print axioms Refuto.Stage0.VpVnp.VP_subset_VNP
#print axioms Refuto.Stage0.VpVnp.VNP_bounds
#print axioms Refuto.Stage0.VpVnp.twoPowPowers_not_mem_VNP
#print axioms Refuto.Stage0.VpVnp.manyVars_not_mem_VNP
#print axioms Refuto.Stage0.VpVnp.separation_iff
#print axioms Refuto.Stage0.VpVnp.separation_iff_exists
#print axioms Refuto.Stage0.VpVnp.perm_eq_paper
#print axioms Refuto.Stage0.VpVnp.perm_two
#print axioms Refuto.Stage0.VpVnp.perm_two_ryser
#print axioms Refuto.Stage0.VpVnp.hc_zero
#print axioms Refuto.Stage0.VpVnp.hc_one
#print axioms Refuto.Stage0.VpVnp.hc_two
#print axioms Refuto.Stage0.VpVnp.hc_three
#print axioms Refuto.Stage0.VpVnp.beyond_two
#print axioms Refuto.Stage0.VpVnp.beyond_256
