import ComparatorChallenges.D_NonSoficGroup

/-!
# Stage 0 evidence: a finitely presented group that is not sofic

Small instances checked against the upstream definitions `normalizedHamming`,
`PermutationModel`, `GoodOn` and `Sofic`. This file imports the challenge
module, which holds those definitions and the statement of the main theorem
closed with `sorry`. It never uses that theorem, and it does not import the
module that proves it, so nothing here is derived from the upstream proof.

The reading is the paper's own text: "Ten Advances in Mathematics and
Theoretical Computer Science" (OpenAI, updated August 6, 2026,
https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 3 "Nonsofic groups
exist". Section 2 defines, for a nonempty finite set `Y` and `p, q ∈ Sym(Y)`,
`d_H(p, q) = |{z ∈ Y : p z ≠ q z}| / |Y|`, and a sofic approximation of a
countable group `H` as maps `p_n : H → Sym(Y_n)` with `p_n(1) = 1`,
`d_H(p_n(g h), p_n(g) p_n(h)) → 0` for all `g, h`, and `d_H(p_n(g), 1) → 1`
for `g ≠ 1`. Section 1 says the same in words: multiplication must hold at
almost every point, and every non-identity element must move almost every
point. Permutations act on the left there (`z ↦ p_n(s) z`), so `p_n(g) p_n(h)`
applies `p_n(h)` first, as `*` on `Equiv.Perm` does.

The paper has no `ε`. The reading used below for one finite stage is the
unpacking of those two limits: a model is good on a finite set `F` at `ε` when
products of elements of `F` are wrong on a fraction of points below `ε` and
non-identity elements of `F` move a fraction above `1 - ε`. The limits do not
say whether these inequalities are strict, so no instance sits at a boundary
value of `ε`. The paper calls a residually finite group sofic (Section 1,
proof overview), which is the source of the expectation that finite groups and
the integers are sofic. All expected values were worked out by hand from this
reading before being stated against the upstream definitions.

The main theorem says that a non-sofic group exists, so the error to look for
is a `Sofic` that is too strong. The positive instances in the last section
test that.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.NonSofic

open SoficGroups

/-! ## The normalized Hamming distance -/

/-- The normalized distance from the number of points where two permutations
of `Fin n` differ. -/
theorem hamming_of_count {n : ℕ} {p q : Equiv.Perm (Fin n)} {k : ℕ}
    (h : hammingDist (fun y => p y) (fun y => q y) = k) :
    normalizedHamming p q = (k : ℝ) / n := by
  simp [normalizedHamming, h]

/-- Two permutations that differ at every point are at distance one. -/
theorem hamming_of_forall_ne {n : ℕ} (hn : 0 < n) {p q : Equiv.Perm (Fin n)}
    (h : ∀ y, p y ≠ q y) : normalizedHamming p q = 1 := by
  have hc : hammingDist (fun y => p y) (fun y => q y) = n := by
    simp [hammingDist, Finset.filter_true_of_mem, h]
  rw [hamming_of_count hc]
  exact div_self (by exact_mod_cast hn.ne')

/-- A permutation differs from itself nowhere. -/
theorem hamming_self {n : ℕ} (p : Equiv.Perm (Fin n)) : normalizedHamming p p = 0 := by
  simp [normalizedHamming]

/-- On two points the transposition differs from the identity at both. -/
theorem hamming_one_swap_fin2 :
    normalizedHamming (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) = 1 := by
  rw [hamming_of_count (k := 2) (by decide)]
  norm_num

/-- On three points a transposition moves two of the three. -/
theorem hamming_swap_one_fin3 :
    normalizedHamming (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 2 / 3 := by
  rw [hamming_of_count (k := 2) (by decide)]
  norm_num

/-- `(0 1)(1 2)` and `(1 2)(0 1)` are the two different 3-cycles; they differ
at all three points. -/
theorem hamming_threeCycles :
    normalizedHamming (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))
      (Equiv.swap 1 2 * Equiv.swap 0 1) = 1 := by
  rw [hamming_of_count (k := 3) (by decide)]
  norm_num

/-! ## Models of the group with two elements -/

/-- The group with two elements. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- Its non-identity element. -/
def gen : Z2 := Multiplicative.ofAdd 1

theorem gen_ne_one : gen ≠ 1 := by decide

theorem gen_mul_gen : gen * gen = 1 := by decide

/-- `gen` acts on three points as the transposition `(0 1)`. -/
abbrev swapModel : PermutationModel Z2 where
  size := 3
  size_pos := by norm_num
  action g := if g = 1 then 1 else Equiv.swap 0 1
  map_one := by simp

/-- Everything acts as the identity on two points. -/
abbrev trivialModel : PermutationModel Z2 where
  size := 2
  size_pos := by norm_num
  action _ := 1
  map_one := rfl

/-- `gen` acts on three points as the 3-cycle `(0 1)(1 2)`. -/
abbrev cycleModel : PermutationModel Z2 where
  size := 3
  size_pos := by norm_num
  action g := if g = 1 then 1 else Equiv.swap 0 1 * Equiv.swap 1 2
  map_one := by simp

theorem swapModel_gen : swapModel.action gen = (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) :=
  if_neg (c := gen = 1) (t := (1 : Equiv.Perm (Fin 3))) gen_ne_one

theorem cycleModel_gen :
    cycleModel.action gen = (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) :=
  if_neg (c := gen = 1) (t := (1 : Equiv.Perm (Fin 3))) gen_ne_one

theorem swapModel_dist : normalizedHamming (swapModel.action gen) 1 = 2 / 3 := by
  rw [swapModel_gen]
  exact hamming_swap_one_fin3

/-- The transposition model is good at `ε = 1/2`: it is an exact action, and
`gen` moves `2/3 > 1 - 1/2` of the points. -/
theorem swapModel_goodOn_half : GoodOn swapModel {gen} (1 / 2) := by
  refine ⟨fun g hg h hh => ?_, fun g hg _ => ?_⟩
  · rw [Finset.mem_singleton] at hg hh
    subst hg; subst hh
    have h1 : swapModel.action (gen * gen) = swapModel.action gen * swapModel.action gen := by
      rw [gen_mul_gen, swapModel.map_one, swapModel_gen]
      decide
    rw [h1, hamming_self]
    norm_num
  · rw [Finset.mem_singleton] at hg
    subst hg
    rw [swapModel_dist]
    norm_num

/-- It is not good at `ε = 1/4`: `gen` would have to move more than `3/4` of
the points and moves `2/3`. -/
theorem swapModel_not_goodOn_quarter : ¬ GoodOn swapModel {gen} (1 / 4) := by
  intro h
  have := h.separated gen (Finset.mem_singleton_self _) gen_ne_one
  rw [swapModel_dist] at this
  norm_num at this

/-- The identity is exempt from the separation requirement: the trivial model
is good on `{1}`. -/
theorem trivialModel_goodOn_identity : GoodOn trivialModel {1} (1 / 2) := by
  refine ⟨fun g _ h _ => ?_, fun g hg hne => ?_⟩
  · have e : trivialModel.action g * trivialModel.action h = trivialModel.action (g * h) :=
      one_mul _
    rw [e, hamming_self]
    norm_num
  · rw [Finset.mem_singleton] at hg
    exact absurd hg hne

/-- The trivial model is not good on `{gen}`: `gen` moves no point. -/
theorem trivialModel_not_goodOn : ¬ GoodOn trivialModel {gen} (1 / 2) := by
  intro h
  have h1 : normalizedHamming (trivialModel.action gen) 1 = 0 := hamming_self _
  have h2 := h.separated gen (Finset.mem_singleton_self _) gen_ne_one
  rw [h1] at h2
  norm_num at h2

/-- Moving every point is not enough. In the 3-cycle model `gen` moves every
point, so the separation requirement holds, but `gen * gen = 1` acts as the
identity while the square of the 3-cycle moves every point: the model is not
good. -/
theorem cycleModel_not_goodOn :
    (∀ g ∈ ({gen} : Finset Z2), g ≠ 1 →
      1 - (1 / 2 : ℝ) < normalizedHamming (cycleModel.action g) 1) ∧
    ¬ GoodOn cycleModel {gen} (1 / 2) := by
  constructor
  · intro g hg _
    rw [Finset.mem_singleton] at hg
    subst hg
    have h1 : normalizedHamming (cycleModel.action gen) 1 = 1 := by
      rw [cycleModel_gen, hamming_of_count (n := 3) (k := 3) (by decide)]
      norm_num
    rw [h1]
    norm_num
  · intro h
    have h1 : normalizedHamming (cycleModel.action (gen * gen))
        (cycleModel.action gen * cycleModel.action gen) = 1 := by
      rw [gen_mul_gen, cycleModel.map_one, cycleModel_gen,
        hamming_of_count (n := 3) (k := 3) (by decide)]
      norm_num
    have h2 := h.multiplicative gen (Finset.mem_singleton_self _) gen
      (Finset.mem_singleton_self _)
    rw [h1] at h2
    norm_num at h2

/-! ## Models of the symmetric group on three letters -/

/-- The symmetric group on three letters acting on the three letters. -/
abbrev natS3 : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 3
  size_pos := by norm_num
  action g := g
  map_one := rfl

/-- The same with every element replaced by its inverse. This reverses
products, so it is not an action. -/
abbrev invS3 : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 3
  size_pos := by norm_num
  action g := g⁻¹
  map_one := inv_one

/-- The natural action is good at `ε = 1/2` on the whole group: products are
exact, and a non-identity permutation of three points moves at least two. -/
theorem natS3_goodOn_half : GoodOn natS3 Finset.univ (1 / 2) := by
  refine ⟨fun g _ h _ => ?_, fun g _ hne => ?_⟩
  · rw [show natS3.action (g * h) = natS3.action g * natS3.action h from rfl, hamming_self]
    norm_num
  · obtain ⟨k, hk, h2⟩ : ∃ k, hammingDist (fun y => g y)
        (fun y => (1 : Equiv.Perm (Fin 3)) y) = k ∧ 2 ≤ k :=
      ⟨_, rfl, by revert g; decide⟩
    have hd : normalizedHamming (natS3.action g) 1 = (k : ℝ) / 3 := by
      rw [hamming_of_count (n := 3) hk]
      norm_num
    have h2' : (2 : ℝ) ≤ k := by exact_mod_cast h2
    rw [hd]
    linarith

/-- The inverse model is not good: for `g = (0 1)` and `h = (1 2)` it sends
`g * h` to `h * g` and the product of the images is `g * h`; these are the two
3-cycles, which differ at every point. -/
theorem invS3_not_goodOn : ¬ GoodOn invS3 Finset.univ (1 / 2) := by
  intro h
  have h1 : normalizedHamming (invS3.action (Equiv.swap 0 1 * Equiv.swap 1 2))
      (invS3.action (Equiv.swap 0 1) * invS3.action (Equiv.swap 1 2)) = 1 := by
    rw [hamming_of_count (n := 3) (k := 3) (by decide)]
    norm_num
  have h2 := h.multiplicative (Equiv.swap 0 1) (Finset.mem_univ _)
    (Equiv.swap 1 2) (Finset.mem_univ _)
  rw [h1] at h2
  norm_num at h2

/-! ## Sofic groups -/

/-- A model that is an exact homomorphism and in which every non-identity
element of `F` moves every point is good on `F` at every positive `ε`. -/
theorem goodOn_of_hom_free {G : Type*} [Group G] (M : PermutationModel G)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε)
    (hmul : ∀ g h, M.action (g * h) = M.action g * M.action h)
    (hfree : ∀ g ∈ F, g ≠ 1 → ∀ y, M.action g y ≠ y) : GoodOn M F ε := by
  refine ⟨fun g _ h _ => ?_, fun g hg hne => ?_⟩
  · rw [hmul, hamming_self]
    linarith
  · rw [hamming_of_forall_ne M.size_pos (fun y => by simpa using hfree g hg hne y)]
    linarith

section Regular

variable (G : Type*) [Group G] [Fintype G]

/-- Left multiplication by `g` on a finite group whose elements are numbered. -/
noncomputable def regularPerm (g : G) : Equiv.Perm (Fin (Fintype.card G)) :=
  (Fintype.equivFin G).permCongr (Equiv.mulLeft g)

theorem regularPerm_apply (g : G) (y : Fin (Fintype.card G)) :
    regularPerm G g y = Fintype.equivFin G (g * (Fintype.equivFin G).symm y) :=
  rfl

theorem regularPerm_one : regularPerm G 1 = 1 := by
  ext y
  simp [regularPerm_apply]

theorem regularPerm_mul (g h : G) :
    regularPerm G (g * h) = regularPerm G g * regularPerm G h := by
  ext y
  simp [regularPerm_apply, mul_assoc]

theorem regularPerm_free (g : G) (hne : g ≠ 1) (y : Fin (Fintype.card G)) :
    regularPerm G g y ≠ y := by
  intro hy
  rw [regularPerm_apply] at hy
  have h1 := congrArg (Fintype.equivFin G).symm hy
  rw [Equiv.symm_apply_apply] at h1
  exact hne (mul_right_cancel (h1.trans (one_mul _).symm))

/-- A finite group acting on itself by left multiplication. -/
noncomputable abbrev regularModel : PermutationModel G where
  size := Fintype.card G
  size_pos := Fintype.card_pos
  action := regularPerm G
  map_one := regularPerm_one G

/-- Every finite group is sofic: left multiplication is an exact action in
which every non-identity element moves every point. -/
theorem sofic_of_fintype : Sofic G :=
  ⟨fun F _ hε _ => ⟨regularModel G, goodOn_of_hom_free _ F hε (regularPerm_mul G)
    (fun g _ hne y => regularPerm_free G g hne y)⟩⟩

end Regular

/-- The trivial group is sofic. -/
theorem sofic_unit : Sofic Unit := sofic_of_fintype Unit

/-- The group with two elements is sofic. -/
theorem sofic_zmod2 : Sofic Z2 := sofic_of_fintype Z2

/-- The symmetric group on three letters, a non-abelian group, is sofic. -/
theorem sofic_perm3 : Sofic (Equiv.Perm (Fin 3)) := sofic_of_fintype _

theorem addLeft_add {A : Type*} [AddGroup A] (a b : A) :
    Equiv.addLeft (a + b) = Equiv.addLeft a * Equiv.addLeft b := by
  ext x
  simp

/-- Rotation of `N + 1` points by `k` steps. -/
def rotation (N : ℕ) (k : ℤ) : Equiv.Perm (Fin (N + 1)) :=
  (Equiv.addLeft (k : ZMod (N + 1)) : Equiv.Perm (ZMod (N + 1)))

theorem rotation_zero (N : ℕ) : rotation N 0 = 1 := by
  have h : (Equiv.addLeft ((0 : ℤ) : ZMod (N + 1)) : Equiv.Perm (ZMod (N + 1))) = 1 := by
    ext x
    simp
  exact h

theorem rotation_add (N : ℕ) (k l : ℤ) :
    rotation N (k + l) = rotation N k * rotation N l := by
  have h := addLeft_add ((k : ℤ) : ZMod (N + 1)) ((l : ℤ) : ZMod (N + 1))
  rw [← Int.cast_add] at h
  exact h

theorem rotation_free (N : ℕ) (k : ℤ) (hk : k ≠ 0) (hkN : k.natAbs ≤ N)
    (y : Fin (N + 1)) : rotation N k y ≠ y := by
  intro hy
  let z : ZMod (N + 1) := y
  have h1 : ((k : ℤ) : ZMod (N + 1)) + z = z := hy
  have h0 : ((k : ℤ) : ZMod (N + 1)) = 0 :=
    add_right_cancel (h1.trans (zero_add _).symm)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h2 : k.natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp h0) (Nat.lt_succ_of_le hkN)
  exact hk (Int.natAbs_eq_zero.mp h2)

/-- The integers acting on `N + 1` points by rotation. -/
abbrev rotationModel (N : ℕ) : PermutationModel (Multiplicative ℤ) where
  size := N + 1
  size_pos := Nat.succ_pos N
  action k := rotation N (Multiplicative.toAdd k)
  map_one := rotation_zero N

/-- The infinite cyclic group is sofic: given finitely many integers, rotate a
cycle longer than all of them. -/
theorem sofic_int : Sofic (Multiplicative ℤ) := by
  refine ⟨fun F ε hε _ => ?_⟩
  refine ⟨rotationModel (F.sup fun k => (Multiplicative.toAdd k).natAbs),
    goodOn_of_hom_free _ F hε (fun g h => rotation_add _ _ _) ?_⟩
  intro g hg hne y
  refine rotation_free _ _ (fun h0 => hne (Multiplicative.toAdd.injective h0)) ?_ y
  exact Finset.le_sup (f := fun k => (Multiplicative.toAdd k).natAbs) hg

/-- The shape of the main theorem with `¬ Sofic` replaced by `Sofic`: an
infinite finitely presented group that is sofic. -/
theorem finitelyPresented_sofic_int :
    Group.IsFinitelyPresented (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      Sofic (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, sofic_int⟩

end Refuto.Stage0.NonSofic

#print axioms Refuto.Stage0.NonSofic.hamming_self
#print axioms Refuto.Stage0.NonSofic.hamming_one_swap_fin2
#print axioms Refuto.Stage0.NonSofic.hamming_swap_one_fin3
#print axioms Refuto.Stage0.NonSofic.hamming_threeCycles
#print axioms Refuto.Stage0.NonSofic.swapModel_goodOn_half
#print axioms Refuto.Stage0.NonSofic.swapModel_not_goodOn_quarter
#print axioms Refuto.Stage0.NonSofic.trivialModel_goodOn_identity
#print axioms Refuto.Stage0.NonSofic.trivialModel_not_goodOn
#print axioms Refuto.Stage0.NonSofic.cycleModel_not_goodOn
#print axioms Refuto.Stage0.NonSofic.natS3_goodOn_half
#print axioms Refuto.Stage0.NonSofic.invS3_not_goodOn
#print axioms Refuto.Stage0.NonSofic.sofic_unit
#print axioms Refuto.Stage0.NonSofic.sofic_zmod2
#print axioms Refuto.Stage0.NonSofic.sofic_perm3
#print axioms Refuto.Stage0.NonSofic.sofic_int
#print axioms Refuto.Stage0.NonSofic.finitelyPresented_sofic_int
