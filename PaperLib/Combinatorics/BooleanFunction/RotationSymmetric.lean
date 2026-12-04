module

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.Field.ZMod

/-!
# Rotation-Symmetric Boolean Functions, Word Necklaces, and Fiber Sensitivity

This module develops cyclic word rotations via `DomAddAct (ZMod n)`, word necklaces, Burnside's
lemma and prime-length necklace counting, rotation-symmetric Boolean functions and quotient lifting,
fiber sensitivity, and monomial orbit sums:

1. **Cyclic word rotation and `DomAddAct` action**: `BooleanFunction.rotateWord` shifts words
   $x : \mathrm{ZMod}\, n \to \alpha$ via $(\sigma_k x)_r = x_{r - k}$, matching the additive
   domain action of $(\mathrm{ZMod}\, n)^{\mathrm{daa}}$ (`BooleanFunction.rotateWord_eq_vadd`,
   `BooleanFunction.vadd_domAddAct_eq_rotateWord`), preserving finite Boolean supports and Hamming
   distances (`BooleanFunction.card_boolSupport_rotateWord`,
   `BooleanFunction.hammingDist_rotateWord`), and intertwining coordinate flips
   (`BooleanFunction.rotateWord_flipCoord`).
2. **Word necklaces, binary necklaces, and prime-length orbit counting**:
   `BooleanFunction.WordNecklace` and `BooleanFunction.BinaryNecklace` as
   `AddAction.orbitRel.Quotient` quotients with canonical projection `BooleanFunction.necklaceMk`,
   descended Hamming weight `BooleanFunction.necklaceWeight`, orbit-stabilizer identity
   (`BooleanFunction.card_orbit_mul_card_stabilizer_eq`), fixed-point counting for prime length
   (`BooleanFunction.card_fixedBy_domAddAct_prime`,
   `BooleanFunction.stabilizer_domAddAct_eq_bot_of_prime`), and the prime necklace count
   `BooleanFunction.card_binaryNecklace_prime` ($|\mathcal{N}_p| = (2^p + 2p - 2)/p$).
3. **Rotation-symmetric functions, quotient lifting, and fiber sensitivity**:
   `BooleanFunction.IsRotationSymmetric`, quotient descent
   `BooleanFunction.IsRotationSymmetric.lift`, well-defined necklace sensitivity
   `BooleanFunction.IsRotationSymmetric.necklaceSensitivity`, and output-fiber sensitivity
   `BooleanFunction.fiberSensitivity` with
   `BooleanFunction.booleanSensitivity_eq_max_fiberSensitivity`.
4. **Monomial evaluation, cyclic index shifts, and monomial RSBFs**:
   `BooleanFunction.monomialEval`, `BooleanFunction.finsetShift`, `BooleanFunction.monomialOrbit`,
   and the $\mathbb{F}_2$ orbit-sum rotation-symmetric Boolean function
   `BooleanFunction.monomialRSBF` (`BooleanFunction.isRotationSymmetric_monomialRSBF`).
5. **Concrete witnesses**: parity rotation symmetry (`BooleanFunction.isRotationSymmetric_parity`),
   coordinate-projection asymmetry (`BooleanFunction.not_isRotationSymmetric_coord_fin_two`),
   explicit $p = 3$ necklace count (`BooleanFunction.card_binaryNecklace_three`), and
   fiber-sensitivity separation (`BooleanFunction.exists_fiberSensitivity_ne_fin_two`).

## Main declarations

- `BooleanFunction.rotateWord`, `BooleanFunction.rotateWord_eq_vadd`,
  `BooleanFunction.vadd_domAddAct_eq_rotateWord`, `BooleanFunction.rotateWord_flipCoord`,
  `BooleanFunction.card_boolSupport_rotateWord`, `BooleanFunction.hammingDist_rotateWord`,
  `BooleanFunction.forall_rotateWord_eq_self_iff`: cyclic word rotation and its action, flip,
  support, and distance properties.
- `BooleanFunction.WordNecklace`, `BooleanFunction.BinaryNecklace`, `BooleanFunction.necklaceMk`,
  `BooleanFunction.necklaceWeight`, `BooleanFunction.card_orbit_mul_card_stabilizer_eq`,
  `BooleanFunction.card_fixedBy_domAddAct_prime`,
  `BooleanFunction.stabilizer_domAddAct_eq_bot_of_prime`,
  `BooleanFunction.card_binaryNecklace_prime_mul`, `BooleanFunction.card_binaryNecklace_prime`:
  word necklaces, binary necklaces, weight descent, and prime-length Burnside counting.
- `BooleanFunction.IsRotationSymmetric`, `BooleanFunction.IsRotationSymmetric.lift`,
  `BooleanFunction.IsRotationSymmetric.necklaceSensitivity`, `BooleanFunction.fiberSensitivity`,
  `BooleanFunction.booleanSensitivity_eq_max_fiberSensitivity`: rotation-symmetric functions,
  quotient lifting, and fiber sensitivity decomposition.
- `BooleanFunction.monomialEval`, `BooleanFunction.finsetShift`, `BooleanFunction.monomialOrbit`,
  `BooleanFunction.monomialRSBF`, `BooleanFunction.isRotationSymmetric_monomialRSBF`: cyclic
  monomial orbits and basic rotation-symmetric Boolean functions.
- `BooleanFunction.isRotationSymmetric_parity`,
  `BooleanFunction.not_isRotationSymmetric_coord_fin_two`,
  `BooleanFunction.card_binaryNecklace_three`, `BooleanFunction.exists_fiberSensitivity_ne_fin_two`:
  concrete positive and negative witnesses.
-/

@[expose] public section

namespace BooleanFunction

/-! ### Cyclic Word Rotation and `DomAddAct` Action -/

section RotateWord

variable {n : ℕ} {α : Type*}

/-- Cyclic shift of a word $x : \mathrm{ZMod}\, n \to \alpha$ by $k \in \mathrm{ZMod}\, n$,
defined coordinatewise by $(\sigma_k x)(r) := x(r - k)$. -/
def rotateWord (k : ZMod n) (x : ZMod n → α) : ZMod n → α := fun r ↦ x (r - k)

/-- Definitional unfolding of `BooleanFunction.rotateWord`. -/
lemma rotateWord_def (k : ZMod n) (x : ZMod n → α) :
    rotateWord k x = fun r ↦ x (r - k) := rfl

/-- Coordinatewise evaluation of `BooleanFunction.rotateWord`. -/
@[simp, grind =] lemma rotateWord_apply (k : ZMod n) (x : ZMod n → α) (r : ZMod n) :
    rotateWord k x r = x (r - k) := rfl

/-- Shifting by $0 \in \mathrm{ZMod}\, n$ leaves every word unchanged. -/
@[simp, grind =] lemma rotateWord_zero (x : ZMod n → α) :
    rotateWord (0 : ZMod n) x = x := by ext r; simp

/-- Composing cyclic shifts adds the shift amounts: $\sigma_{k_1}(\sigma_{k_2}(x)) =
\sigma_{k_1 + k_2}(x)$. -/
@[simp] lemma rotateWord_add (k₁ k₂ : ZMod n) (x : ZMod n → α) :
    rotateWord k₁ (rotateWord k₂ x) = rotateWord (k₁ + k₂) x := by ext r; simp [sub_sub]

/-- Rotating by $-k$ cancels a rotation by $k$. -/
@[simp high] lemma rotateWord_neg_rotateWord (k : ZMod n) (x : ZMod n → α) :
    rotateWord (-k) (rotateWord k x) = x := by
  rw [rotateWord_add, neg_add_cancel, rotateWord_zero]

/-- Rotating by $k$ cancels a rotation by $-k$. -/
@[simp high] lemma rotateWord_rotateWord_neg (k : ZMod n) (x : ZMod n → α) :
    rotateWord k (rotateWord (-k) x) = x := by
  rw [rotateWord_add, add_neg_cancel, rotateWord_zero]

/-- For each shift $k \in \mathrm{ZMod}\, n$, `BooleanFunction.rotateWord k` is injective. -/
lemma rotateWord_injective (k : ZMod n) : Function.Injective (rotateWord k (α := α)) :=
  fun _ _ h ↦ by simpa using congrArg (rotateWord (-k)) h

/-- Equality of rotated words with a common shift reduces to equality of the words. -/
@[simp] lemma rotateWord_inj (k : ZMod n) {x y : ZMod n → α} :
    rotateWord k x = rotateWord k y ↔ x = y :=
  (rotateWord_injective k).eq_iff

/-- Characterization of `rotateWord k x = y` by shifting `y` by `-k`. -/
lemma rotateWord_eq_iff (k : ZMod n) {x y : ZMod n → α} :
    rotateWord k x = y ↔ x = rotateWord (-k) y :=
  ⟨fun h ↦ by rw [← h, rotateWord_neg_rotateWord], fun h ↦ by rw [h, rotateWord_rotateWord_neg]⟩

/-- Expresses `BooleanFunction.rotateWord` via the `DomAddAct` action of `(ZMod n)ᵈᵃᵃ` on
`ZMod n → α`. -/
lemma rotateWord_eq_vadd (k : ZMod n) (x : ZMod n → α) :
    rotateWord k x = (-DomAddAct.mk k) +ᵥ x := by
  ext r; simp [DomAddAct.vadd_apply, vadd_eq_add, neg_add_eq_sub]

/-- Expresses the `DomAddAct` action of `g : (ZMod n)ᵈᵃᵃ` on `ZMod n → α` via
`BooleanFunction.rotateWord`. -/
lemma vadd_domAddAct_eq_rotateWord (g : (ZMod n)ᵈᵃᵃ) (x : ZMod n → α) :
    g +ᵥ x = rotateWord (-DomAddAct.mk.symm g) x := by
  ext r; simp [DomAddAct.vadd_apply, vadd_eq_add, add_comm]

/-- Cyclic rotation intertwines single-coordinate flips by shifting the flipped index:
$\sigma_k(x^{\oplus i}) = (\sigma_k x)^{\oplus (i + k)}$. -/
lemma rotateWord_flipCoord (k i : ZMod n) (x : ZMod n → Bool) :
    rotateWord k (flipCoord i x) = flipCoord (i + k) (rotateWord k x) := by
  ext r
  rw [rotateWord_apply, flipCoord_apply, flipCoord_apply, rotateWord_apply]
  by_cases h : r - k = i
  · have hr : r = i + k := eq_add_of_sub_eq h
    simp [hr]
  · have hr : r ≠ i + k := fun heq ↦ h (sub_eq_of_eq_add heq)
    simp [h, hr]

/-- The finite Boolean support of `rotateWord k x` is `(boolSupport x).image (· + k)`. -/
lemma boolSupport_rotateWord [NeZero n] (k : ZMod n) (x : ZMod n → Bool) :
    boolSupport (rotateWord k x) = (boolSupport x).image (· + k) := by
  ext r
  rw [mem_boolSupport_iff, rotateWord_apply, Finset.mem_image]
  exact ⟨fun hr ↦ ⟨r - k, mem_boolSupport_iff.mpr hr, sub_add_cancel r k⟩,
    fun ⟨a, ha, hr⟩ ↦ hr ▸ by simpa [add_sub_cancel_right] using mem_boolSupport_iff.mp ha⟩

/-- Cyclic rotation preserves the cardinality of `BooleanFunction.boolSupport`. -/
@[simp, grind =] lemma card_boolSupport_rotateWord [NeZero n] (k : ZMod n) (x : ZMod n → Bool) :
    (boolSupport (rotateWord k x)).card = (boolSupport x).card := by
  rw [boolSupport_rotateWord, Finset.card_image_of_injective _ (add_left_injective k)]

/-- Cyclic rotation is an isometry for `hammingDist` on `ZMod n → α`. -/
@[simp, grind =] lemma hammingDist_rotateWord [NeZero n] [DecidableEq α]
    (k : ZMod n) (x y : ZMod n → α) :
    hammingDist (rotateWord k x) (rotateWord k y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_equiv (Equiv.subRight k) fun r ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Equiv.subRight_apply]
  rfl

/-- Every constant word is invariant under `BooleanFunction.rotateWord`. -/
@[simp] lemma rotateWord_const (k : ZMod n) (a : α) :
    rotateWord k (fun _ : ZMod n ↦ a) = fun _ ↦ a := rfl

/-- A word on $\mathrm{ZMod}\, n$ is invariant under all cyclic shifts if and only if it is
constant. -/
lemma forall_rotateWord_eq_self_iff {x : ZMod n → α} :
    (∀ k : ZMod n, rotateWord k x = x) ↔ ∃ a : α, x = fun _ ↦ a := by
  refine ⟨fun h ↦ ⟨x 0, funext fun r ↦ ?_⟩, fun ⟨a, ha⟩ k ↦ ha ▸ rotateWord_const k a⟩
  simpa using (congrFun (h r) r).symm

/-- Decidable equality on `(ZMod n)ᵈᵃᵃ` transported from `ZMod n`. -/
instance instDecidableEqDomAddActZMod : DecidableEq (ZMod n)ᵈᵃᵃ :=
  DomAddAct.mk.symm.injective.decidableEq

/-- `Fintype` instance on `(ZMod n)ᵈᵃᵃ` when `[NeZero n]`. -/
instance instFintypeDomAddActZMod [NeZero n] : Fintype (ZMod n)ᵈᵃᵃ :=
  Fintype.ofEquiv (ZMod n) DomAddAct.mk

/-- Cardinality of `(ZMod n)ᵈᵃᵃ` equals $n$ when `[NeZero n]`. -/
lemma card_domAddAct_zmod (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ᵈᵃᵃ = n := by
  rw [Fintype.card_congr DomAddAct.mk.symm, ZMod.card]

/-- Decidable membership in `AddAction.stabilizer (ZMod n)ᵈᵃᵃ x`. -/
instance instDecidablePredMemStabilizerDomAddAct [NeZero n] [DecidableEq α] (x : ZMod n → α) :
    DecidablePred (· ∈ AddAction.stabilizer (ZMod n)ᵈᵃᵃ x) :=
  fun g ↦ decidable_of_iff (g +ᵥ x = x) AddAction.mem_stabilizer_iff.symm

/-- Decidable membership in `AddAction.orbit (ZMod n)ᵈᵃᵃ x`. -/
instance instDecidablePredMemOrbitDomAddAct [NeZero n] [DecidableEq α] (x : ZMod n → α) :
    DecidablePred (· ∈ AddAction.orbit (ZMod n)ᵈᵃᵃ x) :=
  fun y ↦ decidable_of_iff (∃ g : (ZMod n)ᵈᵃᵃ, g +ᵥ x = y) AddAction.mem_orbit_iff.symm

/-- Decidable orbit equivalence relation on `ZMod n → α` under `(ZMod n)ᵈᵃᵃ`. -/
instance instDecidableRelOrbitRelWord [NeZero n] [DecidableEq α] :
    DecidableRel (AddAction.orbitRel (ZMod n)ᵈᵃᵃ (ZMod n → α)).r :=
  fun x y ↦ decidable_of_iff (∃ g : (ZMod n)ᵈᵃᵃ, g +ᵥ y = x)
    ((AddAction.orbitRel_apply (G := (ZMod n)ᵈᵃᵃ)).trans AddAction.mem_orbit_iff).symm

/-- Characterization of membership in `AddAction.stabilizer (ZMod n)ᵈᵃᵃ x` via
`BooleanFunction.rotateWord`. -/
lemma mem_stabilizer_domAddAct_iff (g : (ZMod n)ᵈᵃᵃ) (x : ZMod n → α) :
    g ∈ AddAction.stabilizer (ZMod n)ᵈᵃᵃ x ↔ rotateWord (-DomAddAct.mk.symm g) x = x := by
  rw [AddAction.mem_stabilizer_iff, vadd_domAddAct_eq_rotateWord]

/-- The stabilizer of any word $x : \mathrm{ZMod}\, n \to \alpha$ under `(ZMod n)ᵈᵃᵃ` has
positive cardinality. -/
lemma card_stabilizer_domAddAct_pos [NeZero n] [DecidableEq α] (x : ZMod n → α) :
    0 < Fintype.card (AddAction.stabilizer (ZMod n)ᵈᵃᵃ x) :=
  Fintype.card_pos_iff.mpr ⟨0, (AddAction.stabilizer (ZMod n)ᵈᵃᵃ x).zero_mem⟩

/-- The cardinality of `AddAction.stabilizer (ZMod n)ᵈᵃᵃ x` equals the number of shifts
$k \in \mathrm{ZMod}\, n$ fixing $x$. -/
lemma card_stabilizer_domAddAct_eq_card_filter [NeZero n] [DecidableEq α] (x : ZMod n → α) :
    Fintype.card (AddAction.stabilizer (ZMod n)ᵈᵃᵃ x) =
      (Finset.univ.filter (fun k : ZMod n ↦ rotateWord k x = x)).card := by
  have e : AddAction.stabilizer (ZMod n)ᵈᵃᵃ x ≃ {k : ZMod n // rotateWord k x = x} :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨-DomAddAct.mk.symm g, (mem_stabilizer_domAddAct_iff g x).mp hg⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨-DomAddAct.mk k, by
        rw [mem_stabilizer_domAddAct_iff]; simpa using hk⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext1; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext1; simp }
  rw [Fintype.card_congr e, Fintype.card_subtype]

end RotateWord

/-! ### Word Necklaces, Binary Necklaces, and Prime-Length Orbit Counting -/

section Necklaces

variable {n : ℕ} {α : Type*}

/-- Cyclic word necklaces of length $n$ over an alphabet $\alpha$, realized as the orbit quotient
of $\mathrm{ZMod}\, n \to \alpha$ under `(ZMod n)ᵈᵃᵃ`. -/
abbrev WordNecklace (n : ℕ) (α : Type*) : Type _ :=
  AddAction.orbitRel.Quotient (ZMod n)ᵈᵃᵃ (ZMod n → α)

/-- Binary cyclic necklaces of length $n$, realized as `BooleanFunction.WordNecklace n Bool`. -/
abbrev BinaryNecklace (n : ℕ) : Type := WordNecklace n Bool

/-- Canonical projection sending $x : \mathrm{ZMod}\, n \to \alpha$ to its cyclic necklace class
in `BooleanFunction.WordNecklace n α`. -/
def necklaceMk (x : ZMod n → α) : WordNecklace n α := Quotient.mk'' x

/-- Definitional unfolding of `BooleanFunction.necklaceMk`. -/
lemma necklaceMk_def (x : ZMod n → α) : necklaceMk x = Quotient.mk'' x := rfl

/-- Two words represent the same necklace if and only if one is a cyclic rotation of the other. -/
@[simp, grind =] lemma necklaceMk_eq_iff {x y : ZMod n → α} :
    necklaceMk x = necklaceMk y ↔ ∃ k : ZMod n, rotateWord k x = y := by
  change Quotient.mk'' x = Quotient.mk'' y ↔ _
  rw [Quotient.eq'', AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨DomAddAct.mk.symm g, ?_⟩
    have h1 : (-g) +ᵥ x = y := by rw [← h, neg_vadd_vadd]
    rw [vadd_domAddAct_eq_rotateWord] at h1
    simpa using h1
  · rintro ⟨k, rfl⟩
    refine ⟨DomAddAct.mk k, ?_⟩
    rw [vadd_domAddAct_eq_rotateWord, rotateWord_eq_iff]
    simp

/-- Rotating a word does not change its necklace class. -/
@[simp] lemma necklaceMk_rotateWord (k : ZMod n) (x : ZMod n → α) :
    necklaceMk (rotateWord k x) = necklaceMk x :=
  necklaceMk_eq_iff.mpr ⟨-k, rotateWord_neg_rotateWord k x⟩

/-- The canonical projection `BooleanFunction.necklaceMk` onto `BooleanFunction.WordNecklace n α`
is surjective. -/
lemma necklaceMk_surjective : Function.Surjective (necklaceMk (n := n) (α := α)) :=
  Quotient.mk''_surjective

/-- Hamming weight $|S(x)|$ descended from words $x : \mathrm{ZMod}\, n \to \mathrm{Bool}$ to
binary necklaces `BooleanFunction.BinaryNecklace n`. -/
def necklaceWeight [NeZero n] (q : BinaryNecklace n) : ℕ :=
  Quotient.liftOn' q (fun x ↦ (boolSupport x).card) fun _ y ⟨g, hg⟩ ↦ by
    dsimp only at hg
    rw [← hg, vadd_domAddAct_eq_rotateWord, card_boolSupport_rotateWord]

/-- Definitional unfolding of `BooleanFunction.necklaceWeight`. -/
lemma necklaceWeight_def [NeZero n] (q : BinaryNecklace n) :
    necklaceWeight q = Quotient.liftOn' q (fun x ↦ (boolSupport x).card) (fun _ y ⟨g, hg⟩ ↦ by
      dsimp only at hg
      rw [← hg, vadd_domAddAct_eq_rotateWord, card_boolSupport_rotateWord]) := rfl

/-- Evaluating `BooleanFunction.necklaceWeight` on `necklaceMk x` yields `(boolSupport x).card`. -/
@[simp, grind =] lemma necklaceWeight_mk [NeZero n] (x : ZMod n → Bool) :
    necklaceWeight (necklaceMk x) = (boolSupport x).card := rfl

/-- The Hamming weight of any binary necklace of length $n$ is at most $n$. -/
lemma necklaceWeight_le [NeZero n] (q : BinaryNecklace n) : necklaceWeight q ≤ n := by
  induction q using Quotient.inductionOn' with
  | _ x =>
    change necklaceWeight (necklaceMk x) ≤ n
    rw [necklaceWeight_mk]
    simpa [ZMod.card] using Finset.card_le_univ (boolSupport x)

/-- A binary necklace has weight $0$ if and only if it is the all-`false` necklace. -/
lemma necklaceWeight_eq_zero_iff [NeZero n] {q : BinaryNecklace n} :
    necklaceWeight q = 0 ↔ q = necklaceMk (fun _ ↦ false) := by
  induction q using Quotient.inductionOn' with
  | _ x =>
    change necklaceWeight (necklaceMk x) = 0 ↔ necklaceMk x = necklaceMk (fun _ ↦ false)
    rw [necklaceWeight_mk, necklaceMk_eq_iff, Finset.card_eq_zero]
    refine ⟨fun hx ↦ ⟨0, by rw [rotateWord_zero, ← boolSupport_inj, hx, boolSupport_const_false]⟩,
      fun ⟨k, hk⟩ ↦ ?_⟩
    rw [rotateWord_eq_iff, rotateWord_const] at hk
    simp [hk]

/-- A binary necklace of length $n$ has weight $n$ if and only if it is the all-`true` necklace. -/
lemma necklaceWeight_eq_card_iff [NeZero n] {q : BinaryNecklace n} :
    necklaceWeight q = n ↔ q = necklaceMk (fun _ ↦ true) := by
  induction q using Quotient.inductionOn' with
  | _ x =>
    change necklaceWeight (necklaceMk x) = n ↔ necklaceMk x = necklaceMk (fun _ ↦ true)
    rw [necklaceWeight_mk, necklaceMk_eq_iff]
    refine ⟨fun hx ↦ ⟨0, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    · have huniv := Finset.eq_univ_of_card (boolSupport x) (by simpa [ZMod.card] using hx)
      rw [rotateWord_zero, ← boolSupport_inj, huniv, boolSupport_const_true]
    · rw [rotateWord_eq_iff, rotateWord_const] at hk
      simp [hk]

/-- Orbit-stabilizer cardinality identity for the cyclic shift action of `(ZMod n)ᵈᵃᵃ` on
`ZMod n → α`. -/
lemma card_orbit_mul_card_stabilizer_eq [NeZero n] [Fintype α] [DecidableEq α] (x : ZMod n → α) :
    Fintype.card (AddAction.orbit (ZMod n)ᵈᵃᵃ x) *
      Fintype.card (AddAction.stabilizer (ZMod n)ᵈᵃᵃ x) = n := by
  rw [AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup, card_domAddAct_zmod]

private lemma rotateWord_natCast_mul_eq_self {n : ℕ} {α : Type*} {k : ZMod n}
    {x : ZMod n → α} (hk : rotateWord k x = x) :
    ∀ m : ℕ, rotateWord ((m : ZMod n) * k) x = x
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((m : ZMod n) * k) k,
      ← rotateWord_add, rotateWord_natCast_mul_eq_self hk m, hk]

private lemma rotateWord_eq_self_imp_const {p : ℕ} [Fact p.Prime] {α : Type*}
    {k : ZMod p} (hk_ne : k ≠ 0) {x : ZMod p → α} (hk : rotateWord k x = x) :
    ∃ a : α, x = fun _ ↦ a := by
  refine ⟨x 0, funext fun r ↦ ?_⟩
  let m : ℕ := (r * k⁻¹).val
  have hmk : (m : ZMod p) * k = r := by
    change ((r * k⁻¹).val : ZMod p) * k = r
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk_ne, mul_one]
  have hfix := congrFun (rotateWord_natCast_mul_eq_self hk m) r
  rw [hmk, rotateWord_apply, sub_self] at hfix
  exact hfix.symm

/-- For prime $p$, every nonzero element $g \in (\mathrm{ZMod}\, p)^{\mathrm{daa}}$ fixes
precisely the $2$ constant binary words in $\mathrm{ZMod}\, p \to \mathrm{Bool}$. -/
theorem card_fixedBy_domAddAct_prime {p : ℕ} [Fact p.Prime] {g : (ZMod p)ᵈᵃᵃ} (hg : g ≠ 0) :
    Fintype.card (AddAction.fixedBy (ZMod p → Bool) g) = 2 := by
  have hk_ne : -DomAddAct.mk.symm g ≠ 0 := by
    intro h
    exact hg (DomAddAct.mk.symm.injective (by simpa using neg_eq_zero.mp h))
  have h_eq : ∀ x : ZMod p → Bool,
      x ∈ AddAction.fixedBy (ZMod p → Bool) g ↔ ∃ b : Bool, x = fun _ ↦ b := by
    intro x
    rw [AddAction.mem_fixedBy, vadd_domAddAct_eq_rotateWord]
    exact ⟨rotateWord_eq_self_imp_const hk_ne, fun ⟨b, hb⟩ ↦ hb ▸ rotateWord_const _ b⟩
  let e : AddAction.fixedBy (ZMod p → Bool) g ≃ Bool :=
    { toFun := fun x ↦ x.1 0
      invFun := fun b ↦ ⟨fun _ ↦ b, (h_eq _).mpr ⟨b, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨b, hb⟩ := (h_eq x).mp hx
        ext r; simp [hb]
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- For prime $p$, every non-constant binary word of length $p$ (i.e. with support cardinality
between $1$ and $p - 1$) has trivial stabilizer in $(\mathrm{ZMod}\, p)^{\mathrm{daa}}$. -/
theorem stabilizer_domAddAct_eq_bot_of_prime {p : ℕ} [Fact p.Prime] {x : ZMod p → Bool}
    (hlo : 1 ≤ (boolSupport x).card) (hhi : (boolSupport x).card ≤ p - 1) :
    AddAction.stabilizer (ZMod p)ᵈᵃᵃ x = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg_ne
  have hk_ne : -DomAddAct.mk.symm g ≠ 0 :=
    fun h ↦ hg_ne (DomAddAct.mk.symm.injective (by simpa using neg_eq_zero.mp h))
  obtain ⟨b, hb⟩ := rotateWord_eq_self_imp_const hk_ne ((mem_stabilizer_domAddAct_iff g x).mp hg)
  cases b
  · rw [hb, boolSupport_const_false, Finset.card_empty] at hlo; omega
  · have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    rw [hb, boolSupport_const_true, Finset.card_univ, ZMod.card] at hhi; omega

/-- Multiplicative Burnside identity for binary necklaces of prime length $p$:
$p \cdot |\mathcal{N}_p| = 2^p + 2p - 2$. -/
theorem card_binaryNecklace_prime_mul {p : ℕ} [Fact p.Prime] :
    p * Fintype.card (BinaryNecklace p) = 2 ^ p + 2 * p - 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hburn := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup
    (ZMod p)ᵈᵃᵃ (ZMod p → Bool)
  rw [card_domAddAct_zmod, mul_comm (Fintype.card (BinaryNecklace p)) p] at hburn
  rw [← hburn]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)ᵈᵃᵃ)
    (fun g ↦ Fintype.card (AddAction.fixedBy (ZMod p → Bool) g)) (Finset.mem_univ (0 : (ZMod p)ᵈᵃᵃ))
  have hzero : Fintype.card (AddAction.fixedBy (ZMod p → Bool) (0 : (ZMod p)ᵈᵃᵃ)) = 2 ^ p := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun x : ZMod p → Bool ↦ by simp),
      Fintype.card_fun, Fintype.card_bool, ZMod.card]
  have hrest : ∑ g ∈ Finset.univ.erase (0 : (ZMod p)ᵈᵃᵃ),
      Fintype.card (AddAction.fixedBy (ZMod p → Bool) g) = 2 * p - 2 := by
    have hconst : ∑ g ∈ Finset.univ.erase (0 : (ZMod p)ᵈᵃᵃ),
        Fintype.card (AddAction.fixedBy (ZMod p → Bool) g) =
        ∑ _g ∈ Finset.univ.erase (0 : (ZMod p)ᵈᵃᵃ), 2 :=
      Finset.sum_congr rfl fun g hg ↦ card_fixedBy_domAddAct_prime (Finset.mem_erase.mp hg).1
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_domAddAct_zmod, smul_eq_mul]
    omega
  rw [← hsplit, hzero, hrest]
  omega

/-- Exact closed formula for the number of binary necklaces of prime length $p$:
$|\mathcal{N}_p| = (2^p + 2p - 2) / p$. -/
theorem card_binaryNecklace_prime {p : ℕ} [Fact p.Prime] :
    Fintype.card (BinaryNecklace p) = (2 ^ p + 2 * p - 2) / p := by
  rw [← card_binaryNecklace_prime_mul, Nat.mul_div_right _ (Fact.out : p.Prime).pos]

end Necklaces

/-! ### Rotation-Symmetric Functions, Quotient Lifting, and Fiber Sensitivity -/

section RotationSymmetryAndSensitivity

/-- A function $f : (\mathrm{ZMod}\, n \to \mathrm{Bool}) \to \alpha$ is *rotation-symmetric* if it
is invariant under all cyclic shifts: $f(\sigma_k x) = f(x)$ for all $k \in \mathrm{ZMod}\, n$ and
$x : \mathrm{ZMod}\, n \to \mathrm{Bool}$. -/
def IsRotationSymmetric {n : ℕ} {α : Type*} (f : (ZMod n → Bool) → α) : Prop :=
  ∀ k x, f (rotateWord k x) = f x

/-- Definitional unfolding of `BooleanFunction.IsRotationSymmetric`. -/
lemma isRotationSymmetric_def {n : ℕ} {α : Type*} (f : (ZMod n → Bool) → α) :
    IsRotationSymmetric f = (∀ k x, f (rotateWord k x) = f x) := rfl

/-- Characterization of `BooleanFunction.IsRotationSymmetric` in terms of `rotateWord`. -/
lemma isRotationSymmetric_iff {n : ℕ} {α : Type*} {f : (ZMod n → Bool) → α} :
    IsRotationSymmetric f ↔ ∀ k x, f (rotateWord k x) = f x := Iff.rfl

private lemma isRotationSymmetric_of_nat_step {n : ℕ} {α : Type*} {f : (ZMod n → Bool) → α}
    (h1 : ∀ x, f (rotateWord 1 x) = f x) :
    ∀ m : ℕ, ∀ x, f (rotateWord (m : ZMod n) x) = f x
  | 0, x => by simp
  | m + 1, x => by
    rw [Nat.cast_add, Nat.cast_one, add_comm, ← rotateWord_add, h1,
      isRotationSymmetric_of_nat_step h1 m x]

/-- A function is rotation-symmetric if and only if it is invariant under unit cyclic rotation
`rotateWord 1`. -/
lemma isRotationSymmetric_iff_rotateWord_one {n : ℕ} {α : Type*} {f : (ZMod n → Bool) → α} :
    IsRotationSymmetric f ↔ ∀ x, f (rotateWord 1 x) = f x := by
  refine ⟨fun hf x ↦ hf 1 x, fun h1 k x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective k
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · simpa using isRotationSymmetric_of_nat_step h1 m x
  · have hstep := isRotationSymmetric_of_nat_step h1 m (rotateWord (-(m : ZMod n)) x)
    rw [rotateWord_add, add_neg_cancel, rotateWord_zero] at hstep
    simpa using hstep.symm

/-- Every rotation-symmetric function $f : (\mathrm{ZMod}\, n \to \mathrm{Bool}) \to \alpha$
descends uniquely to a map on binary necklaces `BooleanFunction.BinaryNecklace n → α`. -/
def IsRotationSymmetric.lift {n : ℕ} {α : Type*} {f : (ZMod n → Bool) → α}
    (hf : IsRotationSymmetric f) (q : BinaryNecklace n) : α :=
  Quotient.liftOn' q f fun _ y ⟨g, hg⟩ ↦ by
    dsimp only at hg
    rw [← hg, vadd_domAddAct_eq_rotateWord]
    exact hf (-DomAddAct.mk.symm g) y

/-- Evaluating `hf.lift` on a representative `necklaceMk x` recovers `f x`. -/
@[simp, grind =] lemma IsRotationSymmetric.lift_mk {n : ℕ} {α : Type*} {f : (ZMod n → Bool) → α}
    (hf : IsRotationSymmetric f) (x : ZMod n → Bool) :
    hf.lift (necklaceMk x) = f x := rfl

/-- Precomposing any map on `BinaryNecklace n` with `necklaceMk` yields a rotation-symmetric
function. -/
lemma isRotationSymmetric_comp_necklaceMk {n : ℕ} {α : Type*} (g : BinaryNecklace n → α) :
    IsRotationSymmetric (g ∘ necklaceMk) := by intro k x; simp

/-- Pointwise sensitivity of a rotation-symmetric function is invariant under cyclic word
rotations. -/
lemma IsRotationSymmetric.pointwiseSensitivity_rotateWord {n : ℕ} [NeZero n] {α : Type*}
    [DecidableEq α] {f : (ZMod n → Bool) → α} (hf : IsRotationSymmetric f) (k : ZMod n)
    (x : ZMod n → Bool) :
    pointwiseSensitivity f (rotateWord k x) = pointwiseSensitivity f x := by
  rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
  refine Finset.card_bij (fun i _ ↦ i - k) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun j hj ↦ ?_)
  · rw [mem_sensitiveCoords_iff] at hi ⊢
    have hflip : flipCoord i (rotateWord k x) = rotateWord k (flipCoord (i - k) x) := by
      rw [rotateWord_flipCoord, sub_add_cancel]
    rwa [hf k x, hflip, hf k (flipCoord (i - k) x)] at hi
  · rw [mem_sensitiveCoords_iff] at hj
    refine ⟨j + k, ?_, add_sub_cancel_right j k⟩
    rw [mem_sensitiveCoords_iff, hf k x, ← rotateWord_flipCoord, hf k (flipCoord j x)]
    exact hj

/-- Pointwise sensitivity of a rotation-symmetric function $f$ descended to binary necklaces
`BooleanFunction.BinaryNecklace n`. -/
def IsRotationSymmetric.necklaceSensitivity {n : ℕ} [NeZero n] {α : Type*} [DecidableEq α]
    {f : (ZMod n → Bool) → α} (hf : IsRotationSymmetric f) (q : BinaryNecklace n) : ℕ :=
  Quotient.liftOn' q (pointwiseSensitivity f) fun _ y ⟨g, hg⟩ ↦ by
    dsimp only at hg
    rw [← hg, vadd_domAddAct_eq_rotateWord]
    exact hf.pointwiseSensitivity_rotateWord (-DomAddAct.mk.symm g) y

/-- Evaluating `hf.necklaceSensitivity` on `necklaceMk x` recovers `pointwiseSensitivity f x`. -/
@[simp, grind =] lemma IsRotationSymmetric.necklaceSensitivity_mk {n : ℕ} [NeZero n] {α : Type*}
    [DecidableEq α] {f : (ZMod n → Bool) → α} (hf : IsRotationSymmetric f) (x : ZMod n → Bool) :
    hf.necklaceSensitivity (necklaceMk x) = pointwiseSensitivity f x := rfl

section FiberSensitivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [DecidableEq β]

/-- The $b$-fiber sensitivity $s_b(f) := \max_{f(x) = b} s(f, x)$ of $f : (\iota \to
\mathrm{Bool}) \to \beta$, defaulting to $0$ when the fiber $f^{-1}(b)$ is empty. -/
def fiberSensitivity (f : (ι → Bool) → β) (b : β) : ℕ :=
  (Finset.univ.filter fun x ↦ f x = b).sup (pointwiseSensitivity f)

/-- Definitional unfolding of `BooleanFunction.fiberSensitivity`. -/
lemma fiberSensitivity_def (f : (ι → Bool) → β) (b : β) :
    fiberSensitivity f b = (Finset.univ.filter fun x ↦ f x = b).sup (pointwiseSensitivity f) :=
  rfl

/-- At every input $x : \iota \to \mathrm{Bool}$, the pointwise sensitivity $s(f, x)$ is bounded
above by the fiber sensitivity $s_{f(x)}(f)$. -/
lemma pointwiseSensitivity_le_fiberSensitivity (f : (ι → Bool) → β) (x : ι → Bool) :
    pointwiseSensitivity f x ≤ fiberSensitivity f (f x) :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)

/-- Every fiber sensitivity $s_b(f)$ is bounded above by the global Boolean sensitivity $s(f)$. -/
lemma fiberSensitivity_le_booleanSensitivity (f : (ι → Bool) → β) (b : β) :
    fiberSensitivity f b ≤ booleanSensitivity f :=
  Finset.sup_le fun x _ ↦ pointwiseSensitivity_le_booleanSensitivity f x

/-- Whenever the fiber $f^{-1}(b)$ is nonempty, some input $x$ with $f(x) = b$ attains
`BooleanFunction.fiberSensitivity f b`. -/
theorem exists_eq_and_pointwiseSensitivity_eq_fiberSensitivity (f : (ι → Bool) → β) (b : β)
    (hb : ∃ x : ι → Bool, f x = b) :
    ∃ x : ι → Bool, f x = b ∧ pointwiseSensitivity f x = fiberSensitivity f b := by
  obtain ⟨x₀, hx₀⟩ := hb
  have hne : (Finset.univ.filter fun x : ι → Bool ↦ f x = b).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup _ hne (pointwiseSensitivity f)
  exact ⟨x, (Finset.mem_filter.mp hx).2, hsup.symm⟩

/-- Global Boolean sensitivity expressed as the supremum of fiber sensitivities over a finite
codomain $\beta$. -/
theorem booleanSensitivity_eq_sup_fiberSensitivity [Fintype β] (f : (ι → Bool) → β) :
    booleanSensitivity f = Finset.univ.sup (fiberSensitivity f) := by
  refine le_antisymm ?_ (Finset.sup_le fun b _ ↦ fiberSensitivity_le_booleanSensitivity f b)
  obtain ⟨x, hx⟩ := exists_pointwiseSensitivity_eq_booleanSensitivity f
  rw [← hx]
  exact le_trans (pointwiseSensitivity_le_fiberSensitivity f x)
    (Finset.le_sup (Finset.mem_univ (f x)))

/-- For Boolean-valued functions $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$, global
sensitivity equals $\max(s_{\mathrm{false}}(f), s_{\mathrm{true}}(f))$. -/
theorem booleanSensitivity_eq_max_fiberSensitivity (f : (ι → Bool) → Bool) :
    booleanSensitivity f = max (fiberSensitivity f false) (fiberSensitivity f true) := by
  refine le_antisymm ?_ (max_le (fiberSensitivity_le_booleanSensitivity f false)
    (fiberSensitivity_le_booleanSensitivity f true))
  obtain ⟨x, hx⟩ := exists_pointwiseSensitivity_eq_booleanSensitivity f
  rw [← hx]
  cases hfx : f x
  · exact le_trans (by rw [← hfx]; exact pointwiseSensitivity_le_fiberSensitivity f x)
      (le_max_left _ _)
  · exact le_trans (by rw [← hfx]; exact pointwiseSensitivity_le_fiberSensitivity f x)
      (le_max_right _ _)

end FiberSensitivity

end RotationSymmetryAndSensitivity

/-! ### Monomial Evaluation, Cyclic Index Shifts, and Monomial RSBFs -/

section MonomialOrbits

variable {n : ℕ}

/-- Boolean evaluation of the positive monomial $\prod_{a \in A} x_a$ on $x : \mathrm{ZMod}\, n
\to \mathrm{Bool}$, returning `true` if and only if $x_a = \mathrm{true}$ for all $a \in A$. -/
def monomialEval (A : Finset (ZMod n)) (x : ZMod n → Bool) : Bool :=
  decide (∀ a ∈ A, x a = true)

/-- Definitional unfolding of `BooleanFunction.monomialEval`. -/
lemma monomialEval_def (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    monomialEval A x = decide (∀ a ∈ A, x a = true) := rfl

/-- `BooleanFunction.monomialEval A x` is `true` if and only if $x_a = \mathrm{true}$ for every
$a \in A$. -/
@[simp, grind =] lemma monomialEval_eq_true_iff {A : Finset (ZMod n)} {x : ZMod n → Bool} :
    monomialEval A x = true ↔ ∀ a ∈ A, x a = true := decide_eq_true_iff

/-- `BooleanFunction.monomialEval A x` is `false` if and only if $x_a = \mathrm{false}$ for some
$a \in A$. -/
@[simp, grind =] lemma monomialEval_eq_false_iff {A : Finset (ZMod n)} {x : ZMod n → Bool} :
    monomialEval A x = false ↔ ∃ a ∈ A, x a = false := by
  rw [monomialEval_def, decide_eq_false_iff_not]; push Not; simp

/-- The empty monomial evaluates to `true` on every input. -/
@[simp] lemma monomialEval_empty (x : ZMod n → Bool) :
    monomialEval (∅ : Finset (ZMod n)) x = true := by simp

/-- Every monomial evaluates to `true` on the all-`true` configuration. -/
@[simp] lemma monomialEval_const_true (A : Finset (ZMod n)) :
    monomialEval A (fun _ : ZMod n ↦ true) = true := by simp

/-- Under `BooleanFunction.boolEquivZMod2`, monomial evaluation equals the product
$\prod_{a \in A} \mathrm{boolEquivZMod2}(x_a)$ in $\mathbb{F}_2$. -/
lemma boolEquivZMod2_monomialEval (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    boolEquivZMod2 (monomialEval A x) = ∏ a ∈ A, boolEquivZMod2 (x a) := by
  by_cases h : monomialEval A x = true
  · have ha := monomialEval_eq_true_iff.mp h
    rw [h, boolEquivZMod2_apply]
    simpa using (Finset.prod_eq_one fun a hmem ↦ by simp [ha a hmem]).symm
  · have hf : monomialEval A x = false := Bool.eq_false_iff.mpr h
    obtain ⟨a, ha_mem, ha_false⟩ := monomialEval_eq_false_iff.mp hf
    rw [hf, boolEquivZMod2_apply]
    simpa using (Finset.prod_eq_zero ha_mem (by simp [ha_false])).symm

/-- Cyclic translate $A + k := \{a + k \mid a \in A\}$ of a coordinate subset
$A : \mathrm{Finset}\,(\mathrm{ZMod}\, n)$. -/
def finsetShift (k : ZMod n) (A : Finset (ZMod n)) : Finset (ZMod n) := A.image (· + k)

/-- Definitional unfolding of `BooleanFunction.finsetShift`. -/
lemma finsetShift_def (k : ZMod n) (A : Finset (ZMod n)) :
    finsetShift k A = A.image (· + k) := rfl

/-- An index $r$ belongs to `BooleanFunction.finsetShift k A` if and only if $r - k \in A$. -/
@[simp, grind =] lemma mem_finsetShift_iff {k r : ZMod n} {A : Finset (ZMod n)} :
    r ∈ finsetShift k A ↔ r - k ∈ A := by
  rw [finsetShift_def, Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; simpa using ha, fun hr ↦ ⟨r - k, hr, sub_add_cancel r k⟩⟩

/-- Translating a finset by $0 \in \mathrm{ZMod}\, n$ leaves it unchanged. -/
@[simp] lemma finsetShift_zero (A : Finset (ZMod n)) :
    finsetShift (0 : ZMod n) A = A := by ext r; simp

/-- Composing cyclic index shifts adds the shifts: $(A + k_2) + k_1 = A + (k_1 + k_2)$. -/
@[simp] lemma finsetShift_add (k₁ k₂ : ZMod n) (A : Finset (ZMod n)) :
    finsetShift k₁ (finsetShift k₂ A) = finsetShift (k₁ + k₂) A := by ext r; simp [sub_sub]

/-- Cyclic index shifting preserves cardinality. -/
@[simp, grind =] lemma card_finsetShift (k : ZMod n) (A : Finset (ZMod n)) :
    (finsetShift k A).card = A.card := by
  rw [finsetShift_def, Finset.card_image_of_injective _ (add_left_injective k)]

/-- Evaluating a shifted monomial at $x$ equals evaluating the original monomial at
`rotateWord (-k) x`. -/
lemma monomialEval_finsetShift (k : ZMod n) (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    monomialEval (finsetShift k A) x = monomialEval A (rotateWord (-k) x) := by
  rw [Bool.eq_iff_iff, monomialEval_eq_true_iff, monomialEval_eq_true_iff]
  refine ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
  · simpa [rotateWord_apply, sub_neg_eq_add] using h (a + k) (by simp [ha])
  · rw [mem_finsetShift_iff] at hr
    simpa [rotateWord_apply, sub_neg_eq_add] using h (r - k) hr

/-- Evaluating a monomial at `rotateWord k x` equals evaluating the `-k`-shifted monomial at
`x`. -/
lemma monomialEval_rotateWord (k : ZMod n) (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    monomialEval A (rotateWord k x) = monomialEval (finsetShift (-k) A) x := by
  rw [monomialEval_finsetShift, neg_neg]

/-- The cyclic orbit $\mathcal{O}(A) := \{A + k \mid k \in \mathrm{ZMod}\, n\}$ of a monomial
support $A : \mathrm{Finset}\,(\mathrm{ZMod}\, n)$. -/
def monomialOrbit [NeZero n] (A : Finset (ZMod n)) : Finset (Finset (ZMod n)) :=
  Finset.univ.image fun k : ZMod n ↦ finsetShift k A

/-- Definitional unfolding of `BooleanFunction.monomialOrbit`. -/
lemma monomialOrbit_def [NeZero n] (A : Finset (ZMod n)) :
    monomialOrbit A = Finset.univ.image fun k : ZMod n ↦ finsetShift k A := rfl

/-- A finset $B$ belongs to `BooleanFunction.monomialOrbit A` if and only if $B = A + k$ for
some $k \in \mathrm{ZMod}\, n$. -/
@[simp, grind =] lemma mem_monomialOrbit_iff [NeZero n] {A B : Finset (ZMod n)} :
    B ∈ monomialOrbit A ↔ ∃ k : ZMod n, finsetShift k A = B := by simp [monomialOrbit_def]

/-- Every finset $A$ lies in its own cyclic orbit `BooleanFunction.monomialOrbit A`. -/
lemma mem_monomialOrbit_self [NeZero n] (A : Finset (ZMod n)) : A ∈ monomialOrbit A :=
  mem_monomialOrbit_iff.mpr ⟨0, finsetShift_zero A⟩

/-- Every cyclic translate `finsetShift k A` lies in `BooleanFunction.monomialOrbit A`. -/
lemma finsetShift_mem_monomialOrbit [NeZero n] (k : ZMod n) (A : Finset (ZMod n)) :
    finsetShift k A ∈ monomialOrbit A := mem_monomialOrbit_iff.mpr ⟨k, rfl⟩

/-- Translating a finset preserves its cyclic orbit: $\mathcal{O}(A + k) = \mathcal{O}(A)$. -/
lemma monomialOrbit_finsetShift [NeZero n] (k : ZMod n) (A : Finset (ZMod n)) :
    monomialOrbit (finsetShift k A) = monomialOrbit A := by
  ext B; simp only [mem_monomialOrbit_iff, finsetShift_add]
  exact ⟨fun ⟨k', hk'⟩ ↦ ⟨k' + k, hk'⟩, fun ⟨k', hk'⟩ ↦ ⟨k' - k, by simpa using hk'⟩⟩

/-- The basic rotation-symmetric Boolean function $R_A$ generated by the monomial orbit of
$A : \mathrm{Finset}\,(\mathrm{ZMod}\, n)$, given over $\mathbb{F}_2$ by
$\bigoplus_{B \in \mathcal{O}(A)} \prod_{b \in B} x_b$. -/
def monomialRSBF [NeZero n] (A : Finset (ZMod n)) (x : ZMod n → Bool) : Bool :=
  boolEquivZMod2.symm (∑ B ∈ monomialOrbit A, boolEquivZMod2 (monomialEval B x))

/-- Definitional unfolding of `BooleanFunction.monomialRSBF`. -/
lemma monomialRSBF_def [NeZero n] (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    monomialRSBF A x =
      boolEquivZMod2.symm (∑ B ∈ monomialOrbit A, boolEquivZMod2 (monomialEval B x)) := rfl

/-- Over $\mathbb{F}_2$, `BooleanFunction.monomialRSBF A x` evaluates to the orbit sum of the
monomial evaluations `monomialEval B x`. -/
lemma boolEquivZMod2_monomialRSBF [NeZero n] (A : Finset (ZMod n)) (x : ZMod n → Bool) :
    boolEquivZMod2 (monomialRSBF A x) =
      ∑ B ∈ monomialOrbit A, boolEquivZMod2 (monomialEval B x) := by
  rw [monomialRSBF_def, Equiv.apply_symm_apply]

/-- Every basic orbit-sum Boolean function `BooleanFunction.monomialRSBF A` is
rotation-symmetric. -/
theorem isRotationSymmetric_monomialRSBF [NeZero n] (A : Finset (ZMod n)) :
    IsRotationSymmetric (monomialRSBF A) := by
  intro k x; apply boolEquivZMod2.injective
  rw [boolEquivZMod2_monomialRSBF, boolEquivZMod2_monomialRSBF]
  simp_rw [monomialEval_rotateWord]
  refine Finset.sum_bij (fun B _ ↦ finsetShift (-k) B) (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ ?_)
    (fun B hB ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨m, rfl⟩ := mem_monomialOrbit_iff.mp hB
    rw [finsetShift_add]; exact finsetShift_mem_monomialOrbit _ _
  · simpa using congrArg (finsetShift k) h
  · obtain ⟨m, rfl⟩ := mem_monomialOrbit_iff.mp hB
    refine ⟨finsetShift k (finsetShift m A), ?_, by simp⟩
    rw [finsetShift_add]; exact finsetShift_mem_monomialOrbit _ _

end MonomialOrbits

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the global parity function on $\mathrm{ZMod}\, n \to \mathrm{Bool}$ is
rotation-symmetric. -/
theorem isRotationSymmetric_parity {n : ℕ} [NeZero n] :
    IsRotationSymmetric (parity (ι := ZMod n)) := fun k x ↦ by
  rw [parity_def, parity_def, card_boolSupport_rotateWord]

/-- Negative witness: the $0$-th coordinate projection on $\mathrm{ZMod}\, 2 \to \mathrm{Bool}$ is
not rotation-symmetric. -/
theorem not_isRotationSymmetric_coord_fin_two :
    ¬ IsRotationSymmetric (fun x : ZMod 2 → Bool ↦ x 0) := by
  intro h; have h1 := h 1 (fun r : ZMod 2 ↦ r == 0); revert h1; decide

/-- Concrete prime-length necklace count witness: $|\mathcal{N}_3| = 4$. -/
theorem card_binaryNecklace_three : Fintype.card (BinaryNecklace 3) = 4 := by
  have hprime : Fact (Nat.Prime 3) := ⟨by decide⟩; rw [card_binaryNecklace_prime]; decide

/-- Separation witness on $\mathrm{Fin}\, 2 \to \mathrm{Bool}$: the Boolean disjunction `orBool`
has $0$-fiber sensitivity $2 \ne 1 = 1$-fiber sensitivity. -/
theorem exists_fiberSensitivity_ne_fin_two :
    ∃ f : (Fin 2 → Bool) → Bool, fiberSensitivity f false ≠ fiberSensitivity f true := by
  refine ⟨orBool, ?_⟩
  have h0 : fiberSensitivity (orBool (ι := Fin 2)) false = 2 := by
    refine le_antisymm ?_ ?_
    · exact le_trans (fiberSensitivity_le_booleanSensitivity _ _) (booleanSensitivity_le _)
    · simpa using pointwiseSensitivity_le_fiberSensitivity (orBool (ι := Fin 2)) (fun _ ↦ false)
  have h1 : fiberSensitivity (orBool (ι := Fin 2)) true = 1 := by
    refine le_antisymm ?_ ?_
    · rw [fiberSensitivity_def]
      refine Finset.sup_le fun x hx ↦ ?_
      have hx_true : orBool x = true := (Finset.mem_filter.mp hx).2
      rcases orBool_eq_true_iff.mp hx_true with ⟨i, hi⟩
      rw [pointwiseSensitivity_def]
      have hsub : sensitiveCoords (orBool (ι := Fin 2)) x ⊆ {i} := by
        intro j hj
        rw [mem_sensitiveCoords_iff, hx_true] at hj
        rw [Finset.mem_singleton]
        by_contra hne
        have h_other : flipCoord j x i = true := by
          rw [flipCoord_of_ne _ (Ne.symm hne), hi]
        exact hj (orBool_eq_true_of_eq_true h_other).symm
      simpa using Finset.card_le_card hsub
    · let x₁ : Fin 2 → Bool := fun j ↦ decide (j = 0)
      have hx₁ : orBool x₁ = true := orBool_eq_true_of_eq_true (i := 0) (by simp [x₁])
      have h0_sens : (0 : Fin 2) ∈ sensitiveCoords (orBool (ι := Fin 2)) x₁ := by
        rw [mem_sensitiveCoords_iff, hx₁]
        have h_false : flipCoord 0 x₁ = fun _ ↦ false := by
          ext j; fin_cases j <;> simp [x₁, flipCoord_apply]
        rw [h_false, orBool_false]
        decide
      have hle := pointwiseSensitivity_le_fiberSensitivity (orBool (ι := Fin 2)) x₁
      rw [hx₁] at hle
      have hpos : 1 ≤ pointwiseSensitivity (orBool (ι := Fin 2)) x₁ := by
        rw [pointwiseSensitivity_def]; exact Finset.card_pos.mpr ⟨0, h0_sens⟩
      omega
  rw [h0, h1]; decide

end Witnesses

end BooleanFunction
