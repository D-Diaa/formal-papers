/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Tactic.Linarith

/-!
# Constructive Rational Lowercuts, Uppercuts, and Interval Cuts

Constructive order-theoretic foundations for rational lowercuts (`Order.RationalLowercut`),
rational uppercuts (`Order.RationalUppercut`), their order-reversal duality
(`Order.RationalLowercut.negEquiv`), and separated rational interval cuts (`Order.RationalCut`).

In constructive analysis, dropping inhabitedness and locatedness axioms on Dedekind cuts yields
upwards-open lower sets `L : LowerSet ℚ` (lower reals when inhabited), downwards-open upper sets
`U : UpperSet ℚ` (upper reals when inhabited), and disjoint pairs `(L, U)` representing extended
real intervals. Non-strict rational comparisons `q ≤ x` and `x ≤ q` are captured by the
deductive closures `L.closure = {q | ∀ r < q, r ∈ L}` and `U.closure = {q | ∀ r > q, r ∈ U}`,
avoiding classical excluded middle and choice.

All proofs in this module avoid excluded middle and Hilbert choice, relying only on standard Lean
axioms (`propext`, `Classical.choice` from Mathlib's `ℚ` order, `Quot.sound`).

## Main definitions

- `Order.RationalLowercut`: upwards-open lower subsets of `ℚ`, equipped with `SetLike`,
  `toLowerSet`, `closure`, `IsLowerReal`, `ofRat`, and `empty`.
- `Order.RationalUppercut`: downwards-open upper subsets of `ℚ`, equipped with `SetLike`,
  `toUpperSet`, `closure`, `IsUpperReal`, `ofRat`, and `empty`.
- `Order.RationalLowercut.negEquiv`: constructive order-reversing bijection
  `RationalLowercut ≃ RationalUppercut` sending `L` to `{q | -q ∈ L}`.
- `Order.RationalCut`: pairs `(L, U)` of a rational lowercut and uppercut with
  `∀ a ∈ L, ∀ b ∈ U, a < b`, equipped with rational comparison predicates (`ltRat`, `leRat`,
  `ratLt`, `ratLe`), constructors (`ofRat`, `interval`, `empty`), negation (`neg`), and locatedness
  (`IsLocated`).

## Main results

- `Order.RationalLowercut.mem_iff_exists_lt_mem_closure`,
  `Order.RationalLowercut.closure_injective`: recovery of upwards-open lowercuts from their
  deductive closures, together with the dual results for `Order.RationalUppercut`.
- `Order.RationalLowercut.mem_closure_negEquiv_iff`,
  `Order.RationalLowercut.isUpperReal_negEquiv_iff`: closure and inhabitedness transport under
  order-reversal duality.
- `Order.RationalCut.not_ratLt_of_leRat`, `Order.RationalCut.le_of_leRat_of_ratLe`,
  `Order.RationalCut.lt_of_ltRat_of_ratLe`, `Order.RationalCut.lt_of_leRat_of_ratLt`:
  incompatibility and separation-transitivity laws for rational interval cut comparisons.
- `Order.RationalCut.neg_neg`, `Order.RationalCut.isLocated_ofRat`,
  `Order.RationalCut.exists_proper_interval_cut`: involutive negation, locatedness of rational
  point cuts, and existence of bounded non-located proper interval cuts.

## References

- F. Richman (1998), *Generalized real numbers in constructive mathematics*, Indagationes
  Mathematicae, `doi:10.1016/s0019-3577(98)80037-2`.
- M. Shulman (2022), *Affine logic for constructive mathematics*, The Bulletin of Symbolic Logic,
  `doi:10.1017/bsl.2022.28`, `arXiv:1805.07518`.
-/

public section

namespace Order

/-! ### Constructive rational lowercuts -/

/-- A constructive rational lowercut: an upwards-open lower subset `L` of `ℚ`. -/
@[expose]
def RationalLowercut : Type :=
  { L : LowerSet ℚ // ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L }

/-- Definitional expansion of `Order.RationalLowercut`. -/
theorem rationalLowercut_def :
    RationalLowercut = { L : LowerSet ℚ // ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L } := by rfl

namespace RationalLowercut

/-- Construct a `RationalLowercut` from `L : LowerSet ℚ` and a proof it is upwards-open. -/
@[expose]
def mk (L : LowerSet ℚ) (h : ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L) : RationalLowercut := ⟨L, h⟩

/-- Underlying `LowerSet ℚ` of a `RationalLowercut`. -/
@[expose]
def toLowerSet (L : RationalLowercut) : LowerSet ℚ := L.1

instance instSetLike : SetLike RationalLowercut ℚ where
  coe L := (L.1 : Set ℚ)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Every `RationalLowercut` is upwards-open: each member lies strictly below another member. -/
theorem upwardsOpen (L : RationalLowercut) : ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L := L.2

/-- Underlying `LowerSet` of `mk L h` is `L`. -/
@[simp]
theorem toLowerSet_mk (L : LowerSet ℚ) (h : ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L) :
    (mk L h).toLowerSet = L := by rfl

/-- Reconstructing a `RationalLowercut` from its underlying `LowerSet` and `upwardsOpen`. -/
@[simp]
theorem mk_toLowerSet (L : RationalLowercut) : mk L.toLowerSet L.upwardsOpen = L := by rfl

/-- Coercion of `L.toLowerSet` to `Set ℚ` agrees with coercion of `L`. -/
@[simp]
theorem coe_toLowerSet (L : RationalLowercut) : (L.toLowerSet : Set ℚ) = L := by rfl

/-- Membership in `L.toLowerSet` agrees with membership in `L`. -/
@[simp]
theorem mem_toLowerSet {L : RationalLowercut} {q : ℚ} : q ∈ L.toLowerSet ↔ q ∈ L := by rfl

/-- Coercion of `mk L h` to `Set ℚ` agrees with coercion of `L`. -/
@[simp]
theorem coe_mk (L : LowerSet ℚ) (h : ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L) :
    ((mk L h : RationalLowercut) : Set ℚ) = L := by rfl

/-- Membership in `mk L h` agrees with membership in `L`. -/
@[simp]
theorem mem_mk {L : LowerSet ℚ} (h : ∀ a ∈ L, ∃ b : ℚ, a < b ∧ b ∈ L) {q : ℚ} :
    q ∈ mk L h ↔ q ∈ L := by rfl

/-- `toLowerSet` is injective on `RationalLowercut`. -/
theorem toLowerSet_injective : Function.Injective toLowerSet := fun _ _ h ↦ Subtype.ext h

/-- Equality of `RationalLowercut` values is equivalent to equality of underlying lower sets. -/
@[simp]
theorem toLowerSet_inj {L₁ L₂ : RationalLowercut} :
    L₁.toLowerSet = L₂.toLowerSet ↔ L₁ = L₂ := toLowerSet_injective.eq_iff

/-- Extensionality for `RationalLowercut` by rational membership. -/
@[ext]
theorem ext {L₁ L₂ : RationalLowercut} (h : ∀ q : ℚ, q ∈ L₁ ↔ q ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

/-- The underlying set of a `RationalLowercut` is a lower set in `ℚ`. -/
theorem isLower (L : RationalLowercut) : IsLowerSet (L : Set ℚ) := L.1.lower

/-- Downward closure of a `RationalLowercut` under `≤`. -/
theorem mem_of_le {L : RationalLowercut} {a b : ℚ} (hab : a ≤ b) (hb : b ∈ L) : a ∈ L :=
  L.1.lower hab hb

/-- Downward closure of a `RationalLowercut` under `<`. -/
theorem mem_of_lt {L : RationalLowercut} {a b : ℚ} (hab : a < b) (hb : b ∈ L) : a ∈ L :=
  L.1.lower hab.le hb

/-- The deductive closure `{ q : ℚ | ∀ r : ℚ, r < q → r ∈ L }` of a `RationalLowercut`. -/
def closure (L : RationalLowercut) : LowerSet ℚ :=
  ⟨{ q : ℚ | ∀ r : ℚ, r < q → r ∈ L },
    fun _ _ hab hb r hra ↦ hb r (lt_of_lt_of_le hra hab)⟩

/-- Underlying set of `L.closure`. -/
theorem coe_closure (L : RationalLowercut) :
    (L.closure : Set ℚ) = { q : ℚ | ∀ r : ℚ, r < q → r ∈ L } := by rfl

/-- Membership characterization of `RationalLowercut.closure`. -/
theorem mem_closure_iff {L : RationalLowercut} {q : ℚ} :
    q ∈ L.closure ↔ ∀ r : ℚ, r < q → r ∈ L := by rfl

/-- Every `RationalLowercut` is contained in its closure. -/
theorem subset_closure (L : RationalLowercut) : (L : Set ℚ) ⊆ L.closure :=
  fun _ hq _ hrq ↦ L.mem_of_lt hrq hq

/-- Every element of `L` belongs to `L.closure`. -/
theorem mem_closure_of_mem {L : RationalLowercut} {q : ℚ} (hq : q ∈ L) : q ∈ L.closure :=
  L.subset_closure hq

/-- Any rational strictly below a member of `L.closure` belongs to `L`. -/
theorem mem_of_lt_mem_closure {L : RationalLowercut} {r q : ℚ} (hrq : r < q)
    (hq : q ∈ L.closure) : r ∈ L := (mem_closure_iff.mp hq) r hrq

/-- Because `L` is upwards-open, `q ∈ L` iff there exists `r > q` in `L.closure`. -/
theorem mem_iff_exists_lt_mem_closure {L : RationalLowercut} {q : ℚ} :
    q ∈ L ↔ ∃ r : ℚ, q < r ∧ r ∈ L.closure := by
  constructor
  · intro hq
    obtain ⟨r, hqr, hr⟩ := L.upwardsOpen q hq
    exact ⟨r, hqr, L.mem_closure_of_mem hr⟩
  · rintro ⟨r, hqr, hr⟩
    exact L.mem_of_lt_mem_closure hqr hr

/-- `RationalLowercut.closure` is injective: an upwards-open lowercut is determined by its
closure. -/
theorem closure_injective : Function.Injective closure := by
  intro L₁ L₂ h
  ext q
  rw [mem_iff_exists_lt_mem_closure, mem_iff_exists_lt_mem_closure, h]

/-- Two `RationalLowercut` values are equal iff their closures are equal. -/
@[simp]
theorem closure_inj {L₁ L₂ : RationalLowercut} : L₁.closure = L₂.closure ↔ L₁ = L₂ :=
  closure_injective.eq_iff

/-- Predicate asserting that a `RationalLowercut` is inhabited (represents a lower real). -/
def IsLowerReal (L : RationalLowercut) : Prop := ∃ q : ℚ, q ∈ L

/-- Definitional expansion of `RationalLowercut.IsLowerReal`. -/
theorem isLowerReal_def : IsLowerReal = fun L : RationalLowercut ↦ ∃ q : ℚ, q ∈ L := by rfl

/-- Equivalence characterization of `RationalLowercut.IsLowerReal`. -/
theorem isLowerReal_iff (L : RationalLowercut) : L.IsLowerReal ↔ ∃ q : ℚ, q ∈ L := by rfl

/-- A `RationalLowercut` is a lower real iff its underlying set is nonempty. -/
theorem isLowerReal_iff_nonempty (L : RationalLowercut) :
    L.IsLowerReal ↔ (L : Set ℚ).Nonempty := by rfl

/-- The principal `RationalLowercut` generated by `q : ℚ`, namely `{ r : ℚ | r < q }`. -/
def ofRat (q : ℚ) : RationalLowercut :=
  mk (LowerSet.Iio q) fun a ha ↦ by
    have ha' : a < q := LowerSet.mem_Iio_iff.mp ha
    exact ⟨(a + q) / 2, by linarith, LowerSet.mem_Iio_iff.mpr (by linarith)⟩

/-- Underlying `LowerSet` of `ofRat q` is `LowerSet.Iio q`. -/
@[simp]
theorem toLowerSet_ofRat (q : ℚ) : (ofRat q).toLowerSet = LowerSet.Iio q := by rfl

/-- Coercion of `ofRat q` to `Set ℚ` is `Set.Iio q`. -/
@[simp, norm_cast]
theorem coe_ofRat (q : ℚ) : (ofRat q : Set ℚ) = Set.Iio q := by rfl

/-- Membership in `ofRat q` is strict inequality `r < q`. -/
@[simp]
theorem mem_ofRat_iff {q r : ℚ} : r ∈ ofRat q ↔ r < q := by rfl

/-- Membership in `(ofRat q).closure` is non-strict inequality `r ≤ q`. -/
@[simp]
theorem mem_closure_ofRat_iff {q r : ℚ} : r ∈ (ofRat q).closure ↔ r ≤ q := by
  constructor
  · intro hr
    rcases le_or_gt r q with hrq | hqr
    · exact hrq
    · have hs : (q + r) / 2 < r := by linarith
      have hsq : (q + r) / 2 < q :=
        mem_ofRat_iff.mp ((mem_closure_iff.mp hr) ((q + r) / 2) hs)
      linarith
  · intro hrq s hsr
    exact mem_ofRat_iff.mpr (lt_of_lt_of_le hsr hrq)

/-- The closure of `ofRat q` is `LowerSet.Iic q`. -/
theorem closure_ofRat (q : ℚ) : (ofRat q).closure = LowerSet.Iic q := by
  ext r; exact mem_closure_ofRat_iff

/-- Every rational `ofRat q` is a lower real. -/
@[simp]
theorem isLowerReal_ofRat (q : ℚ) : (ofRat q).IsLowerReal := ⟨q - 1, by simp⟩

/-- `ofRat : ℚ → RationalLowercut` is injective. -/
theorem ofRat_injective : Function.Injective ofRat := by
  intro p q h
  have hp : p ∈ (ofRat q).closure := by rw [← h]; exact mem_closure_ofRat_iff.mpr le_rfl
  have hq : q ∈ (ofRat p).closure := by rw [h]; exact mem_closure_ofRat_iff.mpr le_rfl
  exact le_antisymm (mem_closure_ofRat_iff.mp hp) (mem_closure_ofRat_iff.mp hq)

/-- Equality `ofRat p = ofRat q` is equivalent to `p = q`. -/
@[simp]
theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q := ofRat_injective.eq_iff

/-- The empty `RationalLowercut`. -/
def empty : RationalLowercut := mk ⊥ fun _ ha ↦ False.elim ha

/-- Underlying `LowerSet` of `empty` is `⊥`. -/
@[simp]
theorem toLowerSet_empty : empty.toLowerSet = ⊥ := by rfl

/-- Coercion of `empty` to `Set ℚ` is `∅`. -/
@[simp, norm_cast]
theorem coe_empty : (empty : Set ℚ) = ∅ := by rfl

/-- No rational belongs to `empty`. -/
@[simp]
theorem mem_empty_iff {q : ℚ} : q ∈ empty ↔ False := by rfl

/-- No rational belongs to `empty.closure` (since `ℚ` has no minimum element). -/
@[simp]
theorem mem_closure_empty_iff {q : ℚ} : q ∈ empty.closure ↔ False :=
  ⟨fun hq ↦ mem_empty_iff.mp ((mem_closure_iff.mp hq) (q - 1) (by linarith)), False.elim⟩

/-- The closure of `empty` is `⊥`. -/
theorem closure_empty : empty.closure = ⊥ := by ext q; exact mem_closure_empty_iff

/-- `empty` is not a lower real. -/
@[simp]
theorem not_isLowerReal_empty : ¬ empty.IsLowerReal := fun ⟨_, h⟩ ↦ mem_empty_iff.mp h

/-- No principal rational lowercut is empty. -/
theorem ofRat_ne_empty (q : ℚ) : ofRat q ≠ empty := fun h ↦
  mem_empty_iff.mp (h ▸ (by simp : q - 1 ∈ ofRat q))

instance instInhabited : Inhabited RationalLowercut := ⟨empty⟩

instance instNontrivial : Nontrivial RationalLowercut := ⟨⟨ofRat 0, empty, ofRat_ne_empty 0⟩⟩

end RationalLowercut

/-! ### Constructive rational uppercuts -/

/-- A constructive rational uppercut: a downwards-open upper subset `U` of `ℚ`. -/
@[expose]
def RationalUppercut : Type :=
  { U : UpperSet ℚ // ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U }

/-- Definitional expansion of `Order.RationalUppercut`. -/
theorem rationalUppercut_def :
    RationalUppercut = { U : UpperSet ℚ // ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U } := by rfl

namespace RationalUppercut

/-- Construct a `RationalUppercut` from `U : UpperSet ℚ` and a proof it is downwards-open. -/
@[expose]
def mk (U : UpperSet ℚ) (h : ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U) : RationalUppercut := ⟨U, h⟩

/-- Underlying `UpperSet ℚ` of a `RationalUppercut`. -/
@[expose]
def toUpperSet (U : RationalUppercut) : UpperSet ℚ := U.1

instance instSetLike : SetLike RationalUppercut ℚ where
  coe U := (U.1 : Set ℚ)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Every `RationalUppercut` is downwards-open: each member lies strictly above another. -/
theorem downwardsOpen (U : RationalUppercut) : ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U := U.2

/-- Underlying `UpperSet` of `mk U h` is `U`. -/
@[simp]
theorem toUpperSet_mk (U : UpperSet ℚ) (h : ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U) :
    (mk U h).toUpperSet = U := by rfl

/-- Reconstructing a `RationalUppercut` from its underlying `UpperSet` and `downwardsOpen`. -/
@[simp]
theorem mk_toUpperSet (U : RationalUppercut) : mk U.toUpperSet U.downwardsOpen = U := by rfl

/-- Coercion of `U.toUpperSet` to `Set ℚ` agrees with coercion of `U`. -/
@[simp]
theorem coe_toUpperSet (U : RationalUppercut) : (U.toUpperSet : Set ℚ) = U := by rfl

/-- Membership in `U.toUpperSet` agrees with membership in `U`. -/
@[simp]
theorem mem_toUpperSet {U : RationalUppercut} {q : ℚ} : q ∈ U.toUpperSet ↔ q ∈ U := by rfl

/-- Coercion of `mk U h` to `Set ℚ` agrees with coercion of `U`. -/
@[simp]
theorem coe_mk (U : UpperSet ℚ) (h : ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U) :
    ((mk U h : RationalUppercut) : Set ℚ) = U := by rfl

/-- Membership in `mk U h` agrees with membership in `U`. -/
@[simp]
theorem mem_mk {U : UpperSet ℚ} (h : ∀ b ∈ U, ∃ a : ℚ, a < b ∧ a ∈ U) {q : ℚ} :
    q ∈ mk U h ↔ q ∈ U := by rfl

/-- `toUpperSet` is injective on `RationalUppercut`. -/
theorem toUpperSet_injective : Function.Injective toUpperSet := fun _ _ h ↦ Subtype.ext h

/-- Equality of `RationalUppercut` values is equivalent to equality of underlying upper sets. -/
@[simp]
theorem toUpperSet_inj {U₁ U₂ : RationalUppercut} :
    U₁.toUpperSet = U₂.toUpperSet ↔ U₁ = U₂ := toUpperSet_injective.eq_iff

/-- Extensionality for `RationalUppercut` by rational membership. -/
@[ext]
theorem ext {U₁ U₂ : RationalUppercut} (h : ∀ q : ℚ, q ∈ U₁ ↔ q ∈ U₂) : U₁ = U₂ :=
  SetLike.ext h

/-- The underlying set of a `RationalUppercut` is an upper set in `ℚ`. -/
theorem isUpper (U : RationalUppercut) : IsUpperSet (U : Set ℚ) := U.1.upper

/-- Upward closure of a `RationalUppercut` under `≤`. -/
theorem mem_of_le {U : RationalUppercut} {a b : ℚ} (hab : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  U.1.upper hab ha

/-- Upward closure of a `RationalUppercut` under `<`. -/
theorem mem_of_gt {U : RationalUppercut} {a b : ℚ} (hab : a < b) (ha : a ∈ U) : b ∈ U :=
  U.1.upper hab.le ha

/-- The deductive closure `{ q : ℚ | ∀ r : ℚ, q < r → r ∈ U }` of a `RationalUppercut`. -/
def closure (U : RationalUppercut) : UpperSet ℚ :=
  ⟨{ q : ℚ | ∀ r : ℚ, q < r → r ∈ U },
    fun _ _ hab ha r hbr ↦ ha r (lt_of_le_of_lt hab hbr)⟩

/-- Underlying set of `U.closure`. -/
theorem coe_closure (U : RationalUppercut) :
    (U.closure : Set ℚ) = { q : ℚ | ∀ r : ℚ, q < r → r ∈ U } := by rfl

/-- Membership characterization of `RationalUppercut.closure`. -/
theorem mem_closure_iff {U : RationalUppercut} {q : ℚ} :
    q ∈ U.closure ↔ ∀ r : ℚ, q < r → r ∈ U := by rfl

/-- Every `RationalUppercut` is contained in its closure. -/
theorem subset_closure (U : RationalUppercut) : (U : Set ℚ) ⊆ U.closure :=
  fun _ hq _ hqr ↦ U.mem_of_gt hqr hq

/-- Every element of `U` belongs to `U.closure`. -/
theorem mem_closure_of_mem {U : RationalUppercut} {q : ℚ} (hq : q ∈ U) : q ∈ U.closure :=
  U.subset_closure hq

/-- Any rational strictly above a member of `U.closure` belongs to `U`. -/
theorem mem_of_mem_closure_lt {U : RationalUppercut} {q r : ℚ} (hq : q ∈ U.closure)
    (hqr : q < r) : r ∈ U := (mem_closure_iff.mp hq) r hqr

/-- Because `U` is downwards-open, `q ∈ U` iff there exists `r < q` in `U.closure`. -/
theorem mem_iff_exists_mem_closure_lt {U : RationalUppercut} {q : ℚ} :
    q ∈ U ↔ ∃ r : ℚ, r < q ∧ r ∈ U.closure := by
  constructor
  · intro hq
    obtain ⟨r, hrq, hr⟩ := U.downwardsOpen q hq
    exact ⟨r, hrq, U.mem_closure_of_mem hr⟩
  · rintro ⟨r, hrq, hr⟩
    exact U.mem_of_mem_closure_lt hr hrq

/-- `RationalUppercut.closure` is injective: a downwards-open uppercut is determined by its
closure. -/
theorem closure_injective : Function.Injective closure := by
  intro U₁ U₂ h
  ext q
  rw [mem_iff_exists_mem_closure_lt, mem_iff_exists_mem_closure_lt, h]

/-- Two `RationalUppercut` values are equal iff their closures are equal. -/
@[simp]
theorem closure_inj {U₁ U₂ : RationalUppercut} : U₁.closure = U₂.closure ↔ U₁ = U₂ :=
  closure_injective.eq_iff

/-- Predicate asserting that a `RationalUppercut` is inhabited (represents an upper real). -/
def IsUpperReal (U : RationalUppercut) : Prop := ∃ q : ℚ, q ∈ U

/-- Definitional expansion of `RationalUppercut.IsUpperReal`. -/
theorem isUpperReal_def : IsUpperReal = fun U : RationalUppercut ↦ ∃ q : ℚ, q ∈ U := by rfl

/-- Equivalence characterization of `RationalUppercut.IsUpperReal`. -/
theorem isUpperReal_iff (U : RationalUppercut) : U.IsUpperReal ↔ ∃ q : ℚ, q ∈ U := by rfl

/-- A `RationalUppercut` is an upper real iff its underlying set is nonempty. -/
theorem isUpperReal_iff_nonempty (U : RationalUppercut) :
    U.IsUpperReal ↔ (U : Set ℚ).Nonempty := by rfl

/-- The principal `RationalUppercut` generated by `q : ℚ`, namely `{ r : ℚ | q < r }`. -/
def ofRat (q : ℚ) : RationalUppercut :=
  mk (UpperSet.Ioi q) fun b hb ↦ by
    have hb' : q < b := UpperSet.mem_Ioi_iff.mp hb
    exact ⟨(q + b) / 2, by linarith, UpperSet.mem_Ioi_iff.mpr (by linarith)⟩

/-- Underlying `UpperSet` of `ofRat q` is `UpperSet.Ioi q`. -/
@[simp]
theorem toUpperSet_ofRat (q : ℚ) : (ofRat q).toUpperSet = UpperSet.Ioi q := by rfl

/-- Coercion of `ofRat q` to `Set ℚ` is `Set.Ioi q`. -/
@[simp, norm_cast]
theorem coe_ofRat (q : ℚ) : (ofRat q : Set ℚ) = Set.Ioi q := by rfl

/-- Membership in `ofRat q` is strict inequality `q < r`. -/
@[simp]
theorem mem_ofRat_iff {q r : ℚ} : r ∈ ofRat q ↔ q < r := by rfl

/-- Membership in `(ofRat q).closure` is non-strict inequality `q ≤ r`. -/
@[simp]
theorem mem_closure_ofRat_iff {q r : ℚ} : r ∈ (ofRat q).closure ↔ q ≤ r := by
  constructor
  · intro hr
    rcases le_or_gt q r with hqr | hrq
    · exact hqr
    · have hs : r < (r + q) / 2 := by linarith
      have hqs : q < (r + q) / 2 :=
        mem_ofRat_iff.mp ((mem_closure_iff.mp hr) ((r + q) / 2) hs)
      linarith
  · intro hqr s hrs
    exact mem_ofRat_iff.mpr (lt_of_le_of_lt hqr hrs)

/-- The closure of `ofRat q` is `UpperSet.Ici q`. -/
theorem closure_ofRat (q : ℚ) : (ofRat q).closure = UpperSet.Ici q := by
  ext r; exact mem_closure_ofRat_iff

/-- Every rational `ofRat q` is an upper real. -/
@[simp]
theorem isUpperReal_ofRat (q : ℚ) : (ofRat q).IsUpperReal := ⟨q + 1, by simp⟩

/-- `ofRat : ℚ → RationalUppercut` is injective. -/
theorem ofRat_injective : Function.Injective ofRat := by
  intro p q h
  have hp : q ∈ (ofRat p).closure := by rw [h]; exact mem_closure_ofRat_iff.mpr le_rfl
  have hq : p ∈ (ofRat q).closure := by rw [← h]; exact mem_closure_ofRat_iff.mpr le_rfl
  exact le_antisymm (mem_closure_ofRat_iff.mp hp) (mem_closure_ofRat_iff.mp hq)

/-- Equality `ofRat p = ofRat q` is equivalent to `p = q`. -/
@[simp]
theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q := ofRat_injective.eq_iff

/-- The empty `RationalUppercut`. -/
def empty : RationalUppercut := mk ⊤ fun _ hb ↦ False.elim hb

/-- Underlying `UpperSet` of `empty` is `⊤`. -/
@[simp]
theorem toUpperSet_empty : empty.toUpperSet = ⊤ := by rfl

/-- Coercion of `empty` to `Set ℚ` is `∅`. -/
@[simp, norm_cast]
theorem coe_empty : (empty : Set ℚ) = ∅ := by rfl

/-- No rational belongs to `empty`. -/
@[simp]
theorem mem_empty_iff {q : ℚ} : q ∈ empty ↔ False := by rfl

/-- No rational belongs to `empty.closure` (since `ℚ` has no maximum element). -/
@[simp]
theorem mem_closure_empty_iff {q : ℚ} : q ∈ empty.closure ↔ False :=
  ⟨fun hq ↦ mem_empty_iff.mp ((mem_closure_iff.mp hq) (q + 1) (by linarith)), False.elim⟩

/-- The closure of `empty` is `⊤`. -/
theorem closure_empty : empty.closure = ⊤ := by ext q; exact mem_closure_empty_iff

/-- `empty` is not an upper real. -/
@[simp]
theorem not_isUpperReal_empty : ¬ empty.IsUpperReal := fun ⟨_, h⟩ ↦ mem_empty_iff.mp h

/-- No principal rational uppercut is empty. -/
theorem ofRat_ne_empty (q : ℚ) : ofRat q ≠ empty := fun h ↦
  mem_empty_iff.mp (h ▸ (by simp : q + 1 ∈ ofRat q))

instance instInhabited : Inhabited RationalUppercut := ⟨empty⟩

instance instNontrivial : Nontrivial RationalUppercut := ⟨⟨ofRat 0, empty, ofRat_ne_empty 0⟩⟩

end RationalUppercut

/-! ### Order-reversal duality between lowercuts and uppercuts -/

namespace RationalLowercut

private def negToUpper (L : RationalLowercut) : RationalUppercut :=
  RationalUppercut.mk
    ⟨{ q : ℚ | -q ∈ L }, fun _ _ hab ha ↦ L.mem_of_le (neg_le_neg hab) ha⟩
    (by
      intro b hb
      obtain ⟨c, hbc, hc⟩ := L.upwardsOpen (-b) hb
      refine ⟨-c, neg_lt.mp hbc, ?_⟩
      change -(-c) ∈ L
      simpa using hc)

private def negToLower (U : RationalUppercut) : RationalLowercut :=
  mk
    ⟨{ q : ℚ | -q ∈ U }, fun _ _ hba ha ↦ U.mem_of_le (neg_le_neg hba) ha⟩
    (by
      intro a ha
      obtain ⟨c, hca, hc⟩ := U.downwardsOpen (-a) ha
      refine ⟨-c, lt_neg.mp hca, ?_⟩
      change -(-c) ∈ U
      simpa using hc)

/-- Constructive order-reversing bijection `RationalLowercut ≃ RationalUppercut` sending `L` to
`{ -q | q ∈ L }`. -/
def negEquiv : RationalLowercut ≃ RationalUppercut where
  toFun := negToUpper
  invFun := negToLower
  left_inv L := by
    ext q
    have h : (q ∈ negToLower (negToUpper L)) = (-(-q) ∈ L) := rfl
    rw [h, neg_neg]
  right_inv U := by
    ext q
    have h : (q ∈ negToUpper (negToLower U)) = (-(-q) ∈ U) := rfl
    rw [h, neg_neg]

/-- Membership in `negEquiv L` is `-q ∈ L`. -/
@[simp]
theorem mem_negEquiv_iff {L : RationalLowercut} {q : ℚ} : q ∈ negEquiv L ↔ -q ∈ L := by rfl

/-- Membership in `negEquiv.symm U` is `-q ∈ U`. -/
@[simp]
theorem mem_negEquiv_symm_iff {U : RationalUppercut} {q : ℚ} :
    q ∈ negEquiv.symm U ↔ -q ∈ U := by rfl

/-- The underlying set of `negEquiv L` is the pointwise negation `{-q | q ∈ L}`. -/
theorem coe_negEquiv (L : RationalLowercut) :
    (negEquiv L : Set ℚ) = Neg.neg '' (L : Set ℚ) := by
  ext q
  constructor
  · intro hq; exact ⟨-q, mem_negEquiv_iff.mp hq, neg_neg q⟩
  · rintro ⟨r, hr, rfl⟩; exact mem_negEquiv_iff.mpr (by simpa using hr)

/-- Membership in `(negEquiv L).closure` is `-q ∈ L.closure`. -/
@[simp]
theorem mem_closure_negEquiv_iff {L : RationalLowercut} {q : ℚ} :
    q ∈ (negEquiv L).closure ↔ -q ∈ L.closure := by
  constructor
  · intro hq r hr
    have hmem : -r ∈ negEquiv L := (RationalUppercut.mem_closure_iff.mp hq) (-r) (lt_neg.mpr hr)
    simpa using mem_negEquiv_iff.mp hmem
  · intro hq r hr
    exact mem_negEquiv_iff.mpr ((mem_closure_iff.mp hq) (-r) (neg_lt_neg hr))

/-- Membership in `(negEquiv.symm U).closure` is `-q ∈ U.closure`. -/
@[simp]
theorem mem_closure_negEquiv_symm_iff {U : RationalUppercut} {q : ℚ} :
    q ∈ (negEquiv.symm U).closure ↔ -q ∈ U.closure := by
  constructor
  · intro hq r hr
    have hmem : -r ∈ negEquiv.symm U := (mem_closure_iff.mp hq) (-r) (neg_lt.mpr hr)
    simpa using mem_negEquiv_symm_iff.mp hmem
  · intro hq r hr
    exact mem_negEquiv_symm_iff.mpr ((RationalUppercut.mem_closure_iff.mp hq) (-r) (neg_lt_neg hr))

/-- `negEquiv L` is an upper real iff `L` is a lower real. -/
@[simp]
theorem isUpperReal_negEquiv_iff {L : RationalLowercut} :
    (negEquiv L).IsUpperReal ↔ L.IsLowerReal :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨-q, mem_negEquiv_iff.mp hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨-q, mem_negEquiv_iff.mpr (by simpa using hq)⟩⟩

/-- `negEquiv.symm U` is a lower real iff `U` is an upper real. -/
@[simp]
theorem isLowerReal_negEquiv_symm_iff {U : RationalUppercut} :
    (negEquiv.symm U).IsLowerReal ↔ U.IsUpperReal :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨-q, mem_negEquiv_symm_iff.mp hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨-q, mem_negEquiv_symm_iff.mpr (by simpa using hq)⟩⟩

/-- `negEquiv` maps `RationalLowercut.ofRat q` to `RationalUppercut.ofRat (-q)`. -/
@[simp]
theorem negEquiv_ofRat (q : ℚ) : negEquiv (ofRat q) = RationalUppercut.ofRat (-q) := by
  ext r; simp [neg_lt]

/-- `negEquiv.symm` maps `RationalUppercut.ofRat q` to `RationalLowercut.ofRat (-q)`. -/
@[simp]
theorem negEquiv_symm_ofRat (q : ℚ) :
    negEquiv.symm (RationalUppercut.ofRat q) = ofRat (-q) := by
  ext r; simp [lt_neg]

/-- `negEquiv` maps `RationalLowercut.empty` to `RationalUppercut.empty`. -/
@[simp]
theorem negEquiv_empty : negEquiv empty = RationalUppercut.empty := by ext q; simp

/-- `negEquiv.symm` maps `RationalUppercut.empty` to `RationalLowercut.empty`. -/
@[simp]
theorem negEquiv_symm_empty : negEquiv.symm RationalUppercut.empty = empty := by ext q; simp

end RationalLowercut

/-! ### Constructive rational interval cuts -/

/-- A constructive rational interval cut: a pair `(L, U)` of a rational lowercut and uppercut
satisfying `a < b` for all `a ∈ L` and `b ∈ U`. -/
@[expose]
def RationalCut : Type :=
  { c : RationalLowercut × RationalUppercut // ∀ a ∈ c.1, ∀ b ∈ c.2, a < b }

/-- Definitional expansion of `Order.RationalCut`. -/
theorem rationalCut_def :
    RationalCut =
      { c : RationalLowercut × RationalUppercut // ∀ a ∈ c.1, ∀ b ∈ c.2, a < b } := by rfl

namespace RationalCut

/-- Construct a `RationalCut` from a lowercut `L`, an uppercut `U`, and separation `a < b`. -/
@[expose]
def mk (L : RationalLowercut) (U : RationalUppercut) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    RationalCut := ⟨(L, U), h⟩

/-- The lowercut component of a `RationalCut`. -/
@[expose]
def lower (x : RationalCut) : RationalLowercut := x.1.1

/-- The uppercut component of a `RationalCut`. -/
@[expose]
def upper (x : RationalCut) : RationalUppercut := x.1.2

/-- Every element of `x.lower` lies strictly below every element of `x.upper`. -/
theorem disjoint (x : RationalCut) : ∀ a ∈ x.lower, ∀ b ∈ x.upper, a < b := x.2

/-- Lowercut projection of `mk L U h`. -/
@[simp]
theorem lower_mk (L : RationalLowercut) (U : RationalUppercut) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    (mk L U h).lower = L := by rfl

/-- Uppercut projection of `mk L U h`. -/
@[simp]
theorem upper_mk (L : RationalLowercut) (U : RationalUppercut) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    (mk L U h).upper = U := by rfl

/-- Reconstructing a `RationalCut` from its `lower`, `upper`, and `disjoint` fields. -/
@[simp]
theorem mk_lower_upper (x : RationalCut) : mk x.lower x.upper x.disjoint = x := by rfl

/-- Extensionality for `RationalCut` by its lowercut and uppercut components. -/
@[ext]
theorem ext {x y : RationalCut} (hl : x.lower = y.lower) (hu : x.upper = y.upper) :
    x = y := Subtype.ext (Prod.ext hl hu)

/-! #### Rational comparison predicates -/

/-- Strict rational lower bound `q < x`, defined as `q ∈ x.lower`. -/
def ltRat (q : ℚ) (x : RationalCut) : Prop := q ∈ x.lower

/-- Definitional expansion of `RationalCut.ltRat`. -/
theorem ltRat_def : ltRat = fun (q : ℚ) (x : RationalCut) ↦ q ∈ x.lower := by rfl

/-- Characterization of `ltRat q x` as `q ∈ x.lower`. -/
@[simp]
theorem ltRat_iff {q : ℚ} {x : RationalCut} : ltRat q x ↔ q ∈ x.lower := by rfl

/-- Non-strict rational lower bound `q ≤ x`, defined as `q ∈ x.lower.closure`. -/
def leRat (q : ℚ) (x : RationalCut) : Prop := q ∈ x.lower.closure

/-- Definitional expansion of `RationalCut.leRat`. -/
theorem leRat_def : leRat = fun (q : ℚ) (x : RationalCut) ↦ q ∈ x.lower.closure := by rfl

/-- Characterization of `leRat q x` as `q ∈ x.lower.closure`. -/
@[simp]
theorem leRat_iff {q : ℚ} {x : RationalCut} : leRat q x ↔ q ∈ x.lower.closure := by rfl

/-- Strict rational upper bound `x < q`, defined as `q ∈ x.upper`. -/
def ratLt (x : RationalCut) (q : ℚ) : Prop := q ∈ x.upper

/-- Definitional expansion of `RationalCut.ratLt`. -/
theorem ratLt_def : ratLt = fun (x : RationalCut) (q : ℚ) ↦ q ∈ x.upper := by rfl

/-- Characterization of `ratLt x q` as `q ∈ x.upper`. -/
@[simp]
theorem ratLt_iff {x : RationalCut} {q : ℚ} : ratLt x q ↔ q ∈ x.upper := by rfl

/-- Non-strict rational upper bound `x ≤ q`, defined as `q ∈ x.upper.closure`. -/
def ratLe (x : RationalCut) (q : ℚ) : Prop := q ∈ x.upper.closure

/-- Definitional expansion of `RationalCut.ratLe`. -/
theorem ratLe_def : ratLe = fun (x : RationalCut) (q : ℚ) ↦ q ∈ x.upper.closure := by rfl

/-- Characterization of `ratLe x q` as `q ∈ x.upper.closure`. -/
@[simp]
theorem ratLe_iff {x : RationalCut} {q : ℚ} : ratLe x q ↔ q ∈ x.upper.closure := by rfl

/-- Universal strict-below characterization of `leRat q x`. -/
theorem leRat_iff_forall_lt {q : ℚ} {x : RationalCut} :
    leRat q x ↔ ∀ r : ℚ, r < q → ltRat r x := by rfl

/-- Universal strict-above characterization of `ratLe x q`. -/
theorem ratLe_iff_forall_gt {x : RationalCut} {q : ℚ} :
    ratLe x q ↔ ∀ r : ℚ, q < r → ratLt x r := by rfl

/-- Existential closure characterization of `ltRat q x`. -/
theorem ltRat_iff_exists_lt_leRat {q : ℚ} {x : RationalCut} :
    ltRat q x ↔ ∃ r : ℚ, q < r ∧ leRat r x :=
  RationalLowercut.mem_iff_exists_lt_mem_closure

/-- Existential closure characterization of `ratLt x q`. -/
theorem ratLt_iff_exists_ratLe_lt {x : RationalCut} {q : ℚ} :
    ratLt x q ↔ ∃ r : ℚ, r < q ∧ ratLe x r :=
  RationalUppercut.mem_iff_exists_mem_closure_lt

/-- Strict `ltRat q x` implies non-strict `leRat q x`. -/
theorem leRat_of_ltRat {q : ℚ} {x : RationalCut} (h : ltRat q x) : leRat q x :=
  x.lower.mem_closure_of_mem h

/-- Strict `ratLt x q` implies non-strict `ratLe x q`. -/
theorem ratLe_of_ratLt {x : RationalCut} {q : ℚ} (h : ratLt x q) : ratLe x q :=
  x.upper.mem_closure_of_mem h

/-- Monotonicity of `ltRat` under `≤` on `ℚ`. -/
theorem ltRat_of_le_of_ltRat {q r : ℚ} {x : RationalCut} (hqr : q ≤ r) (hr : ltRat r x) :
    ltRat q x := x.lower.mem_of_le hqr hr

/-- Monotonicity of `ltRat` under `<` on `ℚ`. -/
theorem ltRat_of_lt_of_ltRat {q r : ℚ} {x : RationalCut} (hqr : q < r) (hr : ltRat r x) :
    ltRat q x := x.lower.mem_of_lt hqr hr

/-- Monotonicity of `leRat` under `≤` on `ℚ`. -/
theorem leRat_of_le_of_leRat {q r : ℚ} {x : RationalCut} (hqr : q ≤ r) (hr : leRat r x) :
    leRat q x := x.lower.closure.lower hqr hr

/-- Transitivity from `q < r` and `r ≤ x` to `q < x`. -/
theorem ltRat_of_lt_of_leRat {q r : ℚ} {x : RationalCut} (hqr : q < r) (hr : leRat r x) :
    ltRat q x := x.lower.mem_of_lt_mem_closure hqr hr

/-- Monotonicity of `ratLt` under `≤` on `ℚ`. -/
theorem ratLt_of_ratLt_of_le {x : RationalCut} {q r : ℚ} (hq : ratLt x q) (hqr : q ≤ r) :
    ratLt x r := x.upper.mem_of_le hqr hq

/-- Monotonicity of `ratLt` under `<` on `ℚ`. -/
theorem ratLt_of_ratLt_of_lt {x : RationalCut} {q r : ℚ} (hq : ratLt x q) (hqr : q < r) :
    ratLt x r := x.upper.mem_of_gt hqr hq

/-- Monotonicity of `ratLe` under `≤` on `ℚ`. -/
theorem ratLe_of_ratLe_of_le {x : RationalCut} {q r : ℚ} (hq : ratLe x q) (hqr : q ≤ r) :
    ratLe x r := x.upper.closure.upper hqr hq

/-- Transitivity from `x ≤ q` and `q < r` to `x < r`. -/
theorem ratLt_of_ratLe_of_lt {x : RationalCut} {q r : ℚ} (hq : ratLe x q) (hqr : q < r) :
    ratLt x r := x.upper.mem_of_mem_closure_lt hq hqr

/-- `q ≤ x` is incompatible with `x < q`. -/
theorem not_ratLt_of_leRat {q : ℚ} {x : RationalCut} (hq : leRat q x) : ¬ ratLt x q := by
  intro hlt
  obtain ⟨r, hrq, hr⟩ := x.upper.downwardsOpen q hlt
  exact lt_irrefl r (x.disjoint r (ltRat_of_lt_of_leRat hrq hq) r hr)

/-- `x ≤ q` is incompatible with `q < x`. -/
theorem not_ltRat_of_ratLe {x : RationalCut} {q : ℚ} (hq : ratLe x q) : ¬ ltRat q x := by
  intro hlt
  obtain ⟨r, hqr, hr⟩ := x.lower.upwardsOpen q hlt
  exact lt_irrefl r (x.disjoint r hr r (ratLt_of_ratLe_of_lt hq hqr))

/-- `q < x` is incompatible with `x ≤ q`. -/
theorem not_ratLe_of_ltRat {q : ℚ} {x : RationalCut} (hq : ltRat q x) : ¬ ratLe x q :=
  fun h ↦ not_ltRat_of_ratLe h hq

/-- `x < q` is incompatible with `q ≤ x`. -/
theorem not_leRat_of_ratLt {x : RationalCut} {q : ℚ} (hq : ratLt x q) : ¬ leRat q x :=
  fun h ↦ not_ratLt_of_leRat h hq

/-- If `q < x` and `x < r`, then `q < r`. -/
theorem lt_of_ltRat_of_ratLt {q r : ℚ} {x : RationalCut} (hq : ltRat q x) (hr : ratLt x r) :
    q < r := x.disjoint q hq r hr

/-- If `q ≤ x` and `x ≤ r`, then `q ≤ r`. -/
theorem le_of_leRat_of_ratLe {q r : ℚ} {x : RationalCut} (hq : leRat q x) (hr : ratLe x r) :
    q ≤ r := by
  rcases le_or_gt q r with hqr | hrq
  · exact hqr
  · have hrs : r < (r + q) / 2 := by linarith
    have hsq : (r + q) / 2 < q := by linarith
    exact False.elim (lt_irrefl _ (lt_of_ltRat_of_ratLt
      (ltRat_of_lt_of_leRat hsq hq) (ratLt_of_ratLe_of_lt hr hrs)))

/-- If `q < x` and `x ≤ r`, then `q ≤ r`. -/
theorem le_of_ltRat_of_ratLe {q r : ℚ} {x : RationalCut} (hq : ltRat q x) (hr : ratLe x r) :
    q ≤ r := le_of_leRat_of_ratLe (leRat_of_ltRat hq) hr

/-- If `q ≤ x` and `x < r`, then `q ≤ r`. -/
theorem le_of_leRat_of_ratLt {q r : ℚ} {x : RationalCut} (hq : leRat q x) (hr : ratLt x r) :
    q ≤ r := le_of_leRat_of_ratLe hq (ratLe_of_ratLt hr)

/-- If `q < x` and `x ≤ r`, then `q < r`. -/
theorem lt_of_ltRat_of_ratLe {q r : ℚ} {x : RationalCut} (hq : ltRat q x) (hr : ratLe x r) :
    q < r := by
  obtain ⟨s, hqs, hs⟩ := x.lower.upwardsOpen q hq
  exact lt_of_lt_of_le hqs (le_of_ltRat_of_ratLe hs hr)

/-- If `q ≤ x` and `x < r`, then `q < r`. -/
theorem lt_of_leRat_of_ratLt {q r : ℚ} {x : RationalCut} (hq : leRat q x) (hr : ratLt x r) :
    q < r := by
  obtain ⟨s, hsr, hs⟩ := x.upper.downwardsOpen r hr
  exact lt_of_le_of_lt (le_of_leRat_of_ratLt hq hs) hsr

/-! #### Canonical cuts, intervals, and negation -/

/-- Embedding of a rational number `q : ℚ` as a point `RationalCut`. -/
def ofRat (q : ℚ) : RationalCut :=
  mk (RationalLowercut.ofRat q) (RationalUppercut.ofRat q) fun _ ha _ hb ↦
    lt_trans (RationalLowercut.mem_ofRat_iff.mp ha) (RationalUppercut.mem_ofRat_iff.mp hb)

/-- Lowercut of `ofRat q`. -/
@[simp]
theorem lower_ofRat (q : ℚ) : (ofRat q).lower = RationalLowercut.ofRat q := by rfl

/-- Uppercut of `ofRat q`. -/
@[simp]
theorem upper_ofRat (q : ℚ) : (ofRat q).upper = RationalUppercut.ofRat q := by rfl

/-- `ltRat p (ofRat q)` holds iff `p < q`. -/
theorem ltRat_ofRat_iff {p q : ℚ} : ltRat p (ofRat q) ↔ p < q := by rfl

/-- `leRat p (ofRat q)` holds iff `p ≤ q`. -/
theorem leRat_ofRat_iff {p q : ℚ} : leRat p (ofRat q) ↔ p ≤ q := by simp

/-- `ratLt (ofRat q) r` holds iff `q < r`. -/
theorem ratLt_ofRat_iff {q r : ℚ} : ratLt (ofRat q) r ↔ q < r := by rfl

/-- `ratLe (ofRat q) r` holds iff `q ≤ r`. -/
theorem ratLe_ofRat_iff {q r : ℚ} : ratLe (ofRat q) r ↔ q ≤ r := by simp

/-- `ofRat : ℚ → RationalCut` is injective. -/
theorem ofRat_injective : Function.Injective ofRat := fun _ _ h ↦
  RationalLowercut.ofRat_injective (by simpa using congrArg lower h)

/-- Equality `ofRat p = ofRat q` is equivalent to `p = q`. -/
@[simp]
theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q := ofRat_injective.eq_iff

/-- Closed rational interval `[a, b]` represented as a `RationalCut` whenever `a ≤ b`. -/
def interval (a b : ℚ) (hab : a ≤ b) : RationalCut :=
  mk (RationalLowercut.ofRat a) (RationalUppercut.ofRat b) fun _ hp _ hq ↦
    lt_of_lt_of_le (RationalLowercut.mem_ofRat_iff.mp hp)
      (hab.trans (RationalUppercut.mem_ofRat_iff.mp hq).le)

/-- Lowercut of `interval a b hab`. -/
@[simp]
theorem lower_interval (a b : ℚ) (hab : a ≤ b) :
    (interval a b hab).lower = RationalLowercut.ofRat a := by rfl

/-- Uppercut of `interval a b hab`. -/
@[simp]
theorem upper_interval (a b : ℚ) (hab : a ≤ b) :
    (interval a b hab).upper = RationalUppercut.ofRat b := by rfl

/-- The degenerate interval `[q, q]` coincides with `ofRat q`. -/
@[simp]
theorem interval_self (q : ℚ) : interval q q le_rfl = ofRat q := by rfl

/-- `ltRat p (interval a b hab)` holds iff `p < a`. -/
theorem ltRat_interval_iff {a b p : ℚ} {hab : a ≤ b} :
    ltRat p (interval a b hab) ↔ p < a := by rfl

/-- `leRat p (interval a b hab)` holds iff `p ≤ a`. -/
theorem leRat_interval_iff {a b p : ℚ} {hab : a ≤ b} :
    leRat p (interval a b hab) ↔ p ≤ a := by simp

/-- `ratLt (interval a b hab) q` holds iff `b < q`. -/
theorem ratLt_interval_iff {a b q : ℚ} {hab : a ≤ b} :
    ratLt (interval a b hab) q ↔ b < q := by rfl

/-- `ratLe (interval a b hab) q` holds iff `b ≤ q`. -/
theorem ratLe_interval_iff {a b q : ℚ} {hab : a ≤ b} :
    ratLe (interval a b hab) q ↔ b ≤ q := by simp

/-- The uninformative (extended `(-∞, +∞)`) `RationalCut` with empty lowercut and uppercut. -/
def empty : RationalCut :=
  mk RationalLowercut.empty RationalUppercut.empty
    fun _ ha _ _ ↦ False.elim (RationalLowercut.mem_empty_iff.mp ha)

/-- Lowercut of `empty`. -/
@[simp]
theorem lower_empty : empty.lower = RationalLowercut.empty := by rfl

/-- Uppercut of `empty`. -/
@[simp]
theorem upper_empty : empty.upper = RationalUppercut.empty := by rfl

/-- No rational satisfies `ltRat q empty`. -/
theorem ltRat_empty_iff {q : ℚ} : ltRat q empty ↔ False := by rfl

/-- No rational satisfies `leRat q empty`. -/
theorem leRat_empty_iff {q : ℚ} : leRat q empty ↔ False := by simp

/-- No rational satisfies `ratLt empty q`. -/
theorem ratLt_empty_iff {q : ℚ} : ratLt empty q ↔ False := by rfl

/-- No rational satisfies `ratLe empty q`. -/
theorem ratLe_empty_iff {q : ℚ} : ratLe empty q ↔ False := by simp

/-- Negation on `RationalCut`, exchanging and negating lowercut and uppercut via `negEquiv`. -/
def neg (x : RationalCut) : RationalCut :=
  mk (RationalLowercut.negEquiv.symm x.upper) (RationalLowercut.negEquiv x.lower)
    (fun a ha b hb ↦ neg_lt_neg_iff.mp (x.disjoint (-b)
      (RationalLowercut.mem_negEquiv_iff.mp hb) (-a)
      (RationalLowercut.mem_negEquiv_symm_iff.mp ha)))

/-- Definitional expansion of `RationalCut.neg`. -/
theorem neg_def (x : RationalCut) :
    x.neg = mk (RationalLowercut.negEquiv.symm x.upper) (RationalLowercut.negEquiv x.lower)
      (fun a ha b hb ↦ neg_lt_neg_iff.mp (x.disjoint (-b)
        (RationalLowercut.mem_negEquiv_iff.mp hb) (-a)
        (RationalLowercut.mem_negEquiv_symm_iff.mp ha))) := by rfl

/-- Lowercut of `x.neg` is `RationalLowercut.negEquiv.symm x.upper`. -/
@[simp]
theorem lower_neg (x : RationalCut) :
    x.neg.lower = RationalLowercut.negEquiv.symm x.upper := by rfl

/-- Uppercut of `x.neg` is `RationalLowercut.negEquiv x.lower`. -/
@[simp]
theorem upper_neg (x : RationalCut) :
    x.neg.upper = RationalLowercut.negEquiv x.lower := by rfl

/-- Negation on `RationalCut` is an involution. -/
@[simp]
theorem neg_neg (x : RationalCut) : x.neg.neg = x := by ext <;> simp

/-- `ltRat q x.neg` holds iff `ratLt x (-q)`. -/
theorem ltRat_neg_iff {q : ℚ} {x : RationalCut} : ltRat q x.neg ↔ ratLt x (-q) := by rfl

/-- `leRat q x.neg` holds iff `ratLe x (-q)`. -/
theorem leRat_neg_iff {q : ℚ} {x : RationalCut} : leRat q x.neg ↔ ratLe x (-q) := by simp

/-- `ratLt x.neg q` holds iff `ltRat (-q) x`. -/
theorem ratLt_neg_iff {x : RationalCut} {q : ℚ} : ratLt x.neg q ↔ ltRat (-q) x := by rfl

/-- `ratLe x.neg q` holds iff `leRat (-q) x`. -/
theorem ratLe_neg_iff {x : RationalCut} {q : ℚ} : ratLe x.neg q ↔ leRat (-q) x := by simp

/-- Negation sends `ofRat q` to `ofRat (-q)`. -/
@[simp]
theorem neg_ofRat (q : ℚ) : (ofRat q).neg = ofRat (-q) := by ext <;> simp

/-- Negation sends `interval a b hab` to `interval (-b) (-a) (neg_le_neg hab)`. -/
theorem neg_interval (a b : ℚ) (hab : a ≤ b) :
    (interval a b hab).neg = interval (-b) (-a) (neg_le_neg hab) := by ext <;> simp

/-- Negation fixes `empty`. -/
@[simp]
theorem neg_empty : empty.neg = empty := by ext <;> simp

/-- `RationalCut.neg` is injective. -/
theorem neg_injective : Function.Injective neg := fun x y h ↦
  calc x = x.neg.neg := (neg_neg x).symm
    _ = y.neg.neg := by rw [h]
    _ = y := neg_neg y

/-- Equality `x.neg = y.neg` is equivalent to `x = y`. -/
@[simp]
theorem neg_inj {x y : RationalCut} : x.neg = y.neg ↔ x = y := neg_injective.eq_iff

/-! #### Locatedness and non-vacuity witnesses -/

/-- A `RationalCut` is located (sharp) when `p < q` implies `p < x` or `x < q`. -/
def IsLocated (x : RationalCut) : Prop := ∀ p q : ℚ, p < q → ltRat p x ∨ ratLt x q

/-- Definitional expansion of `RationalCut.IsLocated`. -/
theorem isLocated_def :
    IsLocated = fun x : RationalCut ↦ ∀ p q : ℚ, p < q → ltRat p x ∨ ratLt x q := by rfl

/-- Equivalence characterization of `RationalCut.IsLocated`. -/
theorem isLocated_iff (x : RationalCut) :
    x.IsLocated ↔ ∀ p q : ℚ, p < q → ltRat p x ∨ ratLt x q := by rfl

/-- Every rational point cut `ofRat r` is located. -/
theorem isLocated_ofRat (r : ℚ) : (ofRat r).IsLocated := by
  intro p q hpq
  rcases lt_or_ge p r with hpr | hrp
  · exact Or.inl (ltRat_ofRat_iff.mpr hpr)
  · exact Or.inr (ratLt_ofRat_iff.mpr (lt_of_le_of_lt hrp hpq))

/-- Every rational point cut `ofRat q` is distinct from `empty`. -/
theorem ofRat_ne_empty (q : ℚ) : ofRat q ≠ empty := fun h ↦
  RationalLowercut.ofRat_ne_empty q (by simpa using congrArg lower h)

/-- Concrete separation witness `ofRat 0 ≠ empty`. -/
theorem ofRat_zero_ne_empty : ofRat 0 ≠ empty := ofRat_ne_empty 0

/-- Concrete comparison witness `ltRat 0 (ofRat 1)`. -/
theorem ltRat_zero_ofRat_one : ltRat 0 (ofRat 1) := by simp

/-- Concrete comparison witness `ratLt (ofRat 0) 1`. -/
theorem ratLt_one_ofRat_zero : ratLt (ofRat 0) 1 := by simp

/-- Concrete non-membership witness `¬ ltRat 1 (ofRat 0)`. -/
theorem not_ltRat_one_ofRat_zero : ¬ ltRat 1 (ofRat 0) := by simp

/-- Concrete witness of a bounded, non-located proper interval cut `[0, 1]`. -/
theorem exists_proper_interval_cut :
    ∃ x : RationalCut,
      x.lower.IsLowerReal ∧ x.upper.IsUpperReal ∧
        leRat 0 x ∧ ratLe x 1 ∧ ¬ ltRat 0 x ∧ ¬ ratLt x 1 ∧ ¬ x.IsLocated := by
  refine ⟨interval 0 1 (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lower_interval]; exact RationalLowercut.isLowerReal_ofRat 0
  · rw [upper_interval]; exact RationalUppercut.isUpperReal_ofRat 1
  · simp
  · simp
  · simp
  · simp
  · intro hloc
    rcases hloc (1 / 3) (2 / 3) (by norm_num) with h | h
    · exact absurd (ltRat_interval_iff.mp h) (by norm_num)
    · exact absurd (ratLt_interval_iff.mp h) (by norm_num)

instance instInhabited : Inhabited RationalCut := ⟨empty⟩

instance instNontrivial : Nontrivial RationalCut := ⟨⟨ofRat 0, empty, ofRat_zero_ne_empty⟩⟩

end RationalCut

end Order
