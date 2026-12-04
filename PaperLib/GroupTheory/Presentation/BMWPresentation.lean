module

public import PaperLib.GroupTheory.Presentation.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Burger--Mozes--Wise Presentations, Positive Presentations, and Reducibility

Foundations of Burger--Mozes--Wise (BMW) group presentations on a bipartite generator alphabet
`A ⊕ X` (Caprace 2019, Def. 4.1 & Prop. 4.2), positive and balanced positive presentations,
relator cardinality, and virtual direct-product decompositions:

1. **Signed generator and square-relator words**: `Group.bmwSignedGenA`, `Group.bmwSignedGenX`,
   `Group.bmwSquareRel`, `Group.bmwOrderTwoGensA`, `Group.bmwOrderTwoGensX`,
   `Group.BMWSignedLetter`, `Group.BMWSignedLetter.inv`, `Group.BMWSignedLetter.card_eq`, and
   `Group.bmwSquareWord` on `FreeGroup (A ⊕ X)`.
2. **BMW, positive, and balanced positive presentations**: `Group.bmwOrderTwoRelators`,
   `Group.IsBMWPresentation`, `Group.IsPositivePresentation`,
   `Group.IsPositiveBMWPresentation`, and `Group.IsBalancedPositiveBMWPresentation`.
3. **Structural consequences of positivity**: `Group.not_sq_mem_of_isPositivePresentation`,
   `Group.bmwOrderTwoRelators_eq_empty_of_isPositive`,
   `Group.bmwOrderTwoRelators_eq_empty_of_isPositiveBMW`,
   `Group.bmwOrderTwoGensA_eq_empty_of_isPositive`,
   `Group.bmwOrderTwoGensX_eq_empty_of_isPositive`,
   `Group.positive_square_sign_constraints`, `Group.card_eq_mul_of_isPositiveBMWPresentation`,
   `Group.bmwSquareRel_eq_balanced_of_isBalancedPositiveBMWPresentation`, and
   `Group.bmwSquareRel_signs_ne_of_isBalancedPositiveBMWPresentation`.
4. **Reducibility and witnesses**: `Group.IsVirtuallyNontrivialDirectProduct`, balanced commutator
   witness `Group.bmwCommRelators` (`Group.isBalancedPositiveBMWPresentation_bmwCommRelators`,
   `Group.isPositiveBMWPresentation_bmwCommRelators`,
   `Group.isVirtuallyNontrivialDirectProduct_presentedGroup_bmwCommRelators`), order-two BMW
   witness `Group.bmwZ2ProdZ2Relators` (`Group.isBMWPresentation_bmwZ2ProdZ2Relators`,
   `Group.bmwOrderTwoRelators_bmwZ2ProdZ2Relators_nonempty`), Klein-bottle unbalanced positive BMW
   counterexample `Group.bmwKleinRelators` (`Group.isPositiveBMWPresentation_bmwKleinRelators`,
   `Group.exists_isPositiveBMWPresentation_not_balanced`,
   `Group.not_forall_balanced_of_isPositiveBMWPresentation`), and negative witnesses
   `Group.not_isBMWPresentation_empty`, `Group.not_isBMWPresentation_bmwNonUniqueCornerRelators₁`,
   and `Group.not_isBMWPresentation_bmwNonUniqueCornerRelators₂`.

## Main declarations

* `Group.bmwSignedGenA`, `Group.bmwSignedGenX`, `Group.bmwSquareRel`
* `Group.bmwOrderTwoGensA`, `Group.bmwOrderTwoGensX`, `Group.BMWSignedLetter`,
  `Group.BMWSignedLetter.inv`, `Group.BMWSignedLetter.inv_inv`, `Group.BMWSignedLetter.card_eq`,
  `Group.bmwSquareWord`
* `Group.bmwOrderTwoRelators`, `Group.IsBMWPresentation`, `Group.IsPositivePresentation`,
  `Group.IsPositiveBMWPresentation`, `Group.IsBalancedPositiveBMWPresentation`
* `Group.not_sq_mem_of_isPositivePresentation`, `Group.bmwOrderTwoRelators_eq_empty_of_isPositive`,
  `Group.bmwOrderTwoRelators_eq_empty_of_isPositiveBMW`,
  `Group.bmwOrderTwoGensA_eq_empty_of_isPositive`,
  `Group.bmwOrderTwoGensX_eq_empty_of_isPositive`,
  `Group.positive_square_sign_constraints`,
  `Group.card_eq_mul_of_isPositiveBMWPresentation`,
  `Group.bmwSquareRel_eq_balanced_of_isBalancedPositiveBMWPresentation`,
  `Group.bmwSquareRel_signs_ne_of_isBalancedPositiveBMWPresentation`
* `Group.IsVirtuallyNontrivialDirectProduct`, `Group.bmwCommRelators`,
  `Group.isBalancedPositiveBMWPresentation_bmwCommRelators`,
  `Group.isPositiveBMWPresentation_bmwCommRelators`,
  `Group.isVirtuallyNontrivialDirectProduct_presentedGroup_bmwCommRelators`,
  `Group.bmwZ2ProdZ2Relators`, `Group.isBMWPresentation_bmwZ2ProdZ2Relators`,
  `Group.bmwOrderTwoRelators_bmwZ2ProdZ2Relators_nonempty`,
  `Group.bmwKleinRelators`, `Group.isPositiveBMWPresentation_bmwKleinRelators`,
  `Group.exists_isPositiveBMWPresentation_not_balanced`,
  `Group.not_forall_balanced_of_isPositiveBMWPresentation`, `Group.not_isBMWPresentation_empty`,
  `Group.bmwNonUniqueCornerRelators₁`, `Group.not_isBMWPresentation_bmwNonUniqueCornerRelators₁`,
  `Group.bmwNonUniqueCornerRelators₂`, `Group.not_isBMWPresentation_bmwNonUniqueCornerRelators₂`
-/

public section

namespace Group

/-! ### 1. Signed Generators, Involutive Alphabets, and Square Relators on `A ⊕ X` -/

section Words

/-- The signed horizontal free-group generator `(Sum.inl a)^±1` in `FreeGroup (A ⊕ X)`,
taking `FreeGroup.of (Sum.inl a)` when `s = true` and `(FreeGroup.of (Sum.inl a))⁻¹` when
`s = false`. -/
@[expose]
def bmwSignedGenA {A X : Type*} (a : A) (s : Bool) : FreeGroup (A ⊕ X) :=
  if s then FreeGroup.of (Sum.inl a) else (FreeGroup.of (Sum.inl a))⁻¹

/-- Definitional expansion of `Group.bmwSignedGenA`. -/
lemma bmwSignedGenA_def {A X : Type*} (a : A) (s : Bool) :
    bmwSignedGenA (X := X) a s =
      if s then FreeGroup.of (Sum.inl a) else (FreeGroup.of (Sum.inl a))⁻¹ := rfl

/-- Evaluation of `Group.bmwSignedGenA` for positive sign `true`. -/
@[simp, grind =]
lemma bmwSignedGenA_true {A X : Type*} (a : A) :
    bmwSignedGenA (X := X) a true = FreeGroup.of (Sum.inl a) := rfl

/-- Evaluation of `Group.bmwSignedGenA` for negative sign `false`. -/
@[simp, grind =]
lemma bmwSignedGenA_false {A X : Type*} (a : A) :
    bmwSignedGenA (X := X) a false = (FreeGroup.of (Sum.inl a))⁻¹ := rfl

/-- The signed vertical free-group generator `(Sum.inr x)^±1` in `FreeGroup (A ⊕ X)`,
taking `FreeGroup.of (Sum.inr x)` when `s = true` and `(FreeGroup.of (Sum.inr x))⁻¹` when
`s = false`. -/
@[expose]
def bmwSignedGenX {A X : Type*} (x : X) (s : Bool) : FreeGroup (A ⊕ X) :=
  if s then FreeGroup.of (Sum.inr x) else (FreeGroup.of (Sum.inr x))⁻¹

/-- Definitional expansion of `Group.bmwSignedGenX`. -/
lemma bmwSignedGenX_def {A X : Type*} (x : X) (s : Bool) :
    bmwSignedGenX (A := A) x s =
      if s then FreeGroup.of (Sum.inr x) else (FreeGroup.of (Sum.inr x))⁻¹ := rfl

/-- Evaluation of `Group.bmwSignedGenX` for positive sign `true`. -/
@[simp, grind =]
lemma bmwSignedGenX_true {A X : Type*} (x : X) :
    bmwSignedGenX (A := A) x true = FreeGroup.of (Sum.inr x) := rfl

/-- Evaluation of `Group.bmwSignedGenX` for negative sign `false`. -/
@[simp, grind =]
lemma bmwSignedGenX_false {A X : Type*} (x : X) :
    bmwSignedGenX (A := A) x false = (FreeGroup.of (Sum.inr x))⁻¹ := rfl

/-- The four-letter square relator `a^sa * x^sx * a'^sa' * x'^sx'` in `FreeGroup (A ⊕ X)`. -/
@[expose]
def bmwSquareRel {A X : Type*} (a a' : A) (sa sa' : Bool) (x x' : X) (sx sx' : Bool) :
    FreeGroup (A ⊕ X) :=
  bmwSignedGenA a sa * bmwSignedGenX x sx * bmwSignedGenA a' sa' * bmwSignedGenX x' sx'

/-- Definitional expansion of `Group.bmwSquareRel`. -/
lemma bmwSquareRel_def {A X : Type*} (a a' : A) (sa sa' : Bool) (x x' : X) (sx sx' : Bool) :
    bmwSquareRel a a' sa sa' x x' sx sx' =
      bmwSignedGenA a sa * bmwSignedGenX x sx * bmwSignedGenA a' sa' * bmwSignedGenX x' sx' :=
  rfl

/-- The subset `A' ⊆ A` of horizontal generators whose square `(FreeGroup.of (Sum.inl a)) ^ 2`
belongs to `R`. -/
@[expose]
def bmwOrderTwoGensA {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) : Set A :=
  {a : A | (FreeGroup.of (Sum.inl a)) ^ 2 ∈ R}

/-- Definitional expansion of `Group.bmwOrderTwoGensA`. -/
lemma bmwOrderTwoGensA_def {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) :
    bmwOrderTwoGensA R = {a : A | (FreeGroup.of (Sum.inl a)) ^ 2 ∈ R} := rfl

/-- Membership characterization for `Group.bmwOrderTwoGensA`. -/
@[simp, grind =]
theorem mem_bmwOrderTwoGensA_iff {A X : Type*} {R : Set (FreeGroup (A ⊕ X))} {a : A} :
    a ∈ bmwOrderTwoGensA R ↔ (FreeGroup.of (Sum.inl a)) ^ 2 ∈ R := Iff.rfl

/-- The subset `X' ⊆ X` of vertical generators whose square `(FreeGroup.of (Sum.inr x)) ^ 2`
belongs to `R`. -/
@[expose]
def bmwOrderTwoGensX {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) : Set X :=
  {x : X | (FreeGroup.of (Sum.inr x)) ^ 2 ∈ R}

/-- Definitional expansion of `Group.bmwOrderTwoGensX`. -/
lemma bmwOrderTwoGensX_def {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) :
    bmwOrderTwoGensX R = {x : X | (FreeGroup.of (Sum.inr x)) ^ 2 ∈ R} := rfl

/-- Membership characterization for `Group.bmwOrderTwoGensX`. -/
@[simp, grind =]
theorem mem_bmwOrderTwoGensX_iff {A X : Type*} {R : Set (FreeGroup (A ⊕ X))} {x : X} :
    x ∈ bmwOrderTwoGensX R ↔ (FreeGroup.of (Sum.inr x)) ^ 2 ∈ R := Iff.rfl

/-- The involutive directed-edge alphabet associated to a generator set `S` with order-two
subset `S' ⊆ S`: elements of `S \ S'` appear with both signs `true` and `false`, while elements
of `S'` appear only with sign `true`. -/
@[ext]
structure BMWSignedLetter {S : Type*} (S' : Set S) : Type _ where
  /-- The underlying generator in `S`. -/
  gen : S
  /-- The sign (`true` for `+1`, `false` for `-1`). -/
  sign : Bool
  /-- Order-two generators in `S'` carry only the positive sign `true`. -/
  sign_of_mem : gen ∈ S' → sign = true

namespace BMWSignedLetter

/-- Construct a positively signed letter in `Group.BMWSignedLetter S'`. -/
@[expose]
def mkPos {S : Type*} {S' : Set S} (s : S) : BMWSignedLetter S' :=
  ⟨s, true, fun _ ↦ rfl⟩

/-- Construct a signed letter from an element outside `S'`. -/
@[expose]
def mkOfNotMem {S : Type*} {S' : Set S} (s : S) (hs : s ∉ S') (b : Bool) :
    BMWSignedLetter S' :=
  ⟨s, b, fun h ↦ False.elim (hs h)⟩

/-- The canonical involution on `Group.BMWSignedLetter S'`, fixing order-two letters `t ∈ S'`
and flipping the sign of letters `t ∉ S'`. -/
@[expose]
noncomputable def inv {S : Type*} {S' : Set S} (u : BMWSignedLetter S') :
    BMWSignedLetter S' where
  gen := u.gen
  sign := by classical exact if u.gen ∈ S' then true else !u.sign
  sign_of_mem := fun h ↦ by classical simp [h]

/-- The involution preserves the underlying generator in `S`. -/
@[simp, grind =]
theorem inv_gen {S : Type*} {S' : Set S} (u : BMWSignedLetter S') :
    u.inv.gen = u.gen := rfl

/-- The involution fixes letters whose underlying generator belongs to `S'`. -/
theorem inv_of_mem {S : Type*} {S' : Set S} {u : BMWSignedLetter S'} (h : u.gen ∈ S') :
    u.inv = u := by
  classical
  ext
  · rfl
  · change (if u.gen ∈ S' then true else !u.sign) = u.sign
    split_ifs
    exact (u.sign_of_mem h).symm

/-- On letters outside `S'`, the involution flips the boolean sign. -/
@[simp, grind =]
theorem inv_sign_of_notMem {S : Type*} {S' : Set S} {u : BMWSignedLetter S'} (h : u.gen ∉ S') :
    u.inv.sign = !u.sign := by
  classical
  change (if u.gen ∈ S' then true else !u.sign) = !u.sign
  split_ifs
  rfl

/-- On letters outside `S'`, `u.inv` equals `mkOfNotMem u.gen h (!u.sign)`. -/
theorem inv_of_notMem {S : Type*} {S' : Set S} {u : BMWSignedLetter S'} (h : u.gen ∉ S') :
    u.inv = mkOfNotMem u.gen h (!u.sign) :=
  BMWSignedLetter.ext rfl (inv_sign_of_notMem h)

/-- `Group.BMWSignedLetter.inv` is an involution. -/
@[simp, grind =]
theorem inv_inv {S : Type*} {S' : Set S} (u : BMWSignedLetter S') :
    u.inv.inv = u := by
  by_cases h : u.gen ∈ S'
  · rw [inv_of_mem h, inv_of_mem h]
  · ext
    · rfl
    · rw [inv_sign_of_notMem (by simpa using h), inv_sign_of_notMem h, Bool.not_not]

/-- `Group.BMWSignedLetter.inv` is injective. -/
theorem inv_injective {S : Type*} {S' : Set S} :
    Function.Injective (inv (S' := S')) :=
  Function.Involutive.injective inv_inv

/-- When `S' = ∅`, `Group.BMWSignedLetter ∅` is canonically equivalent to `S × Bool`. -/
@[expose]
def equivProdBoolOfEmpty {S : Type*} : BMWSignedLetter (∅ : Set S) ≃ S × Bool where
  toFun u := (u.gen, u.sign)
  invFun p := ⟨p.1, p.2, fun h ↦ False.elim h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `equivProdBoolOfEmpty`, `BMWSignedLetter.inv` flips the sign. -/
@[simp, grind =]
theorem equivProdBoolOfEmpty_inv {S : Type*} (u : BMWSignedLetter (∅ : Set S)) :
    equivProdBoolOfEmpty u.inv = (u.gen, !u.sign) := by
  rw [equivProdBoolOfEmpty, Equiv.coe_fn_mk, inv_gen, inv_sign_of_notMem (Set.notMem_empty u.gen)]

instance instFinite {S : Type*} (S' : Set S) [Finite S] : Finite (BMWSignedLetter S') :=
  Finite.of_injective (fun u : BMWSignedLetter S' ↦ (u.gen, u.sign)) fun _ _ h ↦
    BMWSignedLetter.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- For finite `S`, the directed-edge alphabet `Group.BMWSignedLetter S'` has cardinality
`2 * Nat.card {t : S // t ∉ S'} + Nat.card S'`. -/
theorem card_eq {S : Type*} (S' : Set S) [Finite S] :
    Nat.card (BMWSignedLetter S') = 2 * Nat.card {t : S // t ∉ S'} + Nat.card S' := by
  classical
  let e : BMWSignedLetter S' ≃ ({t : S // t ∉ S'} × Bool) ⊕ S' :=
    { toFun := fun u ↦ if h : u.gen ∈ S' then Sum.inr ⟨u.gen, h⟩
        else Sum.inl (⟨u.gen, h⟩, u.sign)
      invFun := fun
        | Sum.inl (⟨t, ht⟩, b) => ⟨t, b, fun h ↦ False.elim (ht h)⟩
        | Sum.inr ⟨t, _⟩ => ⟨t, true, fun _ ↦ rfl⟩
      left_inv := fun u ↦ by
        dsimp only
        split_ifs with h
        · exact BMWSignedLetter.ext rfl (u.sign_of_mem h).symm
        · rfl
      right_inv := fun
        | Sum.inl (⟨t, ht⟩, b) => by simp [ht]
        | Sum.inr ⟨t, ht⟩ => by simp [ht] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm _ 2]

end BMWSignedLetter

/-- The four-letter square word in `FreeGroup (A ⊕ X)` determined by directed-edge letters
`u u' : BMWSignedLetter RA` and `v v' : BMWSignedLetter RX`. -/
@[expose]
def bmwSquareWord {A X : Type*} {RA : Set A} {RX : Set X}
    (u u' : BMWSignedLetter RA) (v v' : BMWSignedLetter RX) : FreeGroup (A ⊕ X) :=
  bmwSquareRel u.gen u'.gen u.sign u'.sign v.gen v'.gen v.sign v'.sign

/-- Definitional expansion of `Group.bmwSquareWord`. -/
lemma bmwSquareWord_def {A X : Type*} {RA : Set A} {RX : Set X}
    (u u' : BMWSignedLetter RA) (v v' : BMWSignedLetter RX) :
    bmwSquareWord u u' v v' =
      bmwSquareRel u.gen u'.gen u.sign u'.sign v.gen v'.gen v.sign v'.sign := rfl

end Words

/-! ### 2. BMW Presentations and Positive Presentations -/

section Definitions

/-- The subset `R₂ ⊆ R` of order-two relators `(FreeGroup.of t) ^ 2` in a relator set `R`. -/
@[expose]
def bmwOrderTwoRelators {S : Type*} (R : Set (FreeGroup S)) : Set (FreeGroup S) :=
  {r ∈ R | ∃ t : S, r = (FreeGroup.of t) ^ 2}

/-- Definitional expansion of `Group.bmwOrderTwoRelators`. -/
lemma bmwOrderTwoRelators_def {S : Type*} (R : Set (FreeGroup S)) :
    bmwOrderTwoRelators R = {r ∈ R | ∃ t : S, r = (FreeGroup.of t) ^ 2} := rfl

/-- Membership characterization for `Group.bmwOrderTwoRelators`. -/
@[simp, grind =]
theorem mem_bmwOrderTwoRelators_iff {S : Type*} {R : Set (FreeGroup S)} {r : FreeGroup S} :
    r ∈ bmwOrderTwoRelators R ↔ r ∈ R ∧ ∃ t : S, r = (FreeGroup.of t) ^ 2 := Iff.rfl

/-- A relator set `R ⊆ FreeGroup (A ⊕ X)` on finite bipartite alphabets `A, X` is a
**Burger--Mozes--Wise (BMW) presentation** if every relator is either an order-two generator
square `(FreeGroup.of t) ^ 2` or a four-letter square word `bmwSquareWord u u' v v'` over the
involutive directed-edge alphabets `BMWSignedLetter (bmwOrderTwoGensA R)` and
`BMWSignedLetter (bmwOrderTwoGensX R)`, and every incoming corner `(u, v)` completes uniquely via
one of the four cyclic/inverse square orientations. -/
@[expose]
def IsBMWPresentation {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) : Prop :=
  Finite A ∧ Finite X ∧
  (∀ r ∈ R, (∃ t : A ⊕ X, r = (FreeGroup.of t) ^ 2) ∨
    ∃ (u u' : BMWSignedLetter (bmwOrderTwoGensA R))
      (v v' : BMWSignedLetter (bmwOrderTwoGensX R)),
      r = bmwSquareWord u u' v v') ∧
  ∀ (u : BMWSignedLetter (bmwOrderTwoGensA R))
    (v : BMWSignedLetter (bmwOrderTwoGensX R)),
    ∃! p : BMWSignedLetter (bmwOrderTwoGensA R) × BMWSignedLetter (bmwOrderTwoGensX R),
      bmwSquareWord u p.1 v p.2 ∈ R ∨
      bmwSquareWord p.1 u p.2 v ∈ R ∨
      bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ R ∨
      bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ R

/-- Definitional expansion of `Group.IsBMWPresentation`. -/
lemma isBMWPresentation_def {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) :
    IsBMWPresentation R =
      (Finite A ∧ Finite X ∧
      (∀ r ∈ R, (∃ t : A ⊕ X, r = (FreeGroup.of t) ^ 2) ∨
        ∃ (u u' : BMWSignedLetter (bmwOrderTwoGensA R))
          (v v' : BMWSignedLetter (bmwOrderTwoGensX R)),
          r = bmwSquareWord u u' v v') ∧
      ∀ (u : BMWSignedLetter (bmwOrderTwoGensA R))
        (v : BMWSignedLetter (bmwOrderTwoGensX R)),
        ∃! p : BMWSignedLetter (bmwOrderTwoGensA R) × BMWSignedLetter (bmwOrderTwoGensX R),
          bmwSquareWord u p.1 v p.2 ∈ R ∨
          bmwSquareWord p.1 u p.2 v ∈ R ∨
          bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ R ∨
          bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ R) := rfl

/-- A relator set `R ⊆ FreeGroup S` is **positive** if the reduced word of every relator `r ∈ R`
factors as a non-empty positive word followed by a non-empty negative word. -/
@[expose]
def IsPositivePresentation {S : Type*} (R : Set (FreeGroup S)) : Prop :=
  ∀ r ∈ R, ∃ (pos neg : List S), pos ≠ [] ∧ neg ≠ [] ∧
    ∀ [DecidableEq S],
      r.toWord = pos.map (fun s ↦ (s, true)) ++ neg.map (fun s ↦ (s, false))

/-- Definitional expansion of `Group.IsPositivePresentation`. -/
lemma isPositivePresentation_def {S : Type*} (R : Set (FreeGroup S)) :
    IsPositivePresentation R =
      (∀ r ∈ R, ∃ (pos neg : List S), pos ≠ [] ∧ neg ≠ [] ∧
        ∀ [DecidableEq S],
          r.toWord = pos.map (fun s ↦ (s, true)) ++ neg.map (fun s ↦ (s, false))) := rfl

/-- Every relator in a positive presentation decomposes as a product of a non-empty positive
free-group word and a non-empty negative free-group word. -/
theorem exists_mul_of_isPositivePresentation {S : Type*} {R : Set (FreeGroup S)}
    (hpos : IsPositivePresentation R) {r : FreeGroup S} (hr : r ∈ R) :
    ∃ (pos neg : List S), pos ≠ [] ∧ neg ≠ [] ∧
      r = FreeGroup.mk (pos.map fun s ↦ (s, true)) *
        FreeGroup.mk (neg.map fun s ↦ (s, false)) := by
  classical
  obtain ⟨pos, neg, hne₁, hne₂, hw⟩ := hpos r hr
  refine ⟨pos, neg, hne₁, hne₂, ?_⟩
  rw [← FreeGroup.mk_toWord (x := r), hw, FreeGroup.mul_mk]

/-- A relator set `R ⊆ FreeGroup (A ⊕ X)` is a **positive BMW presentation** if it is both a BMW
presentation and a positive presentation. -/
@[expose]
def IsPositiveBMWPresentation {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) : Prop :=
  IsBMWPresentation R ∧ IsPositivePresentation R

/-- Definitional expansion of `Group.IsPositiveBMWPresentation`. -/
lemma isPositiveBMWPresentation_def {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) :
    IsPositiveBMWPresentation R = (IsBMWPresentation R ∧ IsPositivePresentation R) := rfl

/-- A relator set `R ⊆ FreeGroup (A ⊕ X)` is a **balanced positive BMW presentation** if it is a
BMW presentation in which every relator has balanced positive-negative form
`bmwSquareRel a a' true false x x' true false`. -/
@[expose]
def IsBalancedPositiveBMWPresentation {A X : Type*} (R : Set (FreeGroup (A ⊕ X))) : Prop :=
  IsBMWPresentation R ∧
    ∀ r ∈ R, ∃ (a a' : A) (x x' : X), r = bmwSquareRel a a' true false x x' true false

/-- Definitional expansion of `Group.IsBalancedPositiveBMWPresentation`. -/
lemma isBalancedPositiveBMWPresentation_def {A X : Type*}
    (R : Set (FreeGroup (A ⊕ X))) :
    IsBalancedPositiveBMWPresentation R =
      (IsBMWPresentation R ∧
        ∀ r ∈ R, ∃ (a a' : A) (x x' : X), r = bmwSquareRel a a' true false x x' true false) :=
  rfl

end Definitions

/-! ### 3. Structural Properties of Positive and Balanced BMW Presentations -/

section PositiveStructure

private lemma toWord_bmwSignedGenA {A X : Type*} [DecidableEq (A ⊕ X)]
    (a : A) (s : Bool) :
    (bmwSignedGenA (X := X) a s).toWord = [(Sum.inl a, s)] := by
  cases s <;> rfl

private lemma toWord_bmwSignedGenX {A X : Type*} [DecidableEq (A ⊕ X)]
    (x : X) (s : Bool) :
    (bmwSignedGenX (A := A) x s).toWord = [(Sum.inr x, s)] := by
  cases s <;> rfl

private lemma toWord_bmwSquareRel {A X : Type*} [inst : DecidableEq (A ⊕ X)]
    (a a' : A) (sa sa' : Bool) (x x' : X) (sx sx' : Bool) :
    (bmwSquareRel a a' sa sa' x x' sx sx').toWord =
      [(Sum.inl a, sa), (Sum.inr x, sx), (Sum.inl a', sa'), (Sum.inr x', sx')] := by
  classical
  have hsub : inst = @instDecidableEqSum A X (Classical.decEq A) (Classical.decEq X) :=
    Subsingleton.elim _ _
  subst hsub
  rw [bmwSquareRel_def, FreeGroup.toWord_mul, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
    toWord_bmwSignedGenA, toWord_bmwSignedGenX, toWord_bmwSignedGenA, toWord_bmwSignedGenX]
  rfl

/-- Four-letter square words `Group.bmwSquareRel` determine all eight parameters injectively. -/
theorem bmwSquareRel_inj {A X : Type*}
    {a₁ a₁' a₂ a₂' : A} {sa₁ sa₁' sa₂ sa₂' : Bool}
    {x₁ x₁' x₂ x₂' : X} {sx₁ sx₁' sx₂ sx₂' : Bool}
    (h : bmwSquareRel a₁ a₁' sa₁ sa₁' x₁ x₁' sx₁ sx₁' =
      bmwSquareRel a₂ a₂' sa₂ sa₂' x₂ x₂' sx₂ sx₂') :
    a₁ = a₂ ∧ a₁' = a₂' ∧ sa₁ = sa₂ ∧ sa₁' = sa₂' ∧
      x₁ = x₂ ∧ x₁' = x₂' ∧ sx₁ = sx₂ ∧ sx₁' = sx₂' := by
  classical
  have hw := congrArg FreeGroup.toWord h
  rw [toWord_bmwSquareRel, toWord_bmwSquareRel] at hw
  simp only [List.cons.injEq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at hw
  rcases hw with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Group.bmwSquareWord` is injective in all four directed-edge arguments. -/
theorem bmwSquareWord_inj {A X : Type*} {RA : Set A} {RX : Set X}
    {u₁ u₁' u₂ u₂' : BMWSignedLetter RA} {v₁ v₁' v₂ v₂' : BMWSignedLetter RX}
    (h : bmwSquareWord u₁ u₁' v₁ v₁' = bmwSquareWord u₂ u₂' v₂ v₂') :
    u₁ = u₂ ∧ u₁' = u₂' ∧ v₁ = v₂ ∧ v₁' = v₂' := by
  obtain ⟨ha, ha', hsa, hsa', hx, hx', hsx, hsx'⟩ := bmwSquareRel_inj h
  exact ⟨BMWSignedLetter.ext ha hsa, BMWSignedLetter.ext ha' hsa',
    BMWSignedLetter.ext hx hsx, BMWSignedLetter.ext hx' hsx'⟩

/-- Every balanced positive BMW presentation is a positive BMW presentation. -/
theorem IsBalancedPositiveBMWPresentation.isPositiveBMWPresentation {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsBalancedPositiveBMWPresentation R) :
    IsPositiveBMWPresentation R := by
  refine ⟨hR.1, fun r hr ↦ ?_⟩
  obtain ⟨a, a', x, x', rfl⟩ := hR.2 r hr
  refine ⟨[Sum.inl a, Sum.inr x], [Sum.inl a', Sum.inr x'], by simp, by simp,
    fun [DecidableEq (A ⊕ X)] ↦ ?_⟩
  rw [toWord_bmwSquareRel]
  rfl

/-- No generator square `(FreeGroup.of t) ^ 2` can belong to a positive presentation. -/
theorem not_sq_mem_of_isPositivePresentation {S : Type*} {R : Set (FreeGroup S)}
    (hpos : IsPositivePresentation R) (t : S) :
    (FreeGroup.of t) ^ 2 ∉ R := by
  intro hr
  classical
  obtain ⟨pos, neg, _, hneg, hw⟩ := hpos _ hr
  have hw' := hw
  rw [FreeGroup.toWord_of_pow] at hw'
  obtain ⟨s, tl, rfl⟩ := List.exists_cons_of_ne_nil hneg
  have hmem : (s, false) ∈ List.replicate 2 (t, true) := by
    rw [hw']
    exact List.mem_append_right _ List.mem_cons_self
  simp at hmem

/-- The order-two relator set `R₂` of any positive presentation is empty. -/
theorem bmwOrderTwoRelators_eq_empty_of_isPositive {S : Type*} {R : Set (FreeGroup S)}
    (hpos : IsPositivePresentation R) :
    bmwOrderTwoRelators R = ∅ := by
  ext r
  simp only [mem_bmwOrderTwoRelators_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  rintro hr t rfl
  exact not_sq_mem_of_isPositivePresentation hpos t hr

/-- The order-two relator set `R₂` of any positive BMW presentation is empty. -/
theorem bmwOrderTwoRelators_eq_empty_of_isPositiveBMW {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hpos : IsPositiveBMWPresentation R) :
    bmwOrderTwoRelators R = ∅ :=
  bmwOrderTwoRelators_eq_empty_of_isPositive hpos.2

/-- The horizontal order-two generator set `A'` of any positive presentation is empty. -/
theorem bmwOrderTwoGensA_eq_empty_of_isPositive {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hpos : IsPositivePresentation R) :
    bmwOrderTwoGensA R = ∅ := by
  ext a
  simp only [mem_bmwOrderTwoGensA_iff, Set.mem_empty_iff_false, iff_false]
  exact not_sq_mem_of_isPositivePresentation hpos (Sum.inl a)

/-- The vertical order-two generator set `X'` of any positive presentation is empty. -/
theorem bmwOrderTwoGensX_eq_empty_of_isPositive {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hpos : IsPositivePresentation R) :
    bmwOrderTwoGensX R = ∅ := by
  ext x
  simp only [mem_bmwOrderTwoGensX_iff, Set.mem_empty_iff_false, iff_false]
  exact not_sq_mem_of_isPositivePresentation hpos (Sum.inr x)

/-- In any positive presentation on `A ⊕ X`, every four-letter square relator
`bmwSquareRel a a' sa sa' x x' sx sx' ∈ R` satisfies `sa = true`, `sx' = false`, and
`¬(sx = false ∧ sa' = true)`. -/
theorem positive_square_sign_constraints {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hpos : IsPositivePresentation R)
    {a a' : A} {sa sa' : Bool} {x x' : X} {sx sx' : Bool}
    (hr : bmwSquareRel a a' sa sa' x x' sx sx' ∈ R) :
    sa = true ∧ sx' = false ∧ ¬(sx = false ∧ sa' = true) := by
  classical
  obtain ⟨pos, neg, hpos_ne, hneg_ne, hw⟩ := hpos _ hr
  have hw' := hw
  rw [toWord_bmwSquareRel] at hw'
  obtain ⟨p₀, pos', rfl⟩ := List.exists_cons_of_ne_nil hpos_ne
  obtain ⟨n₀, neg', rfl⟩ := List.exists_cons_of_ne_nil hneg_ne
  simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hw'
  rcases hw' with ⟨⟨_, hsa⟩, htail⟩
  rcases pos' with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, pos''⟩⟩⟩
  · rcases neg' with _ | ⟨n₁, _ | ⟨n₂, _ | ⟨n₃, neg''⟩⟩⟩
    · simp at htail
    · simp at htail
    · simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at htail
      rcases htail with ⟨⟨_, hsx⟩, ⟨_, hsa'⟩, ⟨_, hsx'⟩, _⟩
      exact ⟨hsa, hsx', by simp [hsx, hsa']⟩
    · have hlen := congrArg List.length htail
      simp at hlen
  · rcases neg' with _ | ⟨n₁, _ | ⟨n₂, neg''⟩⟩
    · simp at htail
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at htail
      rcases htail with ⟨⟨_, hsx⟩, ⟨_, hsa'⟩, ⟨_, hsx'⟩, _⟩
      exact ⟨hsa, hsx', by simp [hsx, hsa']⟩
    · have hlen := congrArg List.length htail
      simp at hlen
  · rcases neg' with _ | ⟨n₁, neg''⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq] at htail
      rcases htail with ⟨⟨_, hsx⟩, ⟨_, hsa'⟩, ⟨_, hsx'⟩, _⟩
      exact ⟨hsa, hsx', by simp [hsx, hsa']⟩
    · have hlen := congrArg List.length htail
      simp at hlen
  · have hlen := congrArg List.length htail
    simp at hlen

private theorem exists_square_of_mem_isPositiveBMW {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsPositiveBMWPresentation R)
    {r : FreeGroup (A ⊕ X)} (hr : r ∈ R) :
    ∃ (a a' : A) (sa' : Bool) (x x' : X) (sx : Bool),
      r = bmwSquareRel a a' true sa' x x' sx false := by
  rcases hR.1.2.2.1 r hr with ⟨t, rfl⟩ | ⟨u, u', v, v', rfl⟩
  · exact False.elim (not_sq_mem_of_isPositivePresentation hR.2 t hr)
  · obtain ⟨hsa, hsx', _⟩ := positive_square_sign_constraints hR.2 hr
    exact ⟨u.gen, u'.gen, u'.sign, v.gen, v'.gen, v.sign, by rw [bmwSquareWord_def, hsa, hsx']⟩

private theorem corner_ft_spec {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsPositiveBMWPresentation R)
    (a : A) (x' : X) :
    ∃ (a' : A) (sa' : Bool) (x : X) (sx : Bool),
      bmwSquareRel a a' true sa' x x' sx false ∈ R := by
  have ha : a ∉ bmwOrderTwoGensA R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl a)
  have hx' : x' ∉ bmwOrderTwoGensX R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr x')
  let u : BMWSignedLetter (bmwOrderTwoGensA R) := ⟨a, false, fun h ↦ False.elim (ha h)⟩
  let v : BMWSignedLetter (bmwOrderTwoGensX R) := ⟨x', true, fun _ ↦ rfl⟩
  obtain ⟨⟨u', v'⟩, hmem, _⟩ := hR.1.2.2.2 u v
  rcases hmem with h1 | h2 | h3 | h4
  · obtain ⟨hfalse, _, _⟩ := positive_square_sign_constraints hR.2 h1
    exact False.elim (Bool.false_ne_true hfalse)
  · obtain ⟨_, htrue, _⟩ := positive_square_sign_constraints hR.2 h2
    exact False.elim (Bool.false_ne_true htrue.symm)
  · have hu' : u'.gen ∉ bmwOrderTwoGensA R :=
      not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl u'.gen)
    rw [bmwSquareWord_def, BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
      BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
      BMWSignedLetter.inv_sign_of_notMem (u := u) ha,
      BMWSignedLetter.inv_sign_of_notMem (u := u') hu',
      BMWSignedLetter.inv_sign_of_notMem (u := v) hx'] at h3
    simp only [u, v, Bool.not_false, Bool.not_true] at h3
    exact ⟨u'.gen, !u'.sign, v'.gen, v'.inv.sign, h3⟩
  · have hv' : v'.gen ∉ bmwOrderTwoGensX R :=
      not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr v'.gen)
    rw [bmwSquareWord_def, BMWSignedLetter.inv_sign_of_notMem (u := u) ha,
      BMWSignedLetter.inv_sign_of_notMem (u := v) hx',
      BMWSignedLetter.inv_sign_of_notMem (u := v') hv'] at h4
    obtain ⟨_, _, hnot⟩ := positive_square_sign_constraints hR.2 h4
    simp [u, v] at hnot

private noncomputable def positiveBMWEquivProd {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsPositiveBMWPresentation R) :
    R ≃ A × X where
  toFun r :=
    let h := exists_square_of_mem_isPositiveBMW hR r.2
    (h.choose, h.choose_spec.choose_spec.choose_spec.choose_spec.choose)
  invFun p :=
    let h := corner_ft_spec hR p.1 p.2
    ⟨bmwSquareRel p.1 h.choose true h.choose_spec.choose
      h.choose_spec.choose_spec.choose p.2 h.choose_spec.choose_spec.choose_spec.choose false,
      h.choose_spec.choose_spec.choose_spec.choose_spec⟩
  left_inv r := by
    rcases r with ⟨r, hr⟩
    set h := exists_square_of_mem_isPositiveBMW hR hr
    set a := h.choose
    set a' := h.choose_spec.choose
    set sa' := h.choose_spec.choose_spec.choose
    set x := h.choose_spec.choose_spec.choose_spec.choose
    set x' := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    set sx := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hr_eq : r = bmwSquareRel a a' true sa' x x' sx false :=
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    set g := corner_ft_spec hR a x'
    set b' := g.choose
    set sb' := g.choose_spec.choose
    set y := g.choose_spec.choose_spec.choose
    set sy := g.choose_spec.choose_spec.choose_spec.choose
    have hg_mem : bmwSquareRel a b' true sb' y x' sy false ∈ R :=
      g.choose_spec.choose_spec.choose_spec.choose_spec
    have ha : a ∉ bmwOrderTwoGensA R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl a)
    have ha' : a' ∉ bmwOrderTwoGensA R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl a')
    have hb' : b' ∉ bmwOrderTwoGensA R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inl b')
    have hx : x ∉ bmwOrderTwoGensX R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr x)
    have hx' : x' ∉ bmwOrderTwoGensX R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr x')
    have hy : y ∉ bmwOrderTwoGensX R := not_sq_mem_of_isPositivePresentation hR.2 (Sum.inr y)
    let u : BMWSignedLetter (bmwOrderTwoGensA R) := ⟨a, false, fun h' ↦ False.elim (ha h')⟩
    let v : BMWSignedLetter (bmwOrderTwoGensX R) := ⟨x', true, fun h' ↦ False.elim (hx' h')⟩
    let p₁ : BMWSignedLetter (bmwOrderTwoGensA R) × BMWSignedLetter (bmwOrderTwoGensX R) :=
      (⟨b', !sb', fun h' ↦ False.elim (hb' h')⟩, ⟨y, !sy, fun h' ↦ False.elim (hy h')⟩)
    let p₂ : BMWSignedLetter (bmwOrderTwoGensA R) × BMWSignedLetter (bmwOrderTwoGensX R) :=
      (⟨a', !sa', fun h' ↦ False.elim (ha' h')⟩, ⟨x, !sx, fun h' ↦ False.elim (hx h')⟩)
    have hp1 : bmwSquareWord u.inv p₁.1.inv p₁.2.inv v.inv ∈ R := by
      rw [bmwSquareWord_def, BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
        BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
        BMWSignedLetter.inv_sign_of_notMem ha, BMWSignedLetter.inv_sign_of_notMem hb',
        BMWSignedLetter.inv_sign_of_notMem hy, BMWSignedLetter.inv_sign_of_notMem hx']
      simpa [u, p₁, v] using hg_mem
    have hp2 : bmwSquareWord u.inv p₂.1.inv p₂.2.inv v.inv ∈ R := by
      rw [bmwSquareWord_def, BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
        BMWSignedLetter.inv_gen, BMWSignedLetter.inv_gen,
        BMWSignedLetter.inv_sign_of_notMem ha, BMWSignedLetter.inv_sign_of_notMem ha',
        BMWSignedLetter.inv_sign_of_notMem hx, BMWSignedLetter.inv_sign_of_notMem hx']
      simpa [u, p₂, v, hr_eq] using hr
    have hp_eq : p₁ = p₂ :=
      (hR.1.2.2.2 u v).unique
        (Or.inr (Or.inr (Or.inl hp1)))
        (Or.inr (Or.inr (Or.inl hp2)))
    have hba : b' = a' := congrArg (fun z ↦ z.1.gen) hp_eq
    have hsb : sb' = sa' := by
      simpa [p₁, p₂] using congrArg Bool.not (congrArg (fun z ↦ z.1.sign) hp_eq)
    have hyx : y = x := congrArg (fun z ↦ z.2.gen) hp_eq
    have hsy : sy = sx := by
      simpa [p₁, p₂] using congrArg Bool.not (congrArg (fun z ↦ z.2.sign) hp_eq)
    apply Subtype.ext
    change bmwSquareRel a b' true sb' y x' sy false = r
    rw [hba, hsb, hyx, hsy, ← hr_eq]
  right_inv p := by
    rcases p with ⟨a, x'⟩
    set g := corner_ft_spec hR a x'
    set b' := g.choose
    set sb' := g.choose_spec.choose
    set y := g.choose_spec.choose_spec.choose
    set sy := g.choose_spec.choose_spec.choose_spec.choose
    have hg_mem : bmwSquareRel a b' true sb' y x' sy false ∈ R :=
      g.choose_spec.choose_spec.choose_spec.choose_spec
    set h := exists_square_of_mem_isPositiveBMW hR hg_mem
    have h_eq : bmwSquareRel a b' true sb' y x' sy false =
        bmwSquareRel h.choose h.choose_spec.choose true h.choose_spec.choose_spec.choose
          h.choose_spec.choose_spec.choose_spec.choose
          h.choose_spec.choose_spec.choose_spec.choose_spec.choose
          h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose false :=
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨ha, _, _, _, _, hx', _, _⟩ := bmwSquareRel_inj h_eq
    exact Prod.ext ha.symm hx'.symm

/-- In any positive BMW presentation on finite alphabets `A` and `X`, the relator set `R` has
cardinality `|A| * |X|`. -/
theorem card_eq_mul_of_isPositiveBMWPresentation {A X : Type*} [Fintype A] [Fintype X]
    {R : Set (FreeGroup (A ⊕ X))} [Fintype R] (hR : IsPositiveBMWPresentation R) :
    Fintype.card R = Fintype.card A * Fintype.card X := by
  rw [Fintype.card_congr (positiveBMWEquivProd hR), Fintype.card_prod]

/-- In any balanced positive BMW presentation, every four-letter square relator
`bmwSquareRel a a' sa sa' x x' sx sx' ∈ R` has balanced signs `sa = true`, `sx = true`,
`sa' = false`, and `sx' = false`. -/
theorem bmwSquareRel_eq_balanced_of_isBalancedPositiveBMWPresentation {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))}
    (hR : IsBalancedPositiveBMWPresentation R)
    {a a' : A} {sa sa' : Bool} {x x' : X} {sx sx' : Bool}
    (hr : bmwSquareRel a a' sa sa' x x' sx sx' ∈ R) :
    sa = true ∧ sx = true ∧ sa' = false ∧ sx' = false := by
  obtain ⟨b, b', y, y', heq⟩ := hR.2 _ hr
  obtain ⟨_, _, hsa, hsa', _, _, hsx, hsx'⟩ := bmwSquareRel_inj heq
  exact ⟨hsa, hsx, hsa', hsx'⟩

/-- Every four-letter square relator in a balanced positive BMW presentation has opposite
horizontal signs (`sa ≠ sa'`) and opposite vertical signs (`sx ≠ sx'`). -/
theorem bmwSquareRel_signs_ne_of_isBalancedPositiveBMWPresentation {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))}
    (hR : IsBalancedPositiveBMWPresentation R)
    {a a' : A} {sa sa' : Bool} {x x' : X} {sx sx' : Bool}
    (hr : bmwSquareRel a a' sa sa' x x' sx sx' ∈ R) :
    sa ≠ sa' ∧ sx ≠ sx' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    bmwSquareRel_eq_balanced_of_isBalancedPositiveBMWPresentation hR hr
  exact ⟨by decide, by decide⟩

end PositiveStructure

/-! ### 4. Reducible BMW Groups and Positive / Counterexample / Negative Witnesses -/

section ReducibilityAndWitnesses

/-- A group `G` is **virtually a non-trivial direct product** (called *reducible* for BMW
groups) if `G` admits a finite-index subgroup `K` isomorphic to the direct product of two
non-trivial subgroups `H₁` and `H₂`. -/
@[expose]
def IsVirtuallyNontrivialDirectProduct (G : Type*) [Group G] : Prop :=
  ∃ (K : Subgroup G), K.FiniteIndex ∧
    ∃ (H₁ H₂ : Subgroup K), Nontrivial H₁ ∧ Nontrivial H₂ ∧ Nonempty (K ≃* H₁ × H₂)

/-- Definitional expansion of `Group.IsVirtuallyNontrivialDirectProduct`. -/
lemma isVirtuallyNontrivialDirectProduct_def (G : Type*) [Group G] :
    IsVirtuallyNontrivialDirectProduct G =
      (∃ (K : Subgroup G), K.FiniteIndex ∧
        ∃ (H₁ H₂ : Subgroup K), Nontrivial H₁ ∧ Nontrivial H₂ ∧ Nonempty (K ≃* H₁ × H₂)) := rfl

/-- The standard commutator relator set `{[inl (), inr ()]}` on `Unit ⊕ Unit`, presenting
`F₁ × F₁ ≃ ℤ × ℤ`. -/
@[expose]
def bmwCommRelators : Set (FreeGroup (Unit ⊕ Unit)) :=
  {bmwSquareRel () () true false () () true false}

/-- Definitional expansion of `Group.bmwCommRelators`. -/
lemma bmwCommRelators_def :
    bmwCommRelators = {bmwSquareRel () () true false () () true false} := rfl

private lemma bmwCommRelators_eq_prodRelators :
    bmwCommRelators =
      PresentedGroup.prodRelators (∅ : Set (FreeGroup Unit)) (∅ : Set (FreeGroup Unit)) := by
  ext r
  simp only [bmwCommRelators_def, Set.mem_singleton_iff, PresentedGroup.mem_prodRelators_iff,
    Set.image_empty, Set.mem_empty_iff_false, or_self, false_or]
  constructor
  · rintro rfl
    exact ⟨(), (), rfl⟩
  · rintro ⟨⟨⟩, ⟨⟩, rfl⟩
    rfl

private lemma not_sq_mem_singleton_squareRel {A X : Type*} {a a' : A} {sa sa' : Bool}
    {x x' : X} {sx sx' : Bool} (t : A ⊕ X) :
    (FreeGroup.of t) ^ 2 ∉ ({bmwSquareRel a a' sa sa' x x' sx sx'} : Set (FreeGroup (A ⊕ X))) := by
  classical
  intro hmem
  rw [Set.mem_singleton_iff] at hmem
  have hlen := congrArg (fun w : FreeGroup (A ⊕ X) ↦ w.toWord.length) hmem
  rw [FreeGroup.toWord_of_pow, toWord_bmwSquareRel] at hlen
  simp at hlen

private lemma signs_of_mem_singleton_square {s1 s2 s3 s4 : Bool}
    {RA RX : Set Unit} {u u' : BMWSignedLetter RA} {v v' : BMWSignedLetter RX}
    (h : bmwSquareWord u u' v v' ∈
      ({bmwSquareRel () () s1 s2 () () s3 s4} : Set (FreeGroup (Unit ⊕ Unit)))) :
    u.sign = s1 ∧ u'.sign = s2 ∧ v.sign = s3 ∧ v'.sign = s4 := by
  rw [Set.mem_singleton_iff, bmwSquareWord_def] at h
  obtain ⟨_, _, h1, h2, _, _, h3, h4⟩ := bmwSquareRel_inj h
  exact ⟨h1, h2, h3, h4⟩

private lemma signs_of_inv_mem_singleton_square {s1 s2 s3 s4 : Bool}
    {RA RX : Set Unit} (hRA : () ∉ RA) (hRX : () ∉ RX)
    {u u' : BMWSignedLetter RA} {v v' : BMWSignedLetter RX}
    (h : bmwSquareWord u.inv u'.inv v.inv v'.inv ∈
      ({bmwSquareRel () () s1 s2 () () s3 s4} : Set (FreeGroup (Unit ⊕ Unit)))) :
    u.sign = !s1 ∧ u'.sign = !s2 ∧ v.sign = !s3 ∧ v'.sign = !s4 := by
  obtain ⟨h1, h2, h3, h4⟩ := signs_of_mem_singleton_square h
  rw [BMWSignedLetter.inv_sign_of_notMem hRA] at h1 h2
  rw [BMWSignedLetter.inv_sign_of_notMem hRX] at h3 h4
  exact ⟨by simp [← h1], by simp [← h2], by simp [← h3], by simp [← h4]⟩

private lemma bmwSquareWord_inv_mem_singleton {s1 s2 s3 s4 : Bool}
    {RA RX : Set Unit} (hRA : () ∉ RA) (hRX : () ∉ RX)
    {u u' : BMWSignedLetter RA} {v v' : BMWSignedLetter RX}
    (h1 : u.sign = !s1) (h2 : u'.sign = !s2) (h3 : v.sign = !s3) (h4 : v'.sign = !s4) :
    bmwSquareWord u.inv u'.inv v.inv v'.inv ∈
      ({bmwSquareRel () () s1 s2 () () s3 s4} : Set (FreeGroup (Unit ⊕ Unit))) := by
  have hs1 : u.inv.sign = s1 := by rw [BMWSignedLetter.inv_sign_of_notMem hRA, h1, Bool.not_not]
  have hs2 : u'.inv.sign = s2 := by rw [BMWSignedLetter.inv_sign_of_notMem hRA, h2, Bool.not_not]
  have hs3 : v.inv.sign = s3 := by rw [BMWSignedLetter.inv_sign_of_notMem hRX, h3, Bool.not_not]
  have hs4 : v'.inv.sign = s4 := by rw [BMWSignedLetter.inv_sign_of_notMem hRX, h4, Bool.not_not]
  rw [Set.mem_singleton_iff, bmwSquareWord_def, hs1, hs2, hs3, hs4]

/-- Positive witness: `Group.bmwCommRelators` is a balanced positive BMW presentation on
`Unit ⊕ Unit`. -/
theorem isBalancedPositiveBMWPresentation_bmwCommRelators :
    IsBalancedPositiveBMWPresentation bmwCommRelators := by
  have hA : ∀ a : Unit, a ∉ bmwOrderTwoGensA bmwCommRelators := fun a ↦ by
    rw [mem_bmwOrderTwoGensA_iff, bmwCommRelators_def]
    exact not_sq_mem_singleton_squareRel (Sum.inl a)
  have hX : ∀ x : Unit, x ∉ bmwOrderTwoGensX bmwCommRelators := fun x ↦ by
    rw [mem_bmwOrderTwoGensX_iff, bmwCommRelators_def]
    exact not_sq_mem_singleton_squareRel (Sum.inr x)
  refine ⟨⟨inferInstance, inferInstance, ?_, ?_⟩, fun r hr ↦ ?_⟩
  · intro r hr
    rw [bmwCommRelators_def, Set.mem_singleton_iff] at hr
    exact Or.inr ⟨⟨(), true, fun h ↦ False.elim (hA () h)⟩,
      ⟨(), false, fun h ↦ False.elim (hA () h)⟩,
      ⟨(), true, fun h ↦ False.elim (hX () h)⟩,
      ⟨(), false, fun h ↦ False.elim (hX () h)⟩, hr⟩
  · intro u v
    have huniq : ∀ {p q : BMWSignedLetter (bmwOrderTwoGensA bmwCommRelators) ×
          BMWSignedLetter (bmwOrderTwoGensX bmwCommRelators)},
        (bmwSquareWord u p.1 v p.2 ∈ bmwCommRelators ∨
         bmwSquareWord p.1 u p.2 v ∈ bmwCommRelators ∨
         bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ bmwCommRelators ∨
         bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ bmwCommRelators) →
        (bmwSquareWord u q.1 v q.2 ∈ bmwCommRelators ∨
         bmwSquareWord q.1 u q.2 v ∈ bmwCommRelators ∨
         bmwSquareWord u.inv q.1.inv q.2.inv v.inv ∈ bmwCommRelators ∨
         bmwSquareWord q.1.inv u.inv v.inv q.2.inv ∈ bmwCommRelators) → p = q := by
      intro p q hp hq
      rcases hp with h | h | h | h <;>
        [have hp' := signs_of_mem_singleton_square h;
         have hp' := signs_of_mem_singleton_square h;
         have hp' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h;
         have hp' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h] <;>
      · rcases hq with h' | h' | h' | h' <;>
          [have hq' := signs_of_mem_singleton_square h';
           have hq' := signs_of_mem_singleton_square h';
           have hq' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h';
           have hq' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h'] <;>
        · rcases hp' with ⟨hp1, hp2, hp3, hp4⟩
          rcases hq' with ⟨hq1, hq2, hq3, hq4⟩
          have hpq : p.1.sign = q.1.sign ∧ p.2.sign = q.2.sign := by
            cases hsa : u.sign <;> cases hsx : v.sign <;>
              cases hpa : p.1.sign <;> cases hpx : p.2.sign <;>
              cases hqa : q.1.sign <;> cases hqx : q.2.sign <;>
              simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                Bool.true_eq_false, and_self]
          exact Prod.ext (BMWSignedLetter.ext rfl hpq.1) (BMWSignedLetter.ext rfl hpq.2)
    cases hsa : u.sign <;> cases hsx : v.sign
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) true,
        BMWSignedLetter.mkOfNotMem () (hX ()) true)
      have hmem : bmwSquareWord p.1 u p.2 v ∈ bmwCommRelators := by
        rw [bmwSquareWord_def, hsa, hsx]
        exact Set.mem_singleton _
      exact ⟨p, Or.inr (Or.inl hmem), fun _ hq ↦ huniq hq (Or.inr (Or.inl hmem))⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) true,
        BMWSignedLetter.mkOfNotMem () (hX ()) false)
      have hmem : bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ bmwCommRelators :=
        bmwSquareWord_inv_mem_singleton (hA ()) (hX ()) (by simp [hsa]) rfl rfl (by simp [hsx])
      exact ⟨p, Or.inr (Or.inr (Or.inl hmem)), fun _ hq ↦ huniq hq (Or.inr (Or.inr (Or.inl hmem)))⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) false,
        BMWSignedLetter.mkOfNotMem () (hX ()) true)
      have hmem : bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ bmwCommRelators :=
        bmwSquareWord_inv_mem_singleton (hA ()) (hX ()) rfl (by simp [hsa]) (by simp [hsx]) rfl
      exact ⟨p, Or.inr (Or.inr (Or.inr hmem)), fun _ hq ↦ huniq hq (Or.inr (Or.inr (Or.inr hmem)))⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) false,
        BMWSignedLetter.mkOfNotMem () (hX ()) false)
      have hmem : bmwSquareWord u p.1 v p.2 ∈ bmwCommRelators := by
        rw [bmwSquareWord_def, hsa, hsx]
        exact Set.mem_singleton _
      exact ⟨p, Or.inl hmem, fun _ hq ↦ huniq hq (Or.inl hmem)⟩
  · rw [bmwCommRelators_def, Set.mem_singleton_iff] at hr
    exact ⟨(), (), (), (), hr⟩

/-- Positive witness: `Group.bmwCommRelators` is a positive BMW presentation on `Unit ⊕ Unit`. -/
theorem isPositiveBMWPresentation_bmwCommRelators :
    IsPositiveBMWPresentation bmwCommRelators :=
  isBalancedPositiveBMWPresentation_bmwCommRelators.isPositiveBMWPresentation

/-- Positive witness: `PresentedGroup bmwCommRelators` is virtually a non-trivial direct
product (in fact isomorphic to `FreeGroup Unit × FreeGroup Unit`). -/
theorem isVirtuallyNontrivialDirectProduct_presentedGroup_bmwCommRelators :
    IsVirtuallyNontrivialDirectProduct (PresentedGroup bmwCommRelators) := by
  let G := PresentedGroup bmwCommRelators
  let P₁ := PresentedGroup (∅ : Set (FreeGroup Unit))
  let P₂ := PresentedGroup (∅ : Set (FreeGroup Unit))
  let e1 : G ≃* PresentedGroup
      (PresentedGroup.prodRelators (∅ : Set (FreeGroup Unit)) (∅ : Set (FreeGroup Unit))) :=
    MulEquiv.cast (M := PresentedGroup) bmwCommRelators_eq_prodRelators
  let e : G ≃* P₁ × P₂ :=
    e1.trans
      (PresentedGroup.prodPresentations (∅ : Set (FreeGroup Unit)) (∅ : Set (FreeGroup Unit)))
  let eK : (⊤ : Subgroup G) ≃* P₁ × P₂ := Subgroup.topEquiv.trans e
  let φ₁ : P₁ →* (⊤ : Subgroup G) := eK.symm.toMonoidHom.comp (MonoidHom.inl P₁ P₂)
  let φ₂ : P₂ →* (⊤ : Subgroup G) := eK.symm.toMonoidHom.comp (MonoidHom.inr P₁ P₂)
  have hφ₁_inj : Function.Injective φ₁ :=
    eK.symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).1
  have hφ₂_inj : Function.Injective φ₂ :=
    eK.symm.injective.comp fun _ _ h ↦ (Prod.mk.inj h).2
  let he₁ : P₁ ≃* Subgroup.map φ₁ ⊤ :=
    Subgroup.topEquiv.symm.trans (Subgroup.equivMapOfInjective ⊤ φ₁ hφ₁_inj)
  let he₂ : P₂ ≃* Subgroup.map φ₂ ⊤ :=
    Subgroup.topEquiv.symm.trans (Subgroup.equivMapOfInjective ⊤ φ₂ hφ₂_inj)
  have hP₁_nontriv : Nontrivial P₁ :=
    (PresentedGroup.emptyRelatorsEquiv Unit).toEquiv.nontrivial
  have hP₂_nontriv : Nontrivial P₂ :=
    (PresentedGroup.emptyRelatorsEquiv Unit).toEquiv.nontrivial
  have htop_fin : (⊤ : Subgroup G).FiniteIndex := ⟨by simp⟩
  refine ⟨⊤, htop_fin, Subgroup.map φ₁ ⊤, Subgroup.map φ₂ ⊤,
    @Equiv.nontrivial _ _ he₁.symm.toEquiv hP₁_nontriv,
    @Equiv.nontrivial _ _ he₂.symm.toEquiv hP₂_nontriv,
    ⟨eK.trans (MulEquiv.prodCongr he₁ he₂)⟩⟩

/-- The order-two BMW relator set `{a², x², a x a x}` on `Unit ⊕ Unit`, presenting
`ℤ/2ℤ × ℤ/2ℤ` with `R₂ ≠ ∅`. -/
@[expose]
def bmwZ2ProdZ2Relators : Set (FreeGroup (Unit ⊕ Unit)) :=
  {(FreeGroup.of (Sum.inl ())) ^ 2, (FreeGroup.of (Sum.inr ())) ^ 2,
    bmwSquareRel () () true true () () true true}

/-- Definitional expansion of `Group.bmwZ2ProdZ2Relators`. -/
lemma bmwZ2ProdZ2Relators_def :
    bmwZ2ProdZ2Relators =
      {(FreeGroup.of (Sum.inl ())) ^ 2, (FreeGroup.of (Sum.inr ())) ^ 2,
        bmwSquareRel () () true true () () true true} := rfl

/-- Positive witness with `R₂ ≠ ∅`: `Group.bmwZ2ProdZ2Relators` satisfies
`Group.IsBMWPresentation`. -/
theorem isBMWPresentation_bmwZ2ProdZ2Relators :
    IsBMWPresentation bmwZ2ProdZ2Relators := by
  have hA : () ∈ bmwOrderTwoGensA bmwZ2ProdZ2Relators := by
    rw [mem_bmwOrderTwoGensA_iff, bmwZ2ProdZ2Relators_def]
    exact Set.mem_insert _ _
  have hX : () ∈ bmwOrderTwoGensX bmwZ2ProdZ2Relators := by
    rw [mem_bmwOrderTwoGensX_iff, bmwZ2ProdZ2Relators_def]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro r hr
    rw [bmwZ2ProdZ2Relators_def] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl ⟨Sum.inl (), rfl⟩
    · exact Or.inl ⟨Sum.inr (), rfl⟩
    · exact Or.inr ⟨⟨(), true, fun _ ↦ rfl⟩, ⟨(), true, fun _ ↦ rfl⟩,
        ⟨(), true, fun _ ↦ rfl⟩, ⟨(), true, fun _ ↦ rfl⟩, rfl⟩
  · rintro ⟨⟨⟩, sa, hsa⟩ ⟨⟨⟩, sx, hsx⟩
    have hsa_eq : sa = true := hsa hA
    have hsx_eq : sx = true := hsx hX
    subst hsa_eq hsx_eq
    refine ⟨(⟨(), true, fun _ ↦ rfl⟩, ⟨(), true, fun _ ↦ rfl⟩), Or.inl ?_, ?_⟩
    · change bmwSquareRel () () true true () () true true ∈ bmwZ2ProdZ2Relators
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro ⟨⟨⟨⟩, sa', hsa'⟩, ⟨⟨⟩, sx', hsx'⟩⟩ _
      have hsa'_eq : sa' = true := hsa' hA
      have hsx'_eq : sx' = true := hsx' hX
      subst hsa'_eq hsx'_eq
      rfl

/-- `Group.bmwZ2ProdZ2Relators` has non-empty order-two relator set `R₂`. -/
theorem bmwOrderTwoRelators_bmwZ2ProdZ2Relators_nonempty :
    (bmwOrderTwoRelators bmwZ2ProdZ2Relators).Nonempty :=
  ⟨(FreeGroup.of (Sum.inl ())) ^ 2,
    mem_bmwOrderTwoRelators_iff.mpr ⟨Set.mem_insert _ _, Sum.inl (), rfl⟩⟩

/-- The Klein-bottle relator set `{a * x⁻¹ * a⁻¹ * x⁻¹}` on `Unit ⊕ Unit`, which is a positive
BMW presentation whose square relator has signs `(true, false, false, false)` rather than
balanced `(true, true, false, false)` signs. -/
@[expose]
def bmwKleinRelators : Set (FreeGroup (Unit ⊕ Unit)) :=
  {bmwSquareRel () () true false () () false false}

/-- Definitional expansion of `Group.bmwKleinRelators`. -/
lemma bmwKleinRelators_def :
    bmwKleinRelators = {bmwSquareRel () () true false () () false false} := rfl

/-- Counterexample witness: `Group.bmwKleinRelators` is a positive BMW presentation on
`Unit ⊕ Unit`. -/
theorem isPositiveBMWPresentation_bmwKleinRelators :
    IsPositiveBMWPresentation bmwKleinRelators := by
  have hA : ∀ a : Unit, a ∉ bmwOrderTwoGensA bmwKleinRelators := fun a ↦ by
    rw [mem_bmwOrderTwoGensA_iff, bmwKleinRelators_def]
    exact not_sq_mem_singleton_squareRel (Sum.inl a)
  have hX : ∀ x : Unit, x ∉ bmwOrderTwoGensX bmwKleinRelators := fun x ↦ by
    rw [mem_bmwOrderTwoGensX_iff, bmwKleinRelators_def]
    exact not_sq_mem_singleton_squareRel (Sum.inr x)
  refine ⟨⟨inferInstance, inferInstance, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [bmwKleinRelators_def, Set.mem_singleton_iff] at hr
    exact Or.inr ⟨⟨(), true, fun h ↦ False.elim (hA () h)⟩,
      ⟨(), false, fun h ↦ False.elim (hA () h)⟩,
      ⟨(), false, fun h ↦ False.elim (hX () h)⟩,
      ⟨(), false, fun h ↦ False.elim (hX () h)⟩, hr⟩
  · intro u v
    have huniq : ∀ {p q : BMWSignedLetter (bmwOrderTwoGensA bmwKleinRelators) ×
          BMWSignedLetter (bmwOrderTwoGensX bmwKleinRelators)},
        (bmwSquareWord u p.1 v p.2 ∈ bmwKleinRelators ∨
         bmwSquareWord p.1 u p.2 v ∈ bmwKleinRelators ∨
         bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ bmwKleinRelators ∨
         bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ bmwKleinRelators) →
        (bmwSquareWord u q.1 v q.2 ∈ bmwKleinRelators ∨
         bmwSquareWord q.1 u q.2 v ∈ bmwKleinRelators ∨
         bmwSquareWord u.inv q.1.inv q.2.inv v.inv ∈ bmwKleinRelators ∨
         bmwSquareWord q.1.inv u.inv v.inv q.2.inv ∈ bmwKleinRelators) → p = q := by
      intro p q hp hq
      rcases hp with h | h | h | h <;>
        [have hp' := signs_of_mem_singleton_square h;
         have hp' := signs_of_mem_singleton_square h;
         have hp' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h;
         have hp' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h] <;>
      · rcases hq with h' | h' | h' | h' <;>
          [have hq' := signs_of_mem_singleton_square h';
           have hq' := signs_of_mem_singleton_square h';
           have hq' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h';
           have hq' := signs_of_inv_mem_singleton_square (hA ()) (hX ()) h'] <;>
        · rcases hp' with ⟨hp1, hp2, hp3, hp4⟩
          rcases hq' with ⟨hq1, hq2, hq3, hq4⟩
          have hpq : p.1.sign = q.1.sign ∧ p.2.sign = q.2.sign := by
            cases hsa : u.sign <;> cases hsx : v.sign <;>
              cases hpa : p.1.sign <;> cases hpx : p.2.sign <;>
              cases hqa : q.1.sign <;> cases hqx : q.2.sign <;>
              simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
                Bool.true_eq_false, and_self]
          exact Prod.ext (BMWSignedLetter.ext rfl hpq.1) (BMWSignedLetter.ext rfl hpq.2)
    cases hsa : u.sign <;> cases hsx : v.sign
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) true,
        BMWSignedLetter.mkOfNotMem () (hX ()) false)
      have hmem : bmwSquareWord p.1 u p.2 v ∈ bmwKleinRelators := by
        rw [bmwSquareWord_def, hsa, hsx]
        exact Set.mem_singleton _
      exact ⟨p, Or.inr (Or.inl hmem), fun _ hq ↦ huniq hq (Or.inr (Or.inl hmem))⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) true,
        BMWSignedLetter.mkOfNotMem () (hX ()) true)
      have hmem : bmwSquareWord u.inv p.1.inv p.2.inv v.inv ∈ bmwKleinRelators :=
        bmwSquareWord_inv_mem_singleton (hA ()) (hX ()) (by simp [hsa]) rfl rfl (by simp [hsx])
      exact ⟨p, Or.inr (Or.inr (Or.inl hmem)), fun _ hq ↦ huniq hq (Or.inr (Or.inr (Or.inl hmem)))⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) false,
        BMWSignedLetter.mkOfNotMem () (hX ()) false)
      have hmem : bmwSquareWord u p.1 v p.2 ∈ bmwKleinRelators := by
        rw [bmwSquareWord_def, hsa, hsx]
        exact Set.mem_singleton _
      exact ⟨p, Or.inl hmem, fun _ hq ↦ huniq hq (Or.inl hmem)⟩
    · let p := (BMWSignedLetter.mkOfNotMem () (hA ()) false,
        BMWSignedLetter.mkOfNotMem () (hX ()) true)
      have hmem : bmwSquareWord p.1.inv u.inv v.inv p.2.inv ∈ bmwKleinRelators :=
        bmwSquareWord_inv_mem_singleton (hA ()) (hX ()) rfl (by simp [hsa]) (by simp [hsx]) rfl
      exact ⟨p, Or.inr (Or.inr (Or.inr hmem)), fun _ hq ↦ huniq hq (Or.inr (Or.inr (Or.inr hmem)))⟩
  · intro r hr
    rw [bmwKleinRelators_def, Set.mem_singleton_iff] at hr
    subst hr
    refine ⟨[Sum.inl ()], [Sum.inr (), Sum.inl (), Sum.inr ()], by simp, by simp, ?_⟩
    intro inst
    rw [toWord_bmwSquareRel]
    rfl

/-- Counterexample witness: `Group.bmwKleinRelators` is a positive BMW presentation containing an
unbalanced square relator. -/
theorem exists_isPositiveBMWPresentation_not_balanced :
    ∃ (R : Set (FreeGroup (Unit ⊕ Unit))), IsPositiveBMWPresentation R ∧
      ∃ (a a' : Unit) (sa sa' : Bool) (x x' : Unit) (sx sx' : Bool),
        bmwSquareRel a a' sa sa' x x' sx sx' ∈ R ∧
          ¬(sa = true ∧ sx = true ∧ sa' = false ∧ sx' = false) := by
  refine ⟨bmwKleinRelators, isPositiveBMWPresentation_bmwKleinRelators,
    (), (), true, false, (), (), false, false, ?_, by decide⟩
  rw [bmwKleinRelators_def]
  exact Set.mem_singleton _

/-- Counterexample witness: positivity of a BMW presentation does not imply balanced square
signs `(true, true, false, false)`. -/
theorem not_forall_balanced_of_isPositiveBMWPresentation :
    ¬ (∀ {R : Set (FreeGroup (Unit ⊕ Unit))}, IsPositiveBMWPresentation R →
      ∀ {a a' : Unit} {sa sa' : Bool} {x x' : Unit} {sx sx' : Bool},
        bmwSquareRel a a' sa sa' x x' sx sx' ∈ R →
          sa = true ∧ sx = true ∧ sa' = false ∧ sx' = false) := by
  intro hforall
  obtain ⟨R, hR, a, a', sa, sa', x, x', sx, sx', hr, hnot⟩ :=
    exists_isPositiveBMWPresentation_not_balanced
  exact hnot (hforall hR hr)

/-- Negative witness: the empty relator set on `Unit ⊕ Unit` is not a BMW presentation because no
square relator completes a corner. -/
theorem not_isBMWPresentation_empty :
    ¬ IsBMWPresentation (∅ : Set (FreeGroup (Unit ⊕ Unit))) := by
  intro h
  obtain ⟨_, hmem, _⟩ := h.2.2.2 ⟨(), true, fun h' ↦ False.elim h'⟩
    ⟨(), true, fun h' ↦ False.elim h'⟩
  simp at hmem

/-- Negative relator set `{a⁻¹ x⁻¹ a⁻¹ x⁻¹, a x⁻¹ a x}` on `Unit ⊕ Unit`, where the corner
`(a, x)` admits two distinct completions. -/
@[expose]
def bmwNonUniqueCornerRelators₁ : Set (FreeGroup (Unit ⊕ Unit)) :=
  {bmwSquareRel () () false false () () false false,
    bmwSquareRel () () true true () () false true}

/-- Definitional expansion of `Group.bmwNonUniqueCornerRelators₁`. -/
lemma bmwNonUniqueCornerRelators₁_def :
    bmwNonUniqueCornerRelators₁ =
      {bmwSquareRel () () false false () () false false,
        bmwSquareRel () () true true () () false true} := rfl

/-- Negative witness: `{a⁻¹ x⁻¹ a⁻¹ x⁻¹, a x⁻¹ a x}` is not a BMW presentation because the
corner `(a, x)` has two distinct completions `((a, true), (x, true))` and
`((a, true), (x, false))`. -/
theorem not_isBMWPresentation_bmwNonUniqueCornerRelators₁ :
    ¬ IsBMWPresentation bmwNonUniqueCornerRelators₁ := by
  classical
  intro h
  have hA : () ∉ bmwOrderTwoGensA bmwNonUniqueCornerRelators₁ := by
    intro hmem
    rw [mem_bmwOrderTwoGensA_iff, bmwNonUniqueCornerRelators₁_def,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 <;>
      · have hlen := congrArg (fun w : FreeGroup (Unit ⊕ Unit) ↦ w.toWord.length) h1
        rw [FreeGroup.toWord_of_pow, toWord_bmwSquareRel] at hlen
        simp at hlen
  have hX : () ∉ bmwOrderTwoGensX bmwNonUniqueCornerRelators₁ := by
    intro hmem
    rw [mem_bmwOrderTwoGensX_iff, bmwNonUniqueCornerRelators₁_def,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 <;>
      · have hlen := congrArg (fun w : FreeGroup (Unit ⊕ Unit) ↦ w.toWord.length) h1
        rw [FreeGroup.toWord_of_pow, toWord_bmwSquareRel] at hlen
        simp at hlen
  let u : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₁) :=
    ⟨(), true, fun h' ↦ False.elim (hA h')⟩
  let v : BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₁) :=
    ⟨(), true, fun h' ↦ False.elim (hX h')⟩
  let p₁ : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₁) ×
      BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₁) :=
    (⟨(), true, fun h' ↦ False.elim (hA h')⟩, ⟨(), true, fun h' ↦ False.elim (hX h')⟩)
  let p₂ : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₁) ×
      BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₁) :=
    (⟨(), true, fun h' ↦ False.elim (hA h')⟩, ⟨(), false, fun h' ↦ False.elim (hX h')⟩)
  have hp1 : bmwSquareWord u.inv p₁.1.inv p₁.2.inv v.inv ∈ bmwNonUniqueCornerRelators₁ := by
    have hs1 : u.inv.sign = false := BMWSignedLetter.inv_sign_of_notMem (u := u) hA
    have hs4 : v.inv.sign = false := BMWSignedLetter.inv_sign_of_notMem (u := v) hX
    have heq : bmwSquareWord u.inv p₁.1.inv p₁.2.inv v.inv =
        bmwSquareRel () () false false () () false false := by
      rw [bmwSquareWord_def, hs1, hs4]
    rw [heq]
    exact Set.mem_insert _ _
  have hp2 : bmwSquareWord p₂.1 u p₂.2 v ∈ bmwNonUniqueCornerRelators₁ := by
    have heq : bmwSquareWord p₂.1 u p₂.2 v =
        bmwSquareRel () () true true () () false true := rfl
    rw [heq]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have heq := (h.2.2.2 u v).unique (Or.inr (Or.inr (Or.inl hp1))) (Or.inr (Or.inl hp2))
  have hsx := congrArg (fun z ↦ z.2.sign) heq
  simp [p₁, p₂] at hsx

/-- Negative relator set `{a x a x, a⁻¹ x a x⁻¹}` on `Unit ⊕ Unit`, where the corner `(a, x)`
admits two distinct completions. -/
@[expose]
def bmwNonUniqueCornerRelators₂ : Set (FreeGroup (Unit ⊕ Unit)) :=
  {bmwSquareRel () () true true () () true true,
    bmwSquareRel () () false true () () true false}

/-- Definitional expansion of `Group.bmwNonUniqueCornerRelators₂`. -/
lemma bmwNonUniqueCornerRelators₂_def :
    bmwNonUniqueCornerRelators₂ =
      {bmwSquareRel () () true true () () true true,
        bmwSquareRel () () false true () () true false} := rfl

/-- Negative witness: `{a x a x, a⁻¹ x a x⁻¹}` is not a BMW presentation because the corner
`(a, x)` has two distinct completions `((a, true), (x, true))` and `((a, false), (x, false))`. -/
theorem not_isBMWPresentation_bmwNonUniqueCornerRelators₂ :
    ¬ IsBMWPresentation bmwNonUniqueCornerRelators₂ := by
  classical
  intro h
  have hA : () ∉ bmwOrderTwoGensA bmwNonUniqueCornerRelators₂ := by
    intro hmem
    rw [mem_bmwOrderTwoGensA_iff, bmwNonUniqueCornerRelators₂_def,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 <;>
      · have hlen := congrArg (fun w : FreeGroup (Unit ⊕ Unit) ↦ w.toWord.length) h1
        rw [FreeGroup.toWord_of_pow, toWord_bmwSquareRel] at hlen
        simp at hlen
  have hX : () ∉ bmwOrderTwoGensX bmwNonUniqueCornerRelators₂ := by
    intro hmem
    rw [mem_bmwOrderTwoGensX_iff, bmwNonUniqueCornerRelators₂_def,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 <;>
      · have hlen := congrArg (fun w : FreeGroup (Unit ⊕ Unit) ↦ w.toWord.length) h1
        rw [FreeGroup.toWord_of_pow, toWord_bmwSquareRel] at hlen
        simp at hlen
  let u : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₂) :=
    ⟨(), true, fun h' ↦ False.elim (hA h')⟩
  let v : BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₂) :=
    ⟨(), true, fun h' ↦ False.elim (hX h')⟩
  let p₁ : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₂) ×
      BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₂) :=
    (⟨(), true, fun h' ↦ False.elim (hA h')⟩, ⟨(), true, fun h' ↦ False.elim (hX h')⟩)
  let p₂ : BMWSignedLetter (bmwOrderTwoGensA bmwNonUniqueCornerRelators₂) ×
      BMWSignedLetter (bmwOrderTwoGensX bmwNonUniqueCornerRelators₂) :=
    (⟨(), false, fun h' ↦ False.elim (hA h')⟩, ⟨(), false, fun h' ↦ False.elim (hX h')⟩)
  have hp1 : bmwSquareWord u p₁.1 v p₁.2 ∈ bmwNonUniqueCornerRelators₂ := by
    have heq : bmwSquareWord u p₁.1 v p₁.2 =
        bmwSquareRel () () true true () () true true := rfl
    rw [heq]
    exact Set.mem_insert _ _
  have hp2 : bmwSquareWord u.inv p₂.1.inv p₂.2.inv v.inv ∈ bmwNonUniqueCornerRelators₂ := by
    have hs1 : u.inv.sign = false := BMWSignedLetter.inv_sign_of_notMem (u := u) hA
    have hs2 : p₂.1.inv.sign = true := BMWSignedLetter.inv_sign_of_notMem (u := p₂.1) hA
    have hs3 : p₂.2.inv.sign = true := BMWSignedLetter.inv_sign_of_notMem (u := p₂.2) hX
    have hs4 : v.inv.sign = false := BMWSignedLetter.inv_sign_of_notMem (u := v) hX
    have heq : bmwSquareWord u.inv p₂.1.inv p₂.2.inv v.inv =
        bmwSquareRel () () false true () () true false := by
      rw [bmwSquareWord_def, hs1, hs2, hs3, hs4]
    rw [heq]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have heq := (h.2.2.2 u v).unique (Or.inl hp1) (Or.inr (Or.inr (Or.inl hp2)))
  have hsa := congrArg (fun z ↦ z.1.sign) heq
  simp [p₁, p₂] at hsa

end ReducibilityAndWitnesses

end Group

end
