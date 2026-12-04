/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Push

/-!
# Pointed Coproducts and Universal Property of the Pointed Wedge Sum

This module constructs the pointed coproduct (wedge sum) $\bigvee_{i \in I} X_i$ of an indexed
family of pointed types $(X_i, 0)$, realized as the subtype of dependent tuples with at most one
nonzero coordinate, equipped with `DFunLike` coordinate evaluation, canonical summand inclusions
bridged to `Pi.single`, unique summand decomposition and induction, universal property equivalence
for basepoint-preserving maps, canonical equivalence with the `Option` of the punctured `Sigma` sum
$\sum_{i \in I} \{x \in X_i \mid x \ne 0\}$, and functoriality along familywise
basepoint-preserving maps, equivalences, and index bijections. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Equiv.IsPointedWedgeTuple`: predicate asserting that a dependent tuple
  $w : \prod_{i \in I} X_i$ has at most one nonzero coordinate.
* `PaperLib.Equiv.PointedWedge`: the pointed coproduct $\bigvee_{i \in I} X_i$ of pointed types,
  with coordinate projection `PaperLib.Equiv.PointedWedge.val`, `DFunLike` coercion, basepoint
  `PaperLib.Equiv.PointedWedge.zero`, and summand inclusion `PaperLib.Equiv.PointedWedge.single`.
* `PaperLib.Equiv.PointedWedge.desc`, `PaperLib.Equiv.PointedWedge.pointedMapEquiv`: induced
  coproduct map and universal property equivalence for basepoint-preserving maps.
* `PaperLib.Equiv.PointedWedge.equivOptionSigma`: canonical bijection between
  `PaperLib.Equiv.PointedWedge I X` and `Option (Σ i : I, {x : X i // x ≠ 0})`.
* `PaperLib.Equiv.PointedWedge.map`, `PaperLib.Equiv.PointedWedge.mapEquiv`,
  `PaperLib.Equiv.PointedWedge.reindexCoord`, `PaperLib.Equiv.PointedWedge.reindex`: functoriality
  along basepoint-preserving families of maps, pointed equivalences, and index equivalences.

## Main results

* `PaperLib.Equiv.isPointedWedgeTuple_iff`, `PaperLib.Equiv.isPointedWedgeTuple_zero`,
  `PaperLib.Equiv.isPointedWedgeTuple_single`, `PaperLib.Equiv.exists_isPointedWedgeTuple`,
  `PaperLib.Equiv.exists_not_isPointedWedgeTuple`: characterization, basepoint/inclusion
  closure, and general existence/separation results for `IsPointedWedgeTuple`.
* `PaperLib.Equiv.PointedWedge.ext`, `PaperLib.Equiv.PointedWedge.prop`,
  `PaperLib.Equiv.PointedWedge.eq_of_ne_zero`, `PaperLib.Equiv.PointedWedge.single_injective`,
  `PaperLib.Equiv.PointedWedge.single_eq_zero_iff`,
  `PaperLib.Equiv.PointedWedge.eq_zero_or_exists_eq_single`,
  `PaperLib.Equiv.PointedWedge.eq_zero_or_existsUnique_eq_single`,
  `PaperLib.Equiv.PointedWedge.ind`: extensionality, single-inclusion API, unique summand
  decomposition, and induction principle.
* `PaperLib.Equiv.PointedWedge.desc_zero`, `PaperLib.Equiv.PointedWedge.desc_apply_of_ne_zero`,
  `PaperLib.Equiv.PointedWedge.desc_single`,
  `PaperLib.Equiv.PointedWedge.eq_desc_of_comp_single`: evaluation and uniqueness laws for the
  coproduct map.
* `PaperLib.Equiv.PointedWedge.equivOptionSigma_zero`,
  `PaperLib.Equiv.PointedWedge.equivOptionSigma_apply_of_ne_zero`,
  `PaperLib.Equiv.PointedWedge.equivOptionSigma_single`,
  `PaperLib.Equiv.PointedWedge.equivOptionSigma_symm_none`,
  `PaperLib.Equiv.PointedWedge.equivOptionSigma_symm_some`,
  `PaperLib.Equiv.PointedWedge.equivOptionSigma_symm_apply`: forward and inverse formulas for the
  punctured-sum representation.
* `PaperLib.Equiv.PointedWedge.map_id`, `PaperLib.Equiv.PointedWedge.map_comp`,
  `PaperLib.Equiv.PointedWedge.mapEquiv_refl`, `PaperLib.Equiv.PointedWedge.mapEquiv_trans`,
  `PaperLib.Equiv.PointedWedge.reindex_refl`, `PaperLib.Equiv.PointedWedge.reindex_trans`:
  functoriality of `map`, `mapEquiv`, and `reindex`.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.
* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Ch. 0 (Some
  Underlying Geometric Notions: Wedge Sums), ISBN 0-521-79540-0, Zbl 1044.55001.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 3
  (Universal Properties and Limits: Coproducts), ISBN 048680903X.

## Tags

equiv, pointed set, coproduct, wedge sum, Pi.single, universal property
-/

public section

namespace PaperLib.Equiv

section IsPointedWedgeTuple

/-- A dependent tuple $w : \prod_{i \in I} X_i$ belongs to the pointed wedge sum if at most one
coordinate is nonzero. -/
@[expose] def IsPointedWedgeTuple {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]
    (w : ∀ i : I, X i) : Prop :=
  ∀ i j : I, i ≠ j → w i = 0 ∨ w j = 0

/-- Propositional equality unfolding `PaperLib.Equiv.IsPointedWedgeTuple`. -/
theorem isPointedWedgeTuple_def {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]
    (w : ∀ i : I, X i) :
    IsPointedWedgeTuple w = (∀ i j : I, i ≠ j → w i = 0 ∨ w j = 0) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Equiv.IsPointedWedgeTuple`. -/
@[grind =]
theorem isPointedWedgeTuple_iff {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]
    (w : ∀ i : I, X i) :
    IsPointedWedgeTuple w ↔ ∀ i j : I, i ≠ j → w i = 0 ∨ w j = 0 :=
  Iff.rfl

/-- The identically zero tuple belongs to the pointed wedge sum. -/
theorem isPointedWedgeTuple_zero {I : Type*} {X : I → Type*} [∀ i, Zero (X i)] :
    IsPointedWedgeTuple (0 : ∀ i : I, X i) :=
  fun _ _ _ ↦ Or.inl rfl

/-- Every single-coordinate tuple given by `Pi.single` at `(i, x)` belongs to the pointed wedge
sum. -/
theorem isPointedWedgeTuple_single {I : Type*} {X : I → Type*} [∀ i, Zero (X i)] [DecidableEq I]
    (i : I) (x : X i) : IsPointedWedgeTuple (Pi.single (M := X) i x) := by
  intro j k hjk
  by_cases hji : j = i
  · exact Or.inr (Pi.single_eq_of_ne (fun h ↦ hjk (hji.trans h.symm)) x)
  · exact Or.inl (Pi.single_eq_of_ne hji x)

/-- Every family of pointed types $(X_i, 0)_{i \in I}$ admits a tuple satisfying
`PaperLib.Equiv.IsPointedWedgeTuple`. -/
theorem exists_isPointedWedgeTuple {I : Type*} {X : I → Type*} [∀ i, Zero (X i)] :
    ∃ w : ∀ i, X i, IsPointedWedgeTuple w :=
  ⟨0, isPointedWedgeTuple_zero⟩

/-- Over a nontrivial index type `I`, if each `X i` contains a nonzero element, then
`∀ i, X i` admits a tuple not satisfying `PaperLib.Equiv.IsPointedWedgeTuple`. -/
theorem exists_not_isPointedWedgeTuple {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]
    [Nontrivial I] (hX : ∀ i, ∃ x : X i, x ≠ 0) :
    ∃ w : ∀ i, X i, ¬ IsPointedWedgeTuple w := by
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne I
  refine ⟨fun i ↦ Classical.choose (hX i), fun hw ↦ ?_⟩
  exact (hw i₁ i₂ hi).elim (Classical.choose_spec (hX i₁)) (Classical.choose_spec (hX i₂))

end IsPointedWedgeTuple

/-- The pointed wedge sum $\bigvee_{i \in I} X_i$ of a family of pointed types $(X_i, 0)_{i \in I}$,
realized as the subtype of dependent tuples with at most one nonzero coordinate. -/
@[expose] def PointedWedge (I : Type*) (X : I → Type*) [∀ i, Zero (X i)] : Type _ :=
  {w : ∀ i : I, X i // IsPointedWedgeTuple w}

namespace PointedWedge

section Basic

variable {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]

/-- Underlying dependent coordinate family of an element of `PaperLib.Equiv.PointedWedge I X`. -/
def val (w : PointedWedge I X) : ∀ i : I, X i :=
  Subtype.val w

/-- Unfolded definition of `PaperLib.Equiv.PointedWedge.val` as `Subtype.val`. -/
theorem val_def (w : PointedWedge I X) : w.val = Subtype.val w := by
  rfl

/-- Coordinate evaluation on `PaperLib.Equiv.PointedWedge I X` as a dependent function
`∀ i : I, X i`. -/
instance instDFunLike : DFunLike (PointedWedge I X) I X where
  coe := val
  coe_injective _ _ h := by exact Subtype.ext h

/-- `PaperLib.Equiv.PointedWedge.val` agrees with the `DFunLike` coercion to functions. -/
@[simp, grind =]
theorem val_eq_coe (w : PointedWedge I X) : w.val = ⇑w := by
  rfl

/-- Two elements of `PaperLib.Equiv.PointedWedge I X` are equal if their coordinates agree at every
index. -/
@[ext]
theorem ext {w₁ w₂ : PointedWedge I X} (h : ∀ i, w₁ i = w₂ i) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

/-- For any `w : PointedWedge I X` and distinct indices `i ≠ j`, at least one of `w i` or `w j`
vanishes. -/
theorem prop (w : PointedWedge I X) {i j : I} (hij : i ≠ j) : w i = 0 ∨ w j = 0 :=
  Subtype.property w i j hij

/-- At most one coordinate of `w : PointedWedge I X` is nonzero: if `w i ≠ 0` and `w j ≠ 0`,
then `i = j`. -/
theorem eq_of_ne_zero (w : PointedWedge I X) {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) : i = j := by
  by_contra hij
  exact (w.prop hij).elim hi hj

/-- The zero basepoint of `PaperLib.Equiv.PointedWedge I X`, given by the identically zero
tuple. -/
def zero : PointedWedge I X :=
  (⟨0, isPointedWedgeTuple_zero⟩ : Subtype _)

/-- Unfolded definition of `PaperLib.Equiv.PointedWedge.zero`. -/
theorem zero_def :
    (zero : PointedWedge I X) = (⟨0, isPointedWedgeTuple_zero⟩ : Subtype _) := by
  rfl

/-- `Zero` instance on `PaperLib.Equiv.PointedWedge I X`. -/
instance instZero : Zero (PointedWedge I X) :=
  ⟨zero⟩

/-- `Inhabited` instance on `PaperLib.Equiv.PointedWedge I X` with default element `0`. -/
instance instInhabited : Inhabited (PointedWedge I X) :=
  ⟨0⟩

/-- Underlying coordinate family of the basepoint `0` in `PaperLib.Equiv.PointedWedge I X`. -/
@[grind =]
theorem coe_zero : ⇑(0 : PointedWedge I X) = 0 := by
  rfl

/-- Evaluating `0 : PointedWedge I X` at any index `i : I` yields `0`. -/
@[simp, grind =]
theorem zero_apply (i : I) : (0 : PointedWedge I X) i = 0 := by
  rfl

/-- Over an empty index type `I`, `PaperLib.Equiv.PointedWedge I X` has `0` as its unique
element. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (PointedWedge I X) where
  default := 0
  uniq _ := ext fun i ↦ isEmptyElim i

end Basic

section Single

variable {I : Type*} {X : I → Type*} [∀ i, Zero (X i)] [DecidableEq I]

/-- Canonical pointed inclusion of the `i`-th summand `X i` into
`PaperLib.Equiv.PointedWedge I X`. -/
def single (i : I) (x : X i) : PointedWedge I X :=
  (⟨Pi.single i x, isPointedWedgeTuple_single i x⟩ : Subtype _)

/-- Unfolded definition of `PaperLib.Equiv.PointedWedge.single`. -/
theorem single_def (i : I) (x : X i) :
    single i x = (⟨Pi.single i x, isPointedWedgeTuple_single i x⟩ : Subtype _) := by
  rfl

/-- The underlying dependent function of `PaperLib.Equiv.PointedWedge.single i x` equals
`Pi.single i x`. -/
@[grind =]
theorem coe_single (i : I) (x : X i) : ⇑(single i x) = Pi.single i x := by
  rfl

/-- Evaluating `PaperLib.Equiv.PointedWedge.single i x` at coordinate `i` yields `x`. -/
@[simp, grind =]
theorem single_same (i : I) (x : X i) : single i x i = x :=
  Pi.single_eq_same i x

/-- Evaluating `PaperLib.Equiv.PointedWedge.single i x` at coordinate `j ≠ i` yields `0`. -/
@[simp, grind =]
theorem single_of_ne {i j : I} (x : X i) (h : j ≠ i) : single i x j = 0 :=
  Pi.single_eq_of_ne h x

/-- `PaperLib.Equiv.PointedWedge.single i` preserves the basepoint `0`. -/
@[simp, grind =]
theorem single_zero (i : I) : single i (0 : X i) = 0 :=
  Subtype.ext (Pi.single_zero i)

/-- Coordinate evaluation at `i` is a left inverse to `PaperLib.Equiv.PointedWedge.single i`. -/
theorem leftInverse_apply_single (i : I) :
    Function.LeftInverse (fun w : PointedWedge I X ↦ w i) (single i) :=
  single_same i

/-- Each summand inclusion `PaperLib.Equiv.PointedWedge.single i` is injective. -/
theorem single_injective (i : I) : Function.Injective (single (X := X) i) :=
  (leftInverse_apply_single i).injective

/-- Injectivity equivalence for `PaperLib.Equiv.PointedWedge.single i`. -/
@[simp]
theorem single_inj (i : I) {x y : X i} : single i x = single i y ↔ x = y :=
  (single_injective i).eq_iff

/-- `PaperLib.Equiv.PointedWedge.single i x` equals `0` if and only if `x = 0`. -/
@[simp, grind =]
theorem single_eq_zero_iff (i : I) (x : X i) : single i x = 0 ↔ x = 0 :=
  ⟨fun h ↦ single_injective i (h.trans (single_zero i).symm), fun h ↦ h ▸ single_zero i⟩

/-- If `w : PointedWedge I X` has `w i ≠ 0`, then `single i (w i) = w`. -/
theorem single_apply_eq_self_of_ne_zero {w : PointedWedge I X} {i : I} (hi : w i ≠ 0) :
    single i (w i) = w := by
  ext j
  by_cases hji : j = i
  · subst hji
    exact single_same j (w j)
  · rw [single_of_ne _ hji]
    exact ((w.prop hji).resolve_right hi).symm

/-- Every element `w : PointedWedge I X` is either `0` or `single i (w i)` for some index `i : I`
with `w i ≠ 0`. -/
theorem eq_zero_or_exists_eq_single (w : PointedWedge I X) :
    w = 0 ∨ ∃ i : I, w i ≠ 0 ∧ w = single i (w i) := by
  by_cases h : ∃ i : I, w i ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨i, hi, (single_apply_eq_self_of_ne_zero hi).symm⟩
  · push Not at h
    exact Or.inl (ext h)

/-- Every element `w : PointedWedge I X` is either `0` or `single i (w i)` for a unique index
`i : I` with `w i ≠ 0`. -/
theorem eq_zero_or_existsUnique_eq_single (w : PointedWedge I X) :
    w = 0 ∨ ∃! i : I, w i ≠ 0 ∧ w = single i (w i) := by
  rcases eq_zero_or_exists_eq_single w with rfl | ⟨i, hi, hw⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, ⟨hi, hw⟩, fun j ⟨hj, _⟩ ↦ w.eq_of_ne_zero hj hi⟩

/-- Elimination principle for `PaperLib.Equiv.PointedWedge I X`: to prove a property for all `w`,
it suffices to prove it for `0` and for `single i x` with `x ≠ 0`. -/
@[elab_as_elim]
theorem ind {motive : PointedWedge I X → Prop} (zero : motive 0)
    (single : ∀ (i : I) (x : X i), x ≠ 0 → motive (PointedWedge.single i x))
    (w : PointedWedge I X) : motive w := by
  rcases eq_zero_or_exists_eq_single w with rfl | ⟨i, hi, hw⟩
  · exact zero
  · rw [hw]
    exact single i (w i) hi

end Single

section UniversalProperty

variable {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]

/-- Induced coproduct map out of `PaperLib.Equiv.PointedWedge I X` into a pointed target
`(Y, y₀)`. -/
noncomputable def desc {Y : Type*} (y₀ : Y) (f : ∀ i : I, X i → Y) (w : PointedWedge I X) : Y := by
  classical
  exact if h : ∃ i : I, w i ≠ 0 then
      f (Classical.choose h) (w (Classical.choose h))
    else y₀

/-- Unfolded definition of `PaperLib.Equiv.PointedWedge.desc`. -/
theorem desc_def {Y : Type*} (y₀ : Y) (f : ∀ i : I, X i → Y) (w : PointedWedge I X) :
    desc y₀ f w =
      @dite Y (∃ i : I, w i ≠ 0) (Classical.propDecidable _)
        (fun h ↦ f (Classical.choose h) (w (Classical.choose h))) (fun _ ↦ y₀) := by
  rfl

/-- `PaperLib.Equiv.PointedWedge.desc` maps `0` to the target basepoint `y₀`. -/
@[simp, grind =]
theorem desc_zero {Y : Type*} (y₀ : Y) (f : ∀ i : I, X i → Y) :
    desc y₀ f (0 : PointedWedge I X) = y₀ := by
  simp [desc]

/-- Whenever `w i ≠ 0`, `PaperLib.Equiv.PointedWedge.desc y₀ f w` evaluates to `f i (w i)`. -/
theorem desc_apply_of_ne_zero {Y : Type*} (y₀ : Y) (f : ∀ i : I, X i → Y)
    {w : PointedWedge I X} {i : I} (hi : w i ≠ 0) :
    desc y₀ f w = f i (w i) := by
  classical
  dsimp only [desc]
  split_ifs with hex
  · have hchoose : Classical.choose hex = i := w.eq_of_ne_zero (Classical.choose_spec hex) hi
    exact congrArg (fun j ↦ f j (w j)) hchoose
  · exact False.elim (hex ⟨i, hi⟩)

/-- `PaperLib.Equiv.PointedWedge.desc` restricts to `f i` along each summand inclusion
`PaperLib.Equiv.PointedWedge.single i` when each `f i` preserves the basepoint. -/
@[simp, grind =]
theorem desc_single [DecidableEq I] {Y : Type*} (y₀ : Y) (f : ∀ i : I, X i → Y)
    (hf : ∀ i : I, f i 0 = y₀) (i : I) (x : X i) :
    desc y₀ f (single i x) = f i x := by
  by_cases hx : x = 0
  · rw [hx, single_zero, desc_zero, hf i]
  · have hi : single i x i ≠ 0 := by rwa [single_same]
    rw [desc_apply_of_ne_zero y₀ f hi, single_same]

/-- Universal property uniqueness: a basepoint-preserving map out of
`PaperLib.Equiv.PointedWedge I X` is uniquely determined by its compositions with
`PaperLib.Equiv.PointedWedge.single i` for all `i : I`. -/
theorem eq_desc_of_comp_single [DecidableEq I] {Y : Type*} (y₀ : Y)
    (f : ∀ i : I, X i → Y) (g : PointedWedge I X → Y)
    (hg0 : g 0 = y₀) (hgs : ∀ (i : I) (x : X i), g (single i x) = f i x) :
    g = desc y₀ f := by
  have hf0 : ∀ i : I, f i 0 = y₀ := fun i ↦ by rw [← hgs i 0, single_zero, hg0]
  ext w
  induction w using ind with
  | zero => rw [hg0, desc_zero]
  | single i x _ => rw [hgs, desc_single y₀ f hf0]

/-- Canonical equivalence between basepoint-preserving maps out of
`PaperLib.Equiv.PointedWedge I X` and indexed families of basepoint-preserving maps out of each
summand `X i`. -/
noncomputable def pointedMapEquiv [DecidableEq I] {Y : Type*} (y₀ : Y) :
    {g : PointedWedge I X → Y // g 0 = y₀} ≃
      {f : ∀ i : I, X i → Y // ∀ i : I, f i 0 = y₀} where
  toFun g := ⟨fun i x ↦ g.1 (single i x), fun i ↦ (congrArg g.1 (single_zero i)).trans g.2⟩
  invFun f := ⟨desc y₀ f.1, desc_zero y₀ f.1⟩
  left_inv g := Subtype.ext (eq_desc_of_comp_single y₀ _ g.1 g.2 (fun _ _ ↦ rfl)).symm
  right_inv f := Subtype.ext (funext fun i ↦ funext fun x ↦ desc_single y₀ f.1 f.2 i x)

/-- Unfolded definition of the forward map of `PaperLib.Equiv.PointedWedge.pointedMapEquiv`. -/
theorem pointedMapEquiv_def [DecidableEq I] {Y : Type*} (y₀ : Y)
    (g : {g : PointedWedge I X → Y // g 0 = y₀}) :
    (pointedMapEquiv y₀ g).1 = fun i x ↦ g.1 (single i x) := by
  rfl

/-- Forward application of `PaperLib.Equiv.PointedWedge.pointedMapEquiv` precomposes with
`PaperLib.Equiv.PointedWedge.single i`. -/
@[simp, grind =]
theorem pointedMapEquiv_apply [DecidableEq I] {Y : Type*} (y₀ : Y)
    (g : {g : PointedWedge I X → Y // g 0 = y₀}) (i : I) (x : X i) :
    (pointedMapEquiv y₀ g).1 i x = g.1 (single i x) := by
  rfl

/-- Inverse application of `PaperLib.Equiv.PointedWedge.pointedMapEquiv` applies
`PaperLib.Equiv.PointedWedge.desc y₀`. -/
@[simp, grind =]
theorem pointedMapEquiv_symm_apply [DecidableEq I] {Y : Type*} (y₀ : Y)
    (f : {f : ∀ i : I, X i → Y // ∀ i : I, f i 0 = y₀}) (w : PointedWedge I X) :
    ((pointedMapEquiv y₀).symm f).1 w = desc y₀ f.1 w := by
  rfl

end UniversalProperty

section PuncturedSum

variable {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]

/-- Canonical bijection between `PaperLib.Equiv.PointedWedge I X` and `Option` of the punctured
dependent sum `Σ i : I, {x : X i // x ≠ 0}`, sending `0` to `none` and `single i x` (for `x ≠ 0`)
to `some ⟨i, ⟨x, hx⟩⟩`. -/
noncomputable def equivOptionSigma :
    PointedWedge I X ≃ Option (Σ i : I, {x : X i // x ≠ 0}) where
  toFun w := by
    classical
    exact if h : ∃ i : I, w i ≠ 0 then
        some ⟨Classical.choose h, ⟨w (Classical.choose h), Classical.choose_spec h⟩⟩
      else none
  invFun
    | none => 0
    | some s => by classical exact single s.1 s.2.1
  left_inv w := by
    classical
    dsimp only
    split_ifs with h
    · exact single_apply_eq_self_of_ne_zero (Classical.choose_spec h)
    · push Not at h
      exact (ext h).symm
  right_inv o := by
    classical
    cases o with
    | none => simp
    | some s =>
      rcases s with ⟨i, ⟨x, hx⟩⟩
      dsimp only
      split_ifs with hex
      · have hchoose : Classical.choose hex = i := by
          by_contra hne
          exact Classical.choose_spec hex (single_of_ne x hne)
        have hsig : ∀ (j : I) (hj : single i x j ≠ 0), j = i →
            (⟨j, ⟨single i x j, hj⟩⟩ : Σ k : I, {y : X k // y ≠ 0}) = ⟨i, ⟨x, hx⟩⟩ := by
          rintro j hj rfl
          congr 1
          exact Subtype.ext (single_same j x)
        exact congrArg some (hsig (Classical.choose hex) (Classical.choose_spec hex) hchoose)
      · exact False.elim (hex ⟨i, by rwa [single_same]⟩)

/-- `PaperLib.Equiv.PointedWedge.equivOptionSigma` maps `0` to `none`. -/
@[simp, grind =]
theorem equivOptionSigma_zero : equivOptionSigma (0 : PointedWedge I X) = none := by
  simp [equivOptionSigma]

/-- If `w i ≠ 0`, `PaperLib.Equiv.PointedWedge.equivOptionSigma w` evaluates to
`some ⟨i, ⟨w i, hi⟩⟩`. -/
theorem equivOptionSigma_apply_of_ne_zero {w : PointedWedge I X} {i : I} (hi : w i ≠ 0) :
    equivOptionSigma w = some ⟨i, ⟨w i, hi⟩⟩ := by
  classical
  dsimp only [equivOptionSigma, _root_.Equiv.coe_fn_mk]
  split_ifs with hex
  · have hchoose : Classical.choose hex = i := w.eq_of_ne_zero (Classical.choose_spec hex) hi
    have hsig : ∀ (j : I) (hj : w j ≠ 0), j = i →
        (⟨j, ⟨w j, hj⟩⟩ : Σ k : I, {y : X k // y ≠ 0}) = ⟨i, ⟨w i, hi⟩⟩ := by
      rintro j _ rfl
      rfl
    exact congrArg some (hsig (Classical.choose hex) (Classical.choose_spec hex) hchoose)
  · exact False.elim (hex ⟨i, hi⟩)

/-- `PaperLib.Equiv.PointedWedge.equivOptionSigma` maps `single i x` with `x ≠ 0` to
`some ⟨i, ⟨x, hx⟩⟩`. -/
@[simp, grind =]
theorem equivOptionSigma_single [DecidableEq I] (i : I) {x : X i} (hx : x ≠ 0) :
    equivOptionSigma (single i x) = some ⟨i, ⟨x, hx⟩⟩ := by
  have hi : single i x i ≠ 0 := by rwa [single_same]
  rw [equivOptionSigma_apply_of_ne_zero hi]
  congr 2
  exact Subtype.ext (single_same i x)

/-- The inverse of `PaperLib.Equiv.PointedWedge.equivOptionSigma` maps `none` to `0`. -/
@[simp, grind =]
theorem equivOptionSigma_symm_none :
    equivOptionSigma.symm (none : Option (Σ i : I, {x : X i // x ≠ 0})) = 0 := by
  rfl

/-- The inverse of `PaperLib.Equiv.PointedWedge.equivOptionSigma` maps `some ⟨i, x⟩` to
`single i x.1`. -/
@[simp, grind =]
theorem equivOptionSigma_symm_some [DecidableEq I] (i : I) (x : {x : X i // x ≠ 0}) :
    equivOptionSigma.symm (some ⟨i, x⟩) = single i x.1 := by
  ext j
  dsimp only [equivOptionSigma, _root_.Equiv.coe_fn_symm_mk]
  by_cases hji : j = i
  · subst hji
    rw [@single_same I X _ (Classical.decEq I) j x.1, single_same]
  · rw [@single_of_ne I X _ (Classical.decEq I) i j x.1 hji, single_of_ne _ hji]

/-- Explicit `Option.elim` formula for the inverse of
`PaperLib.Equiv.PointedWedge.equivOptionSigma`. -/
theorem equivOptionSigma_symm_apply [DecidableEq I]
    (o : Option (Σ i : I, {x : X i // x ≠ 0})) :
    equivOptionSigma.symm o = o.elim 0 (fun s ↦ single s.1 s.2.1) := by
  cases o with
  | none => rfl
  | some s => exact equivOptionSigma_symm_some s.1 s.2

end PuncturedSum

section Functoriality

variable {I : Type*} {X : I → Type*} [∀ i, Zero (X i)]

/-- Functorial action of a family of basepoint-preserving maps `f i : X i → Y i` on
`PaperLib.Equiv.PointedWedge`. -/
def map {Y : I → Type*} [∀ i, Zero (Y i)] (f : ∀ i : I, X i → Y i)
    (hf : ∀ i : I, f i 0 = 0) (w : PointedWedge I X) : PointedWedge I Y :=
  (⟨fun i ↦ f i (w i), fun _ _ hij ↦
    (w.prop hij).imp (fun hi ↦ (congrArg (f _) hi).trans (hf _))
      (fun hj ↦ (congrArg (f _) hj).trans (hf _))⟩ : Subtype _)

/-- Unfolded definition of the underlying coordinate family of
`PaperLib.Equiv.PointedWedge.map`. -/
theorem map_def {Y : I → Type*} [∀ i, Zero (Y i)] (f : ∀ i : I, X i → Y i)
    (hf : ∀ i : I, f i 0 = 0) (w : PointedWedge I X) :
    ⇑(map f hf w) = fun i ↦ f i (w i) := by
  rfl

/-- Evaluating `PaperLib.Equiv.PointedWedge.map f hf w` at coordinate `i` yields `f i (w i)`. -/
@[simp, grind =]
theorem map_apply {Y : I → Type*} [∀ i, Zero (Y i)] (f : ∀ i : I, X i → Y i)
    (hf : ∀ i : I, f i 0 = 0) (w : PointedWedge I X) (i : I) :
    map f hf w i = f i (w i) := by
  rfl

/-- `PaperLib.Equiv.PointedWedge.map` preserves the basepoint `0`. -/
@[simp, grind =]
theorem map_zero {Y : I → Type*} [∀ i, Zero (Y i)] (f : ∀ i : I, X i → Y i)
    (hf : ∀ i : I, f i 0 = 0) :
    map f hf (0 : PointedWedge I X) = 0 := by
  ext i
  simp only [map_apply, zero_apply, hf]

/-- `PaperLib.Equiv.PointedWedge.map` commutes with summand inclusions
`PaperLib.Equiv.PointedWedge.single`. -/
@[simp, grind =]
theorem map_single [DecidableEq I] {Y : I → Type*} [∀ i, Zero (Y i)]
    (f : ∀ i : I, X i → Y i) (hf : ∀ i : I, f i 0 = 0) (i : I) (x : X i) :
    map f hf (single i x) = single i (f i x) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [map_apply, single_same]
  · rw [map_apply, single_of_ne _ hji, single_of_ne _ hji, hf j]

/-- `PaperLib.Equiv.PointedWedge.map` of the identity family is the identity map. -/
@[simp, grind =]
theorem map_id : PointedWedge.map (X := X) (fun _ x ↦ x) (fun _ ↦ rfl) = id := by
  funext w
  ext i
  rfl

/-- `PaperLib.Equiv.PointedWedge.map` respects familywise composition of basepoint-preserving
maps. -/
theorem map_comp {Y Z : I → Type*} [∀ i, Zero (Y i)] [∀ i, Zero (Z i)]
    (g : ∀ i : I, Y i → Z i) (hg : ∀ i : I, g i 0 = 0)
    (f : ∀ i : I, X i → Y i) (hf : ∀ i : I, f i 0 = 0) (w : PointedWedge I X) :
    PointedWedge.map g hg (PointedWedge.map f hf w) =
      PointedWedge.map (fun i x ↦ g i (f i x)) (fun i ↦ by rw [hf i, hg i]) w := by
  rfl

/-- Functorial equivalence between pointed wedge sums induced by a family of basepoint-preserving
equivalences `e i : X i ≃ Y i`. -/
def mapEquiv {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) : PointedWedge I X ≃ PointedWedge I Y where
  toFun := PointedWedge.map (fun i ↦ e i) he
  invFun := PointedWedge.map (fun i ↦ (e i).symm)
    (fun i ↦ by rw [← he i, _root_.Equiv.symm_apply_apply])
  left_inv w := by ext i; simp only [map_apply, _root_.Equiv.symm_apply_apply]
  right_inv w := by ext i; simp only [map_apply, _root_.Equiv.apply_symm_apply]

/-- Unfolded definition of the forward map of `PaperLib.Equiv.PointedWedge.mapEquiv`. -/
theorem mapEquiv_def {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) (w : PointedWedge I X) :
    mapEquiv e he w = map (fun i ↦ e i) he w := by
  rfl

/-- Evaluating `PaperLib.Equiv.PointedWedge.mapEquiv e he w` at coordinate `i` yields
`e i (w i)`. -/
@[simp, grind =]
theorem mapEquiv_apply {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) (w : PointedWedge I X) (i : I) :
    mapEquiv e he w i = e i (w i) := by
  rfl

/-- The inverse of `PaperLib.Equiv.PointedWedge.mapEquiv e he` is
`PaperLib.Equiv.PointedWedge.mapEquiv` of the familywise inverses. -/
@[simp, grind =]
theorem mapEquiv_symm {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) :
    (mapEquiv e he).symm =
      mapEquiv (fun i ↦ (e i).symm) (fun i ↦ by rw [← he i, _root_.Equiv.symm_apply_apply]) := by
  rfl

/-- Evaluating `(PaperLib.Equiv.PointedWedge.mapEquiv e he).symm w` at coordinate `i` yields
`(e i).symm (w i)`. -/
@[grind =]
theorem mapEquiv_symm_apply {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) (w : PointedWedge I Y) (i : I) :
    (mapEquiv e he).symm w i = (e i).symm (w i) := by
  rfl

/-- `PaperLib.Equiv.PointedWedge.mapEquiv` of `Equiv.refl` is `Equiv.refl`. -/
@[simp, grind =]
theorem mapEquiv_refl :
    mapEquiv (fun i : I ↦ _root_.Equiv.refl (X i)) (fun _ ↦ rfl) =
      _root_.Equiv.refl (PointedWedge I X) :=
  _root_.Equiv.ext fun _ ↦ ext fun _ ↦ rfl

/-- `PaperLib.Equiv.PointedWedge.mapEquiv` respects `Equiv.trans` of basepoint-preserving
equivalences. -/
theorem mapEquiv_trans {Y Z : I → Type*} [∀ i, Zero (Y i)] [∀ i, Zero (Z i)]
    (e₁ : ∀ i : I, X i ≃ Y i) (he₁ : ∀ i : I, e₁ i 0 = 0)
    (e₂ : ∀ i : I, Y i ≃ Z i) (he₂ : ∀ i : I, e₂ i 0 = 0) :
    (mapEquiv e₁ he₁).trans (mapEquiv e₂ he₂) =
      mapEquiv (fun i ↦ (e₁ i).trans (e₂ i))
        (fun i ↦ by simp only [_root_.Equiv.trans_apply, he₁, he₂]) :=
  _root_.Equiv.ext fun _ ↦ ext fun _ ↦ rfl

/-- `PaperLib.Equiv.PointedWedge.mapEquiv` preserves the basepoint `0`. -/
@[simp]
theorem mapEquiv_zero {Y : I → Type*} [∀ i, Zero (Y i)] (e : ∀ i : I, X i ≃ Y i)
    (he : ∀ i : I, e i 0 = 0) :
    mapEquiv e he 0 = 0 :=
  map_zero (fun i ↦ e i) he

/-- `PaperLib.Equiv.PointedWedge.mapEquiv` commutes with summand inclusions
`PaperLib.Equiv.PointedWedge.single`. -/
@[simp]
theorem mapEquiv_single [DecidableEq I] {Y : I → Type*} [∀ i, Zero (Y i)]
    (e : ∀ i : I, X i ≃ Y i) (he : ∀ i : I, e i 0 = 0) (i : I) (x : X i) :
    mapEquiv e he (single i x) = single i (e i x) :=
  map_single (fun i ↦ e i) he i x

end Functoriality

section Reindex

variable {I : Type*}

/-- Dependent coordinate family on `J` obtained by transporting `w : ∀ i : I, Z (σ i)` along an
index equivalence `σ : I ≃ J`. -/
def reindexCoord {J : Type*} {Z : J → Type*} (σ : I ≃ J)
    (w : ∀ i : I, Z (σ i)) (j : J) : Z j :=
  Eq.mp (congrArg Z (σ.apply_symm_apply j)) (w (σ.symm j))

/-- Unfolded definition of `PaperLib.Equiv.PointedWedge.reindexCoord`. -/
theorem reindexCoord_def {J : Type*} {Z : J → Type*} (σ : I ≃ J)
    (w : ∀ i : I, Z (σ i)) (j : J) :
    reindexCoord σ w j = Eq.mp (congrArg Z (σ.apply_symm_apply j)) (w (σ.symm j)) := by
  rfl

/-- Evaluating `PaperLib.Equiv.PointedWedge.reindexCoord` along `σ : I ≃ J` at `σ i` recovers
`w i`. -/
theorem reindexCoord_apply {J : Type*} {Z : J → Type*} (σ : I ≃ J)
    (w : ∀ i : I, Z (σ i)) (i : I) :
    reindexCoord σ w (σ i) = w i := by
  have h : ∀ {i' : I} (_ : i' = i) (heq : σ i' = σ i),
      Eq.mp (congrArg Z heq) (w i') = w i := by
    rintro _ rfl _
    rfl
  exact h (σ.symm_apply_apply i) (σ.apply_symm_apply (σ i))

/-- Reindexing equivalence on `PaperLib.Equiv.PointedWedge` along an index equivalence
`σ : I ≃ J`. -/
def reindex {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)] (σ : I ≃ J) :
    PointedWedge I (fun i ↦ Z (σ i)) ≃ PointedWedge J Z where
  toFun w := (⟨reindexCoord σ w, fun j₁ j₂ hj ↦ by
    obtain ⟨i₁, rfl⟩ := σ.surjective j₁
    obtain ⟨i₂, rfl⟩ := σ.surjective j₂
    rw [reindexCoord_apply, reindexCoord_apply]
    exact w.prop (fun h ↦ hj (congrArg σ h))⟩ : Subtype _)
  invFun w := (⟨fun i ↦ w (σ i), fun _ _ hi ↦ w.prop (σ.injective.ne hi)⟩ : Subtype _)
  left_inv w := ext fun i ↦ reindexCoord_apply σ w i
  right_inv w := ext fun j ↦ by
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact reindexCoord_apply σ (fun i' ↦ w (σ i')) i

/-- Unfolded coordinate formula for `PaperLib.Equiv.PointedWedge.reindex`. -/
theorem reindex_def {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)] (σ : I ≃ J)
    (w : PointedWedge I (fun i ↦ Z (σ i))) (j : J) :
    reindex σ w j = reindexCoord σ w j := by
  rfl

/-- Evaluating `PaperLib.Equiv.PointedWedge.reindex σ w` at `σ i` yields `w i`. -/
@[simp, grind =]
theorem reindex_apply {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)] (σ : I ≃ J)
    (w : PointedWedge I (fun i ↦ Z (σ i))) (i : I) :
    reindex σ w (σ i) = w i :=
  reindexCoord_apply σ w i

/-- Evaluating `(PaperLib.Equiv.PointedWedge.reindex σ).symm w` at `i` yields `w (σ i)`. -/
@[simp, grind =]
theorem reindex_symm {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)] (σ : I ≃ J)
    (w : PointedWedge J Z) (i : I) :
    (reindex σ).symm w i = w (σ i) := by
  rfl

/-- Reindexing along `Equiv.refl I` is `Equiv.refl`. -/
@[simp]
theorem reindex_refl {X : I → Type*} [∀ i, Zero (X i)] :
    reindex (Z := X) (_root_.Equiv.refl I) = _root_.Equiv.refl (PointedWedge I X) :=
  _root_.Equiv.ext fun _ ↦ ext fun _ ↦ rfl

/-- Reindexing along `σ₁.trans σ₂` agrees with composing `reindex σ₁` and `reindex σ₂`. -/
theorem reindex_trans {J K : Type*} {Z : K → Type*} [∀ k, Zero (Z k)]
    (σ₁ : I ≃ J) (σ₂ : J ≃ K) :
    (reindex (Z := fun j ↦ Z (σ₂ j)) σ₁).trans (reindex (Z := Z) σ₂) =
      reindex (Z := Z) (σ₁.trans σ₂) :=
  _root_.Equiv.ext fun w ↦ ext fun k ↦ by
    obtain ⟨i₀, rfl⟩ := (σ₁.trans σ₂).surjective k
    exact ((reindexCoord_apply σ₂ _ (σ₁ i₀)).trans (reindexCoord_apply σ₁ w i₀)).trans
      (reindexCoord_apply (σ₁.trans σ₂) w i₀).symm

/-- `PaperLib.Equiv.PointedWedge.reindex` preserves the basepoint `0`. -/
@[simp, grind =]
theorem reindex_zero {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)] (σ : I ≃ J) :
    reindex (Z := Z) σ 0 = 0 := by
  apply (reindex σ).symm.injective
  rw [_root_.Equiv.symm_apply_apply]
  ext i
  rfl

/-- `PaperLib.Equiv.PointedWedge.reindex σ` maps `single i x` to `single (σ i) x`. -/
@[simp, grind =]
theorem reindex_single {J : Type*} {Z : J → Type*} [∀ j, Zero (Z j)]
    [DecidableEq I] [DecidableEq J] (σ : I ≃ J) (i : I) (x : Z (σ i)) :
    reindex σ (single i x) = single (σ i) x := by
  apply (reindex σ).symm.injective
  rw [_root_.Equiv.symm_apply_apply]
  ext i'
  by_cases hi : i' = i
  · subst hi
    simp only [single_same, reindex_symm]
  · have hσ : σ i' ≠ σ i := σ.injective.ne hi
    simp only [single_of_ne _ hi, reindex_symm, single_of_ne _ hσ]

end Reindex

end PointedWedge

section Examples

-- Non-vacuity and separation examples on `Fin 2 → ℕ`: `(1, 0)` belongs to the pointed wedge sum
-- while `(1, 1)` does not, and `desc` / `equivOptionSigma` / `reindex` behave faithfully on
-- nonzero summand elements.
example :
    IsPointedWedgeTuple (Pi.single (M := fun _ : Fin 2 ↦ ℕ) 0 1) ∧
      ¬ IsPointedWedgeTuple (fun _ : Fin 2 ↦ (1 : ℕ)) := by
  refine ⟨isPointedWedgeTuple_single 0 1, fun hw ↦ ?_⟩
  rw [isPointedWedgeTuple_iff] at hw
  exact (hw 0 1 (by decide)).elim Nat.one_ne_zero Nat.one_ne_zero

example :
    PointedWedge.desc (I := Fin 2) (X := fun _ ↦ ℕ) (0 : ℕ)
        (fun _ n ↦ 2 * n) (PointedWedge.single 1 3) = 6 ∧
      PointedWedge.equivOptionSigma (PointedWedge.single (X := fun _ : Fin 2 ↦ ℕ) 1 3) =
        some ⟨1, ⟨3, by decide⟩⟩ ∧
      PointedWedge.reindex (Z := fun _ : Fin 2 ↦ ℕ)
          (_root_.Equiv.mk (fun b : Fin 2 ↦ 1 - b) (fun b ↦ 1 - b)
            (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
            (fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
          (PointedWedge.single 0 5) =
        PointedWedge.single 1 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PointedWedge.desc_single _ _ (fun _ ↦ rfl)]
  · exact PointedWedge.equivOptionSigma_single 1 (by decide)
  · simp

end Examples

end PaperLib.Equiv
