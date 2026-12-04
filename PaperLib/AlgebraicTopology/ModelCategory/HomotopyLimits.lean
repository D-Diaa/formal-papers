/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Homotopy Pullbacks, Homotopy Pushouts, and Quillen Preservation in Model Categories

This module develops homotopy pullbacks and homotopy pushouts in a general closed model category
(`HomotopicalAlgebra.ModelCategory`) via Reedy fibrant cospan replacements and Reedy cofibrant span
replacements.

## Main definitions

* `HomotopyPullbackSquare`, `IsHomotopyPullback`: Reedy fibrant cospan replacements, comparison map
  `lift`, symmetry `flip`, `ofFactorization`, `ofReedyFibrant`, and the homotopy pullback predicate.
* `HomotopyPushoutSquare`, `IsHomotopyPushout`: Reedy cofibrant span replacements, comparison map
  `desc`, symmetry `flip`, dualities `op`/`unop`, `ofFactorization`, `ofReedyCofibrant`, and the
  homotopy pushout predicate.

## Main results

* `isHomotopyPullback_iff`, `isHomotopyPullback_flip_iff`, `exists_isHomotopyPullback`,
  `isHomotopyPullback_of_isPullback_of_reedyFibrant`,
  `isHomotopyPullback_of_isPullback_of_fibration`, `isHomotopyPullback_invariance`,
  `isHomotopyPullback_iff_of_weakEquivalence`, `isHomotopyPullback_iff_oneLeg_of_isRightProper`,
  `isHomotopyPullback_of_isPullback_of_fibration_of_isFibrant`,
  `isHomotopyPullback_iff_oneLeg_of_isFibrant`, `isHomotopyPullback_pasting_left`: replacement
  independence, symmetry, existence, properness and fibrant-object one-leg criteria, unconditional
  homotopy invariance, and pasting law for homotopy pullbacks.
* `isHomotopyPushout_iff_isHomotopyPullback_op`, `isHomotopyPushout_iff`,
  `isHomotopyPushout_flip_iff`, `exists_isHomotopyPushout`,
  `isHomotopyPushout_of_isPushout_of_reedyCofibrant`,
  `isHomotopyPushout_of_isPushout_of_cofibration`, `isHomotopyPushout_invariance`,
  `isHomotopyPushout_iff_of_weakEquivalence`, `isHomotopyPushout_iff_oneLeg_of_isLeftProper`,
  `isHomotopyPushout_of_isPushout_of_cofibration_of_isCofibrant`,
  `isHomotopyPushout_iff_oneLeg_of_isCofibrant`, `isHomotopyPushout_pasting_right`: dual results via
  opposite duality.
* `IsRightQuillen.preserves_isHomotopyPullback`, `IsLeftQuillen.preserves_isHomotopyPushout`:
  preservation by right and left Quillen functors.

## References

* [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43, Ch.
  I, §4, MR223432.
* P. S. Hirschhorn, *Model Categories and Their Localizations* (2003), Mathematical Surveys and
  Monographs 99, Ch. 13 (§§13.1, 13.3–13.5), ISBN 0-8218-3279-4, MR1944041.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009), Modern
  Birkhäuser Classics, Ch. II, §8, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7, MR2840650.

## Tags

model category, homotopy pullback, homotopy pushout, Reedy replacement, properness, Quillen functor
-/

public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

namespace PaperLib.AlgebraicTopology.ModelCategory

/-! ### Part 1: Homotopy Pullbacks -/

section HomotopyPullback

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A Reedy fibrant cospan replacement of a cospan `X —f→ Z ←g— Y` in a model category `C`,
consisting of a levelwise weak equivalence `(mapLeft, mapBase, mapRight)` from `(f, g)` into a
Reedy fibrant cospan `leftObj —left→ baseObj ←right— rightObj` (`IsFibrant baseObj`,
`Fibration left`, `Fibration right`), together with a pullback square for `(left, right)`. -/
structure HomotopyPullbackSquare {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) where
  /-- The replaced left vertex `X'`. -/ leftObj : C
  /-- The replaced base vertex `Z'`. -/ baseObj : C
  /-- The replaced right vertex `Y'`. -/ rightObj : C
  /-- The replaced left leg `f' : X' ⟶ Z'`. -/ left : leftObj ⟶ baseObj
  /-- The replaced right leg `g' : Y' ⟶ Z'`. -/ right : rightObj ⟶ baseObj
  /-- Weak equivalence `u : X ⟶ X'`. -/ mapLeft : X ⟶ leftObj
  /-- Weak equivalence `v : Z ⟶ Z'`. -/ mapBase : Z ⟶ baseObj
  /-- Weak equivalence `w : Y ⟶ Y'`. -/ mapRight : Y ⟶ rightObj
  /-- Proof that `mapLeft` is a weak equivalence. -/
  weakEquivalence_mapLeft : WeakEquivalence mapLeft
  /-- Proof that `mapBase` is a weak equivalence. -/
  weakEquivalence_mapBase : WeakEquivalence mapBase
  /-- Proof that `mapRight` is a weak equivalence. -/
  weakEquivalence_mapRight : WeakEquivalence mapRight
  /-- Proof that `baseObj` is fibrant. -/ isFibrant_baseObj : IsFibrant baseObj
  /-- Proof that `left` is a fibration. -/ fibration_left : Fibration left
  /-- Proof that `right` is a fibration. -/ fibration_right : Fibration right
  /-- Commutativity of the left replacement square `mapLeft ≫ left = f ≫ mapBase`. -/
  fac_left : mapLeft ≫ left = f ≫ mapBase
  /-- Commutativity of the right replacement square `mapRight ≫ right = g ≫ mapBase`. -/
  fac_right : mapRight ≫ right = g ≫ mapBase
  /-- Apex of the pullback square for `(left, right)`. -/ apex : C
  /-- First projection of the pullback square. -/ fst : apex ⟶ leftObj
  /-- Second projection of the pullback square. -/ snd : apex ⟶ rightObj
  /-- Proof that `(fst, snd, left, right)` is a pullback square. -/
  isPullback : IsPullback fst snd left right

namespace HomotopyPullbackSquare

variable {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The left replacement map `d.mapLeft` is a weak equivalence. -/
instance instWeakEquivalenceMapLeft (d : HomotopyPullbackSquare f g) : WeakEquivalence d.mapLeft :=
  d.weakEquivalence_mapLeft
/-- The base replacement map `d.mapBase` is a weak equivalence. -/
instance instWeakEquivalenceMapBase (d : HomotopyPullbackSquare f g) : WeakEquivalence d.mapBase :=
  d.weakEquivalence_mapBase
/-- The right replacement map `d.mapRight` is a weak equivalence. -/
instance instWeakEquivalenceMapRight (d : HomotopyPullbackSquare f g) :
    WeakEquivalence d.mapRight := d.weakEquivalence_mapRight
/-- The replaced base `d.baseObj` is fibrant. -/
instance instIsFibrantBaseObj (d : HomotopyPullbackSquare f g) : IsFibrant d.baseObj :=
  d.isFibrant_baseObj
/-- The replaced left leg `d.left` is a fibration. -/
instance instFibrationLeft (d : HomotopyPullbackSquare f g) : Fibration d.left := d.fibration_left
/-- The replaced right leg `d.right` is a fibration. -/
instance instFibrationRight (d : HomotopyPullbackSquare f g) : Fibration d.right :=
  d.fibration_right
/-- The replaced left vertex `d.leftObj` is fibrant. -/
instance instIsFibrantLeftObj (d : HomotopyPullbackSquare f g) : IsFibrant d.leftObj :=
  isFibrant_of_fibration d.left
/-- The replaced right vertex `d.rightObj` is fibrant. -/
instance instIsFibrantRightObj (d : HomotopyPullbackSquare f g) : IsFibrant d.rightObj :=
  isFibrant_of_fibration d.right
/-- The first projection `d.fst` is a fibration, being the base change of `d.right`. -/
instance instFibrationFst (d : HomotopyPullbackSquare f g) : Fibration d.fst := by
  rw [fibration_iff]
  exact MorphismProperty.of_isPullback d.isPullback.flip (mem_fibrations d.right)
/-- The second projection `d.snd` is a fibration, being the base change of `d.left`. -/
instance instFibrationSnd (d : HomotopyPullbackSquare f g) : Fibration d.snd := by
  rw [fibration_iff]; exact MorphismProperty.of_isPullback d.isPullback (mem_fibrations d.left)
/-- The pullback apex `d.apex` is fibrant. -/
instance instIsFibrantApex (d : HomotopyPullbackSquare f g) : IsFibrant d.apex :=
  isFibrant_of_fibration d.fst

/-- The canonical comparison morphism `P ⟶ d.apex` induced by a commutative square
`p₁ ≫ f = p₂ ≫ g`. -/
noncomputable def lift (d : HomotopyPullbackSquare f g) {P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (h : p₁ ≫ f = p₂ ≫ g) : P ⟶ d.apex :=
  d.isPullback.lift (p₁ ≫ d.mapLeft) (p₂ ≫ d.mapRight)
    (by rw [assoc, d.fac_left, ← assoc, h, assoc, assoc, ← d.fac_right])

/-- Composition of the comparison morphism with `d.fst` recovers `p₁ ≫ d.mapLeft`. -/
@[simp, grind =]
theorem lift_fst (d : HomotopyPullbackSquare f g) {P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (h : p₁ ≫ f = p₂ ≫ g) : d.lift p₁ p₂ h ≫ d.fst = p₁ ≫ d.mapLeft := d.isPullback.lift_fst _ _ _

/-- Composition of the comparison morphism with `d.snd` recovers `p₂ ≫ d.mapRight`. -/
@[simp, grind =]
theorem lift_snd (d : HomotopyPullbackSquare f g) {P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (h : p₁ ≫ f = p₂ ≫ g) : d.lift p₁ p₂ h ≫ d.snd = p₂ ≫ d.mapRight :=
  d.isPullback.lift_snd _ _ _

/-- Swapping the two legs of a Reedy fibrant cospan replacement produces a replacement for
`(g, f)`. -/
@[expose]
def flip (d : HomotopyPullbackSquare f g) : HomotopyPullbackSquare g f where
  leftObj := d.rightObj; baseObj := d.baseObj; rightObj := d.leftObj
  left := d.right; right := d.left
  mapLeft := d.mapRight; mapBase := d.mapBase; mapRight := d.mapLeft
  weakEquivalence_mapLeft := d.weakEquivalence_mapRight
  weakEquivalence_mapBase := d.weakEquivalence_mapBase
  weakEquivalence_mapRight := d.weakEquivalence_mapLeft
  isFibrant_baseObj := d.isFibrant_baseObj
  fibration_left := d.fibration_right; fibration_right := d.fibration_left
  fac_left := d.fac_right; fac_right := d.fac_left
  apex := d.apex; fst := d.snd; snd := d.fst; isPullback := d.isPullback.flip

/-- Comparison lifts into `d.flip` agree with comparison lifts into `d`. -/
theorem lift_flip (d : HomotopyPullbackSquare f g) {P : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (h : p₁ ≫ f = p₂ ≫ g) : d.flip.lift p₂ p₁ h.symm = d.lift p₁ p₂ h :=
  d.isPullback.hom_ext
    (by change d.flip.lift p₂ p₁ h.symm ≫ d.flip.snd = _; rw [d.flip.lift_snd, d.lift_fst]; rfl)
    (by change d.flip.lift p₂ p₁ h.symm ≫ d.flip.fst = _; rw [d.flip.lift_fst, d.lift_snd]; rfl)

private noncomputable def ofFactorizationData {f : X ⟶ Z} {g : Y ⟶ Z}
    (facZ : MapFactorizationData (trivialCofibrations C) (fibrations C) (terminal.from Z))
    (facX : MapFactorizationData (trivialCofibrations C) (fibrations C) (f ≫ facZ.i))
    (facY : MapFactorizationData (trivialCofibrations C) (fibrations C) (g ≫ facZ.i)) :
    HomotopyPullbackSquare f g where
  leftObj := facX.Z; baseObj := facZ.Z; rightObj := facY.Z; left := facX.p; right := facY.p
  mapLeft := facX.i; mapBase := facZ.i; mapRight := facY.i
  weakEquivalence_mapLeft := inferInstance; weakEquivalence_mapBase := inferInstance
  weakEquivalence_mapRight := inferInstance
  isFibrant_baseObj := (isFibrant_iff facZ.Z).mpr
    (by have : Fibration facZ.p := inferInstance; rwa [Subsingleton.elim (terminal.from _) facZ.p])
  fibration_left := inferInstance; fibration_right := inferInstance
  fac_left := facX.fac; fac_right := facY.fac
  apex := pullback facX.p facY.p; fst := pullback.fst facX.p facY.p
  snd := pullback.snd facX.p facY.p; isPullback := IsPullback.of_hasPullback facX.p facY.p

/-- Canonical Reedy fibrant cospan replacement constructed by factoring `Z ⟶ ⊤_ C`, `f ≫ mapBase`,
and `g ≫ mapBase` as trivial cofibrations followed by fibrations. -/
noncomputable def ofFactorization (f : X ⟶ Z) (g : Y ⟶ Z) : HomotopyPullbackSquare f g :=
  let facZ := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from Z)
  ofFactorizationData facZ
    (factorizationData (trivialCofibrations C) (fibrations C) (f ≫ facZ.i))
    (factorizationData (trivialCofibrations C) (fibrations C) (g ≫ facZ.i))

/-- Any strict pullback square for a cospan `(f, g)` that is already Reedy fibrant (`IsFibrant Z`,
`Fibration f`, `Fibration g`) defines a Reedy fibrant replacement with identity replacement maps.
-/
@[expose]
def ofReedyFibrant {P : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (sq : IsPullback p₁ p₂ f g)
    [hZ : IsFibrant Z] [hf : Fibration f] [hg : Fibration g] :
    HomotopyPullbackSquare f g where
  leftObj := X; baseObj := Z; rightObj := Y; left := f; right := g
  mapLeft := 𝟙 X; mapBase := 𝟙 Z; mapRight := 𝟙 Y
  weakEquivalence_mapLeft := inferInstance; weakEquivalence_mapBase := inferInstance
  weakEquivalence_mapRight := inferInstance
  isFibrant_baseObj := hZ; fibration_left := hf; fibration_right := hg
  fac_left := (id_comp f).trans (comp_id f).symm; fac_right := (id_comp g).trans (comp_id g).symm
  apex := P; fst := p₁; snd := p₂; isPullback := sq

private def precomp {X' Y' Z' : C} (d' : HomotopyPullbackSquare f g)
    {f₀ : X' ⟶ Z'} {g₀ : Y' ⟶ Z'} (u : X' ⟶ X) (v : Z' ⟶ Z) (w : Y' ⟶ Y)
    [WeakEquivalence u] [WeakEquivalence v] [WeakEquivalence w]
    (hf : f₀ ≫ v = u ≫ f) (hg : g₀ ≫ v = w ≫ g) : HomotopyPullbackSquare f₀ g₀ where
  leftObj := d'.leftObj; baseObj := d'.baseObj; rightObj := d'.rightObj
  left := d'.left; right := d'.right
  mapLeft := u ≫ d'.mapLeft; mapBase := v ≫ d'.mapBase; mapRight := w ≫ d'.mapRight
  weakEquivalence_mapLeft := inferInstance; weakEquivalence_mapBase := inferInstance
  weakEquivalence_mapRight := inferInstance; isFibrant_baseObj := d'.isFibrant_baseObj
  fibration_left := d'.fibration_left; fibration_right := d'.fibration_right
  fac_left := by rw [assoc, d'.fac_left, ← assoc, ← hf, assoc]
  fac_right := by rw [assoc, d'.fac_right, ← assoc, ← hg, assoc]
  apex := d'.apex; fst := d'.fst; snd := d'.snd; isPullback := d'.isPullback

end HomotopyPullbackSquare

/-- A commutative square `(p₁, p₂, f, g)` is a *homotopy pullback square* if it commutes and for
every Reedy fibrant cospan replacement `d` of `(f, g)`, the canonical comparison morphism
`d.lift p₁ p₂ h : P ⟶ d.apex` is a weak equivalence. -/
@[expose]
def IsHomotopyPullback {P X Y Z : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∃ h : p₁ ≫ f = p₂ ≫ g, ∀ d : HomotopyPullbackSquare f g, WeakEquivalence (d.lift p₁ p₂ h)

/-- Definitional unfolding of `IsHomotopyPullback`. -/
theorem isHomotopyPullback_def {P X Y Z : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback p₁ p₂ f g =
      (∃ h : p₁ ≫ f = p₂ ≫ g, ∀ d : HomotopyPullbackSquare f g, WeakEquivalence (d.lift p₁ p₂ h)) :=
  rfl

/-- A homotopy pullback square commutes. -/
theorem IsHomotopyPullback.w {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsHomotopyPullback p₁ p₂ f g) : p₁ ≫ f = p₂ ≫ g := h.1

/-- The comparison morphism from a homotopy pullback square into any Reedy fibrant cospan
replacement is a weak equivalence. -/
theorem IsHomotopyPullback.weakEquivalence_lift {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsHomotopyPullback p₁ p₂ f g)
    (d : HomotopyPullbackSquare f g) : WeakEquivalence (d.lift p₁ p₂ h.w) := h.2 d

/-- Symmetry of homotopy pullback squares. -/
theorem IsHomotopyPullback.flip {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsHomotopyPullback p₁ p₂ f g) : IsHomotopyPullback p₂ p₁ g f :=
  ⟨h.w.symm, fun d ↦ by have := h.weakEquivalence_lift d.flip; rwa [← d.lift_flip]⟩

/-- A square `(p₁, p₂, f, g)` is a homotopy pullback if and only if its transpose
`(p₂, p₁, g, f)` is a homotopy pullback. -/
theorem isHomotopyPullback_flip_iff {P X Y Z : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) : IsHomotopyPullback p₁ p₂ f g ↔ IsHomotopyPullback p₂ p₁ g f :=
  ⟨IsHomotopyPullback.flip, IsHomotopyPullback.flip⟩

/-! #### Reedy Fibrant Cospan Cogluing (Unconditional) -/

private lemma isPullback_prod (A B : C) :
    IsPullback (prod.fst : A ⨯ B ⟶ A) (prod.snd : A ⨯ B ⟶ B)
      (terminal.from A) (terminal.from B) := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk prod.fst prod.snd (Subsingleton.elim _ _)) fun s ↦ ?_)
  exact ⟨prod.lift s.fst s.snd, prod.lift_fst _ _, prod.lift_snd _ _, fun {m} hm₁ hm₂ ↦
    prod.hom_ext (hm₁.trans (prod.lift_fst _ _).symm) (hm₂.trans (prod.lift_snd _ _).symm)⟩

private lemma fibration_prod_fst {A B : C} [IsFibrant B] : Fibration (prod.fst : A ⨯ B ⟶ A) := by
  rw [fibration_iff]
  exact MorphismProperty.of_isPullback (isPullback_prod A B).flip (mem_fibrations (terminal.from B))

private lemma fibration_prod_snd {A B : C} [IsFibrant A] : Fibration (prod.snd : A ⨯ B ⟶ B) := by
  rw [fibration_iff]
  exact MorphismProperty.of_isPullback (isPullback_prod A B) (mem_fibrations (terminal.from A))

private lemma weakEquivalence_pullback_map_over_of_trivialFibrations
    {X Y X' Y' Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z) (g' : Y' ⟶ Z)
    (pX : X ⟶ X') (pY : Y ⟶ Y') [Fibration pX] [WeakEquivalence pX]
    [Fibration pY] [WeakEquivalence pY] (hf : pX ≫ f' = f) (hg : pY ≫ g' = g) :
    WeakEquivalence (pullback.map f g f' g' pX pY (𝟙 Z) (by simp [hf]) (by simp [hg])) := by
  let q₁ : pullback f g ⟶ pullback f' g :=
    pullback.map f g f' g pX (𝟙 Y) (𝟙 Z) (by simp [hf]) (by simp)
  have hsq₁ : IsPullback (pullback.fst f g) q₁ pX (pullback.fst f' g) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.fst f g) q₁ (by simp [q₁])) fun s ↦ ?_)
    have hcomm : s.fst ≫ f = (s.snd ≫ pullback.snd f' g) ≫ g := by
      rw [← hf, ← assoc, s.condition, assoc, pullback.condition, assoc]
    refine ⟨pullback.lift s.fst (s.snd ≫ pullback.snd f' g) hcomm, by simp, ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [q₁, s.condition]
    · intro m hm₁ hm₂
      refine @pullback.hom_ext C _ X Y Z f g _ _ m _ (by simpa using hm₁) ?_
      simpa [q₁] using congrArg (· ≫ pullback.snd f' g) hm₂
  let q₂ : pullback f' g ⟶ pullback f' g' :=
    pullback.map f' g f' g' (𝟙 X') pY (𝟙 Z) (by simp) (by simp [hg])
  have hsq₂ : IsPullback (pullback.snd f' g) q₂ pY (pullback.snd f' g') := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.snd f' g) q₂ (by simp [q₂])) fun s ↦ ?_)
    have hcomm : (s.snd ≫ pullback.fst f' g') ≫ f' = s.fst ≫ g := by
      rw [assoc, pullback.condition, ← assoc, ← s.condition, assoc, hg]
    refine ⟨pullback.lift (s.snd ≫ pullback.fst f' g') s.fst hcomm, by simp, ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [q₂, s.condition]
    · intro m hm₁ hm₂
      refine @pullback.hom_ext C _ X' Y Z f' g _ _ m _ ?_ (by simpa using hm₁)
      simpa [q₂] using congrArg (· ≫ pullback.fst f' g') hm₂
  have : WeakEquivalence q₁ :=
    (weakEquivalence_iff _).mpr (MorphismProperty.of_isPullback hsq₁ (mem_trivialFibrations pX)).2
  have : WeakEquivalence q₂ :=
    (weakEquivalence_iff _).mpr (MorphismProperty.of_isPullback hsq₂ (mem_trivialFibrations pY)).2
  have hcomp : q₁ ≫ q₂ = pullback.map f g f' g' pX pY (𝟙 Z) (by simp [hf]) (by simp [hg]) := by
    apply pullback.hom_ext <;> simp [q₁, q₂]
  rw [← hcomp]; infer_instance

private lemma weakEquivalence_pullback_map_of_reedyTrivialFibration
    {X₁ Y₁ Z₁ X' Y' Z' : C}
    (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    (pX : X₁ ⟶ X') (pY : Y₁ ⟶ Y') (pZ : Z₁ ⟶ Z') [Fibration pZ] [WeakEquivalence pZ]
    (hf : f₁ ≫ pZ = pX ≫ f') (hg : g₁ ≫ pZ = pY ≫ g')
    (hqX_fib : Fibration (pullback.lift f₁ pX hf))
    (hqX_weq : WeakEquivalence (pullback.lift f₁ pX hf))
    (hqY_fib : Fibration (pullback.lift g₁ pY hg))
    (hqY_weq : WeakEquivalence (pullback.lift g₁ pY hg)) :
    WeakEquivalence (pullback.map f₁ g₁ f' g' pX pY pZ hf hg) := by
  let qX := pullback.lift f₁ pX hf; let qY := pullback.lift g₁ pY hg
  have hw₁ := weakEquivalence_pullback_map_over_of_trivialFibrations
    f₁ g₁ (pullback.fst pZ f') (pullback.fst pZ g') qX qY (by simp [qX]) (by simp [qY])
  let π := pullback.map (pullback.fst pZ f') (pullback.fst pZ g') f' g'
    (pullback.snd pZ f') (pullback.snd pZ g') pZ pullback.condition pullback.condition
  have hπ₁ : π ≫ pullback.fst f' g' = pullback.fst (pullback.fst pZ f') (pullback.fst pZ g') ≫
      pullback.snd pZ f' := by simp [π]
  have hπ₂ : π ≫ pullback.snd f' g' = pullback.snd (pullback.fst pZ f') (pullback.fst pZ g') ≫
      pullback.snd pZ g' := by simp [π]
  have hcone_w : (pullback.fst (pullback.fst pZ f') (pullback.fst pZ g') ≫ pullback.fst pZ f') ≫
      pZ = π ≫ pullback.fst f' g' ≫ f' := by
    rw [assoc, pullback.condition, reassoc_of% hπ₁, ← assoc]
  have hsq : IsPullback (pullback.fst (pullback.fst pZ f') (pullback.fst pZ g') ≫
      pullback.fst pZ f') π pZ (pullback.fst f' g' ≫ f') := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (pullback.fst (pullback.fst pZ f') (pullback.fst pZ g') ≫
        pullback.fst pZ f') π hcone_w) fun s ↦ ?_)
    have hcond₁ : s.fst ≫ pZ = (s.snd ≫ pullback.fst f' g') ≫ f' := by
      simpa [assoc] using s.condition
    have hcond₂ : s.fst ≫ pZ = (s.snd ≫ pullback.snd f' g') ≫ g' := by
      simpa [assoc, pullback.condition] using s.condition
    have hcomm : pullback.lift s.fst (s.snd ≫ pullback.fst f' g') hcond₁ ≫ pullback.fst pZ f' =
        pullback.lift s.fst (s.snd ≫ pullback.snd f' g') hcond₂ ≫ pullback.fst pZ g' := by simp
    refine ⟨pullback.lift (pullback.lift s.fst (s.snd ≫ pullback.fst f' g') hcond₁)
      (pullback.lift s.fst (s.snd ≫ pullback.snd f' g') hcond₂) hcomm, by simp, ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [hπ₁, hπ₂]
    · intro m hm₁ hm₂
      refine @pullback.hom_ext C _ _ _ _ (pullback.fst pZ f') (pullback.fst pZ g') _ _ m _ ?_ ?_
      · refine @pullback.hom_ext C _ _ _ _ pZ f' _ _ _ _ (by simpa using hm₁) ?_
        simpa [hπ₁] using congrArg (· ≫ pullback.fst f' g') hm₂
      · refine @pullback.hom_ext C _ _ _ _ pZ g' _ _ _ _
          (by simpa [pullback.condition] using hm₁) ?_
        simpa [hπ₂] using congrArg (· ≫ pullback.snd f' g') hm₂
  have hw₂ : WeakEquivalence π :=
    (weakEquivalence_iff _).mpr (MorphismProperty.of_isPullback hsq (mem_trivialFibrations pZ)).2
  have hcomp :
      pullback.map f₁ g₁ (pullback.fst pZ f') (pullback.fst pZ g')
        qX qY (𝟙 Z₁) (by simp [qX]) (by simp [qY]) ≫ π =
        pullback.map f₁ g₁ f' g' pX pY pZ hf hg := by
    apply pullback.hom_ext <;> simp [π, qX, qY]
  rw [← hcomp]; infer_instance

private lemma reedy_path_leg
    {X₀ Z₀ X' Z' Z_E : C} (f₀ : X₀ ⟶ Z₀) (f' : X' ⟶ Z') [Fibration f₀] [Fibration f']
    (sZ : Z₀ ⟶ Z_E) (p₀Z : Z_E ⟶ Z₀) (p₁Z : Z_E ⟶ Z') (ℓZ : Z₀ ⟶ Z')
    [Fibration p₀Z] [WeakEquivalence p₀Z] [Fibration p₁Z] [WeakEquivalence p₁Z]
    (hs₀ : sZ ≫ p₀Z = 𝟙 Z₀) (hs₁ : sZ ≫ p₁Z = ℓZ)
    (ℓX : X₀ ⟶ X') [WeakEquivalence ℓX] (hf : f₀ ≫ ℓZ = ℓX ≫ f') :
    ∃ (X_E : C) (f_E : X_E ⟶ Z_E) (sX : X₀ ⟶ X_E) (p₀X : X_E ⟶ X₀) (p₁X : X_E ⟶ X')
      (_ : Fibration f_E) (_ : WeakEquivalence sX)
      (h₀ : f_E ≫ p₀Z = p₀X ≫ f₀) (h₁ : f_E ≫ p₁Z = p₁X ≫ f'),
      sX ≫ f_E = f₀ ≫ sZ ∧ sX ≫ p₀X = 𝟙 X₀ ∧ sX ≫ p₁X = ℓX ∧
      Fibration (pullback.lift f_E p₀X h₀) ∧ WeakEquivalence (pullback.lift f_E p₀X h₀) ∧
      Fibration (pullback.lift f_E p₁X h₁) ∧ WeakEquivalence (pullback.lift f_E p₁X h₁) := by
  let a₀Z := pullback.fst p₀Z f₀; let a₀X := pullback.snd p₀Z f₀
  let a₁Z := pullback.fst p₁Z f'; let a₁X := pullback.snd p₁Z f'
  have : Fibration a₀Z := by
    dsimp [a₀Z]; rw [fibration_iff]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₀Z f₀).flip (mem_fibrations f₀)
  have : Fibration a₁Z := by
    dsimp [a₁Z]; rw [fibration_iff]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₁Z f').flip (mem_fibrations f')
  have : WeakEquivalence a₀X := (weakEquivalence_iff _).mpr (MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p₀Z f₀) (mem_trivialFibrations p₀Z)).2
  have : WeakEquivalence a₁X := (weakEquivalence_iff _).mpr (MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p₁Z f') (mem_trivialFibrations p₁Z)).2
  let m₀ := pullback.fst a₀Z a₁Z; let m₁ := pullback.snd a₀Z a₁Z
  have : Fibration m₀ := by
    dsimp [m₀]; rw [fibration_iff]; exact MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback a₀Z a₁Z).flip (mem_fibrations a₁Z)
  have : Fibration m₁ := by
    dsimp [m₁]; rw [fibration_iff]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback a₀Z a₁Z) (mem_fibrations a₀Z)
  let j₀ := pullback.lift (f₀ ≫ sZ) (𝟙 X₀) (by rw [assoc, hs₀, comp_id, id_comp])
  let j₁ := pullback.lift (f₀ ≫ sZ) ℓX (by rw [assoc, hs₁, hf])
  let fac := factorizationData (trivialCofibrations C) (fibrations C)
    (pullback.lift (f := a₀Z) (g := a₁Z) j₀ j₁ (by simp [j₀, j₁, a₀Z, a₁Z]))
  let f_E := fac.p ≫ m₀ ≫ a₀Z; let p₀X := fac.p ≫ m₀ ≫ a₀X; let p₁X := fac.p ≫ m₁ ≫ a₁X
  have hfE_fib : Fibration f_E := inferInstance
  have ha₀ : a₀Z ≫ p₀Z = a₀X ≫ f₀ := pullback.condition
  have ha₁ : a₁Z ≫ p₁Z = a₁X ≫ f' := pullback.condition
  have hm : m₀ ≫ a₀Z = m₁ ≫ a₁Z := pullback.condition
  have h₀ : f_E ≫ p₀Z = p₀X ≫ f₀ := by simp only [f_E, p₀X, assoc, ha₀]
  have h₁ : f_E ≫ p₁Z = p₁X ≫ f' := by
    calc f_E ≫ p₁Z = fac.p ≫ (m₀ ≫ a₀Z) ≫ p₁Z := by simp only [f_E, assoc]
      _ = fac.p ≫ (m₁ ≫ a₁Z) ≫ p₁Z := congrArg (fac.p ≫ · ≫ p₁Z) hm
      _ = p₁X ≫ f' := by simp only [p₁X, assoc, ha₁]
  have hs_fE : fac.i ≫ f_E = f₀ ≫ sZ := by
    dsimp only [f_E]; rw [← assoc, fac.fac, pullback.lift_fst_assoc, pullback.lift_fst]
  have hs_p₀ : fac.i ≫ p₀X = 𝟙 X₀ := by
    dsimp only [p₀X]; rw [← assoc, fac.fac, pullback.lift_fst_assoc, pullback.lift_snd]
  have hs_p₁ : fac.i ≫ p₁X = ℓX := by
    dsimp only [p₁X]; rw [← assoc, fac.fac, pullback.lift_snd_assoc, pullback.lift_snd]
  have : WeakEquivalence p₀X := weakEquivalence_of_precomp_of_fac hs_p₀
  have : WeakEquivalence p₁X := weakEquivalence_of_precomp_of_fac hs_p₁
  have hq₀ : pullback.lift f_E p₀X h₀ = fac.p ≫ m₀ := by
    apply pullback.hom_ext <;> simp [a₀Z, a₀X, f_E, p₀X]
  have hq₁ : pullback.lift f_E p₁X h₁ = fac.p ≫ m₁ := by
    refine pullback.hom_ext ?_ (by simp [p₁X, a₁X])
    calc pullback.lift f_E p₁X h₁ ≫ pullback.fst p₁Z f' = f_E := pullback.lift_fst _ _ _
      _ = fac.p ≫ m₀ ≫ a₀Z := rfl
      _ = fac.p ≫ m₁ ≫ a₁Z := congrArg (fac.p ≫ ·) hm
      _ = (fac.p ≫ m₁) ≫ pullback.fst p₁Z f' := (assoc _ _ _).symm
  have hw₀ : WeakEquivalence (fac.p ≫ m₀) :=
    weakEquivalence_of_postcomp_of_fac (by simp only [p₀X, assoc] : (fac.p ≫ m₀) ≫ a₀X = p₀X)
  have hw₁ : WeakEquivalence (fac.p ≫ m₁) :=
    weakEquivalence_of_postcomp_of_fac (by simp only [p₁X, assoc] : (fac.p ≫ m₁) ≫ a₁X = p₁X)
  exact ⟨fac.Z, f_E, fac.i, p₀X, p₁X, hfE_fib, inferInstance, h₀, h₁, hs_fE, hs_p₀, hs_p₁,
    by rw [hq₀]; infer_instance, by rw [hq₀]; exact hw₀,
    by rw [hq₁]; infer_instance, by rw [hq₁]; exact hw₁⟩

private lemma weakEquivalence_pullback_map_of_reedyFibrant
    {X₀ Y₀ Z₀ X' Y' Z' : C} (f₀ : X₀ ⟶ Z₀) (g₀ : Y₀ ⟶ Z₀) (f' : X' ⟶ Z') (g' : Y' ⟶ Z')
    [IsFibrant Z₀] [IsFibrant Z'] [Fibration f₀] [Fibration g₀] [Fibration f'] [Fibration g']
    (ℓX : X₀ ⟶ X') (ℓY : Y₀ ⟶ Y') (ℓZ : Z₀ ⟶ Z')
    [WeakEquivalence ℓX] [WeakEquivalence ℓY] [WeakEquivalence ℓZ]
    (hf : f₀ ≫ ℓZ = ℓX ≫ f') (hg : g₀ ≫ ℓZ = ℓY ≫ g') :
    WeakEquivalence (pullback.map f₀ g₀ f' g' ℓX ℓY ℓZ hf hg) := by
  let facZ := factorizationData (trivialCofibrations C) (fibrations C) (prod.lift (𝟙 Z₀) ℓZ)
  let p₀Z := facZ.p ≫ prod.fst; let p₁Z := facZ.p ≫ prod.snd
  have : Fibration p₀Z := have := fibration_prod_fst (A := Z₀) (B := Z'); inferInstance
  have : Fibration p₁Z := have := fibration_prod_snd (A := Z₀) (B := Z'); inferInstance
  have hs₀ : facZ.i ≫ p₀Z = 𝟙 Z₀ := by rw [← assoc, facZ.fac, prod.lift_fst]
  have hs₁ : facZ.i ≫ p₁Z = ℓZ := by rw [← assoc, facZ.fac, prod.lift_snd]
  have : WeakEquivalence p₀Z := weakEquivalence_of_precomp_of_fac hs₀
  have : WeakEquivalence p₁Z := weakEquivalence_of_precomp_of_fac hs₁
  obtain ⟨X_E, f_E, sX, p₀X, p₁X, hfE_fib, _, hf₀, hf₁, hsf, hsp₀X, hsp₁X,
    hq₀X_fib, hq₀X_weq, hq₁X_fib, hq₁X_weq⟩ :=
    reedy_path_leg f₀ f' facZ.i p₀Z p₁Z ℓZ hs₀ hs₁ ℓX hf
  obtain ⟨Y_E, g_E, sY, p₀Y, p₁Y, hgE_fib, _, hg₀, hg₁, hsg, hsp₀Y, hsp₁Y,
    hq₀Y_fib, hq₀Y_weq, hq₁Y_fib, hq₁Y_weq⟩ :=
    reedy_path_leg g₀ g' facZ.i p₀Z p₁Z ℓZ hs₀ hs₁ ℓY hg
  have hp₀ := weakEquivalence_pullback_map_of_reedyTrivialFibration f_E g_E f₀ g₀ p₀X p₀Y p₀Z
    hf₀ hg₀ hq₀X_fib hq₀X_weq hq₀Y_fib hq₀Y_weq
  have hp₁ := weakEquivalence_pullback_map_of_reedyTrivialFibration f_E g_E f' g' p₁X p₁Y p₁Z
    hf₁ hg₁ hq₁X_fib hq₁X_weq hq₁Y_fib hq₁Y_weq
  have hcomp₀ :
      pullback.map f₀ g₀ f_E g_E sX sY facZ.i hsf.symm hsg.symm ≫
        pullback.map f_E g_E f₀ g₀ p₀X p₀Y p₀Z hf₀ hg₀ = 𝟙 (pullback f₀ g₀) := by
    apply pullback.hom_ext <;> simp [hsp₀X, hsp₀Y]
  have hs_weq := weakEquivalence_of_postcomp_of_fac hcomp₀
  have hcomp₁ :
      pullback.map f₀ g₀ f_E g_E sX sY facZ.i hsf.symm hsg.symm ≫
        pullback.map f_E g_E f' g' p₁X p₁Y p₁Z hf₁ hg₁ =
        pullback.map f₀ g₀ f' g' ℓX ℓY ℓZ hf hg := by
    apply pullback.hom_ext <;> simp [hsp₁X, hsp₁Y]
  rw [← hcomp₁]; infer_instance

private lemma weakEquivalence_of_isPullback_reedy_cogluing
    {P X Y Z P' X' Y' Z' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {wX : X ⟶ X'} {wY : Y ⟶ Y'} {wZ : Z ⟶ Z'} {wP : P ⟶ P'}
    [IsFibrant Z] [IsFibrant Z'] [Fibration f] [Fibration g] [Fibration f'] [Fibration g']
    [WeakEquivalence wX] [WeakEquivalence wY] [WeakEquivalence wZ]
    (sq : IsPullback fst snd f g) (sq' : IsPullback fst' snd' f' g')
    (hf : f ≫ wZ = wX ≫ f') (hg : g ≫ wZ = wY ≫ g')
    (hfst : wP ≫ fst' = fst ≫ wX) (hsnd : wP ≫ snd' = snd ≫ wY) : WeakEquivalence wP := by
  have hmap := weakEquivalence_pullback_map_of_reedyFibrant f g f' g' wX wY wZ hf hg
  have hcomp : sq.isoPullback.hom ≫ pullback.map f g f' g' wX wY wZ hf hg ≫
      sq'.isoPullback.inv = wP := by
    apply sq'.hom_ext
    · rw [assoc, assoc, sq'.isoPullback_inv_fst, pullback.lift_fst, sq.isoPullback_hom_fst_assoc,
        hfst]
    · rw [assoc, assoc, sq'.isoPullback_inv_snd, pullback.lift_snd, sq.isoPullback_hom_snd_assoc,
        hsnd]
  rw [← hcomp]; infer_instance

private lemma weakEquivalence_lift_iff_of_cofibration
    {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : p₁ ≫ f = p₂ ≫ g)
    (d₀ d : HomotopyPullbackSquare f g)
    [Cofibration d₀.mapLeft] [Cofibration d₀.mapBase] [Cofibration d₀.mapRight] :
    WeakEquivalence (d₀.lift p₁ p₂ h) ↔ WeakEquivalence (d.lift p₁ p₂ h) := by
  have hsqZ : CommSq d.mapBase d₀.mapBase (terminal.from d.baseObj) (terminal.from d₀.baseObj) :=
    ⟨Subsingleton.elim _ _⟩
  let ℓZ := hsqZ.lift
  have hℓZ_left : d₀.mapBase ≫ ℓZ = d.mapBase := hsqZ.fac_left
  have : WeakEquivalence ℓZ := weakEquivalence_of_precomp_of_fac hℓZ_left
  have hsqX : CommSq d.mapLeft d₀.mapLeft d.left (d₀.left ≫ ℓZ) :=
    ⟨by rw [d.fac_left, ← hℓZ_left, ← assoc, ← d₀.fac_left, assoc]⟩
  let ℓX := hsqX.lift
  have hℓX_left : d₀.mapLeft ≫ ℓX = d.mapLeft := hsqX.fac_left
  have hℓX_right : ℓX ≫ d.left = d₀.left ≫ ℓZ := hsqX.fac_right
  have : WeakEquivalence ℓX := weakEquivalence_of_precomp_of_fac hℓX_left
  have hsqY : CommSq d.mapRight d₀.mapRight d.right (d₀.right ≫ ℓZ) :=
    ⟨by rw [d.fac_right, ← hℓZ_left, ← assoc, ← d₀.fac_right, assoc]⟩
  let ℓY := hsqY.lift
  have hℓY_left : d₀.mapRight ≫ ℓY = d.mapRight := hsqY.fac_left
  have hℓY_right : ℓY ≫ d.right = d₀.right ≫ ℓZ := hsqY.fac_right
  have : WeakEquivalence ℓY := weakEquivalence_of_precomp_of_fac hℓY_left
  let ψ : d₀.apex ⟶ d.apex := d.isPullback.lift (d₀.fst ≫ ℓX) (d₀.snd ≫ ℓY)
    (by rw [assoc, hℓX_right, ← assoc, d₀.isPullback.w, assoc, assoc, hℓY_right])
  have hψ_fst : ψ ≫ d.fst = d₀.fst ≫ ℓX := d.isPullback.lift_fst _ _ _
  have hψ_snd : ψ ≫ d.snd = d₀.snd ≫ ℓY := d.isPullback.lift_snd _ _ _
  have : WeakEquivalence ψ := weakEquivalence_of_isPullback_reedy_cogluing
    d₀.isPullback d.isPullback hℓX_right.symm hℓY_right.symm hψ_fst hψ_snd
  have hcomp : d₀.lift p₁ p₂ h ≫ ψ = d.lift p₁ p₂ h := d.isPullback.hom_ext
    (by rw [assoc, hψ_fst, ← assoc, d₀.lift_fst, assoc, hℓX_left, d.lift_fst])
    (by rw [assoc, hψ_snd, ← assoc, d₀.lift_snd, assoc, hℓY_left, d.lift_snd])
  rw [← hcomp]; exact (weakEquivalence_postcomp_iff (d₀.lift p₁ p₂ h) ψ).symm

/-- **Independence of Reedy fibrant replacement**: a commutative square is a homotopy pullback
square if and only if the comparison morphism is a weak equivalence for *some* Reedy fibrant cospan
replacement of `(f, g)`. -/
@[grind =]
theorem isHomotopyPullback_iff {P X Y Z : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsHomotopyPullback p₁ p₂ f g ↔
      ∃ (h : p₁ ≫ f = p₂ ≫ g) (d : HomotopyPullbackSquare f g),
        WeakEquivalence (d.lift p₁ p₂ h) := by
  refine ⟨fun hp ↦ ⟨hp.w, HomotopyPullbackSquare.ofFactorization f g, hp.weakEquivalence_lift _⟩,
    fun ⟨h, d₁, hd₁⟩ ↦ ⟨h, fun d₂ ↦ ?_⟩⟩
  let facZ := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from Z)
  let facX := factorizationData (trivialCofibrations C) (fibrations C) (f ≫ facZ.i)
  let facY := factorizationData (trivialCofibrations C) (fibrations C) (g ≫ facZ.i)
  let d₀ := HomotopyPullbackSquare.ofFactorizationData facZ facX facY
  have : Cofibration d₀.mapBase := ((mem_trivialCofibrations_iff facZ.i).mp facZ.hi).1
  have : Cofibration d₀.mapLeft := ((mem_trivialCofibrations_iff facX.i).mp facX.hi).1
  have : Cofibration d₀.mapRight := ((mem_trivialCofibrations_iff facY.i).mp facY.hi).1
  exact (weakEquivalence_lift_iff_of_cofibration h d₀ d₂).mp
    ((weakEquivalence_lift_iff_of_cofibration h d₀ d₁).mpr hd₁)

/-- Every strict pullback square for a Reedy fibrant cospan (`IsFibrant Z`, `Fibration f`,
`Fibration g`) is unconditionally a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_reedyFibrant {P X Y Z : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsFibrant Z] [Fibration f] [Fibration g]
    (sq : IsPullback p₁ p₂ f g) : IsHomotopyPullback p₁ p₂ f g := by
  rw [isHomotopyPullback_iff]; let d := HomotopyPullbackSquare.ofReedyFibrant sq
  refine ⟨sq.w, d, ?_⟩
  have hlift : d.lift p₁ p₂ sq.w = 𝟙 P :=
    sq.hom_ext ((d.lift_fst p₁ p₂ sq.w).trans ((comp_id p₁).trans (id_comp p₁).symm))
      ((d.lift_snd p₁ p₂ sq.w).trans ((comp_id p₂).trans (id_comp p₂).symm))
  exact hlift.symm ▸ (inferInstance : WeakEquivalence (𝟙 P))

/-- **Existence of homotopy pullbacks**: every cospan `X —f→ Z ←g— Y` admits a Reedy fibrant
cospan replacement `(u, w, v)` into `(f', g')` together with a homotopy pullback square for
`(f', g')`. -/
theorem exists_isHomotopyPullback {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (X' Y' Z' : C) (u : X ⟶ X') (w : Y ⟶ Y') (v : Z ⟶ Z')
      (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (P : C) (p₁' : P ⟶ X') (p₂' : P ⟶ Y'),
      WeakEquivalence u ∧ WeakEquivalence w ∧ WeakEquivalence v ∧
      IsFibrant Z' ∧ Fibration f' ∧ Fibration g' ∧
      u ≫ f' = f ≫ v ∧ w ≫ g' = g ≫ v ∧ IsHomotopyPullback p₁' p₂' f' g' := by
  let d := HomotopyPullbackSquare.ofFactorization f g
  exact ⟨d.leftObj, d.rightObj, d.baseObj, d.mapLeft, d.mapRight, d.mapBase,
    d.left, d.right, d.apex, d.fst, d.snd, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, d.fac_left, d.fac_right,
    isHomotopyPullback_of_isPullback_of_reedyFibrant d.isPullback⟩

/-! #### Right Properness and Unconditional Homotopy Invariance -/

/-- In a right proper model category `C`, every strict pullback square whose right vertical leg `g`
is a fibration is a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_fibration [IsRightProper C] {P X Y Z : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration g]
    (sq : IsPullback p₁ p₂ f g) : IsHomotopyPullback p₁ p₂ f g := by
  rw [isHomotopyPullback_iff]; let d := HomotopyPullbackSquare.ofFactorization f g
  exact ⟨sq.w, d, weakEquivalence_of_isPullback_cogluing sq d.isPullback
    d.fac_left.symm d.fac_right.symm (d.lift_fst p₁ p₂ sq.w) (d.lift_snd p₁ p₂ sq.w)⟩

/-- In a right proper model category `C`, every strict pullback square whose left vertical leg `f`
is a fibration is a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_fibration_left [IsRightProper C] {P X Y Z : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f]
    (sq : IsPullback p₁ p₂ f g) : IsHomotopyPullback p₁ p₂ f g :=
  (isHomotopyPullback_of_isPullback_of_fibration sq.flip).flip

/-- **Unconditional homotopy invariance of homotopy pullbacks**: in any model category `C`, a
levelwise weak equivalence of cospans `(u, v, w)` between two homotopy pullback squares induces a
weak equivalence `φ : P ⟶ P'` on apexes. -/
theorem isHomotopyPullback_invariance
    {P X Y Z P' X' Y' Z' : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {u : X ⟶ X'} {v : Z ⟶ Z'} {w : Y ⟶ Y'} {φ : P ⟶ P'}
    [WeakEquivalence u] [WeakEquivalence v] [WeakEquivalence w]
    (hP : IsHomotopyPullback p₁ p₂ f g) (hP' : IsHomotopyPullback p₁' p₂' f' g')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ v = w ≫ g')
    (hφ₁ : φ ≫ p₁' = p₁ ≫ u) (hφ₂ : φ ≫ p₂' = p₂ ≫ w) : WeakEquivalence φ := by
  let d' := HomotopyPullbackSquare.ofFactorization f' g'; let d := d'.precomp u v w hf hg
  have hcomm : φ ≫ d'.lift p₁' p₂' hP'.w = d.lift p₁ p₂ hP.w := d'.isPullback.hom_ext
    (by rw [assoc, d'.lift_fst, ← assoc, hφ₁, assoc]; exact (d.lift_fst p₁ p₂ hP.w).symm)
    (by rw [assoc, d'.lift_snd, ← assoc, hφ₂, assoc]; exact (d.lift_snd p₁ p₂ hP.w).symm)
  have : WeakEquivalence (d'.lift p₁' p₂' hP'.w) := hP'.weakEquivalence_lift d'
  have : WeakEquivalence (φ ≫ d'.lift p₁' p₂' hP'.w) :=
    hcomm ▸ hP.weakEquivalence_lift d
  exact weakEquivalence_of_postcomp φ (d'.lift p₁' p₂' hP'.w)

/-- Homotopy pullback squares are invariant under levelwise weak equivalences of squares in any
model category `C`. -/
theorem isHomotopyPullback_iff_of_weakEquivalence
    {P X Y Z P' X' Y' Z' : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    {u : X ⟶ X'} {v : Z ⟶ Z'} {w : Y ⟶ Y'} {φ : P ⟶ P'}
    [WeakEquivalence u] [WeakEquivalence v] [WeakEquivalence w] [WeakEquivalence φ]
    (hsq : p₁ ≫ f = p₂ ≫ g) (hsq' : p₁' ≫ f' = p₂' ≫ g')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ v = w ≫ g')
    (hφ₁ : φ ≫ p₁' = p₁ ≫ u) (hφ₂ : φ ≫ p₂' = p₂ ≫ w) :
    IsHomotopyPullback p₁ p₂ f g ↔ IsHomotopyPullback p₁' p₂' f' g' := by
  let d' := HomotopyPullbackSquare.ofFactorization f' g'; let d := d'.precomp u v w hf hg
  have hcomm : φ ≫ d'.lift p₁' p₂' hsq' = d.lift p₁ p₂ hsq := d'.isPullback.hom_ext
    (by rw [assoc, d'.lift_fst, ← assoc, hφ₁, assoc]; exact (d.lift_fst p₁ p₂ hsq).symm)
    (by rw [assoc, d'.lift_snd, ← assoc, hφ₂, assoc]; exact (d.lift_snd p₁ p₂ hsq).symm)
  rw [isHomotopyPullback_iff, isHomotopyPullback_iff]
  refine ⟨fun ⟨_, _, hd⟩ ↦ ⟨hsq', d', ?_⟩, fun ⟨_, _, hd'⟩ ↦ ⟨hsq, d, ?_⟩⟩
  · have hd_weq : WeakEquivalence (d.lift p₁ p₂ hsq) :=
      ((isHomotopyPullback_iff p₁ p₂ f g).mpr ⟨hsq, _, hd⟩).weakEquivalence_lift d
    have : WeakEquivalence (φ ≫ d'.lift p₁' p₂' hsq') := hcomm.symm ▸ hd_weq
    exact weakEquivalence_of_precomp φ (d'.lift p₁' p₂' hsq')
  · have : WeakEquivalence (d'.lift p₁' p₂' hsq') :=
      ((isHomotopyPullback_iff p₁' p₂' f' g').mpr ⟨hsq', _, hd'⟩).weakEquivalence_lift d'
    exact hcomm ▸ (inferInstance : WeakEquivalence (φ ≫ d'.lift p₁' p₂' hsq'))

private lemma isHomotopyPullback_iff_oneLeg_of_aux
    {P X Y Z Y' Q : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {j : Y ⟶ Y'} {g' : Y' ⟶ Z} [WeakEquivalence j] (hfac : j ≫ g' = g)
    {fst : Q ⟶ X} {snd : Q ⟶ Y'} (sq : IsPullback fst snd f g')
    (hQ : IsHomotopyPullback fst snd f g') :
    IsHomotopyPullback p₁ p₂ f g ↔
      ∃ h : p₁ ≫ f = p₂ ≫ g, WeakEquivalence (sq.lift p₁ (p₂ ≫ j) (by rw [h, assoc, hfac])) := by
  refine ⟨fun hP ↦ ⟨hP.w, ?_⟩, fun ⟨h, _⟩ ↦ ?_⟩
  · exact isHomotopyPullback_invariance (u := 𝟙 X) (v := 𝟙 Z) (w := j) hP hQ
      (by simp) (by simp [hfac]) (by simp) (by simp)
  · have hlift : p₁ ≫ f = (p₂ ≫ j) ≫ g' := by rw [h, assoc, hfac]
    let φ := sq.lift p₁ (p₂ ≫ j) hlift
    exact (isHomotopyPullback_iff_of_weakEquivalence (φ := φ) (u := 𝟙 X) (v := 𝟙 Z) (w := j)
      h sq.w (by simp) (by simp [hfac]) (by simp [φ]) (by simp [φ])).mpr hQ

/-- In a right proper model category `C`, one-leg fibrant replacement computes `IsHomotopyPullback`
for any factorization `Y —j→ Y' —g'→ Z` (`WeakEquivalence j`, `Fibration g'`, `j ≫ g' = g`) and
pullback square `(fst, snd, f, g')`. -/
theorem isHomotopyPullback_iff_oneLeg_of_isRightProper [IsRightProper C]
    {P X Y Z Y' Q : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {j : Y ⟶ Y'} {g' : Y' ⟶ Z} [WeakEquivalence j] [Fibration g'] (hfac : j ≫ g' = g)
    {fst : Q ⟶ X} {snd : Q ⟶ Y'} (sq : IsPullback fst snd f g') :
    IsHomotopyPullback p₁ p₂ f g ↔
      ∃ h : p₁ ≫ f = p₂ ≫ g, WeakEquivalence (sq.lift p₁ (p₂ ≫ j) (by rw [h, assoc, hfac])) :=
  isHomotopyPullback_iff_oneLeg_of_aux hfac sq (isHomotopyPullback_of_isPullback_of_fibration sq)

/-! #### Fibrant-Object One-Leg Criteria (Unconditional) -/

private noncomputable def pullbackSectionMap {A B Y Z : C} {γ : B ⟶ Z} {d : Z ⟶ A} {g : Y ⟶ A}
    {h : B ⟶ A} (hd : γ ≫ d = h) : pullback (pullback.fst d g) γ ⟶ pullback h g :=
  pullback.lift (pullback.snd (pullback.fst d g) γ)
    (pullback.fst (pullback.fst d g) γ ≫ pullback.snd d g)
    (by rw [← hd, ← assoc, ← pullback.condition, assoc, pullback.condition, assoc])

@[reassoc]
private lemma pullbackSectionMap_fst {A B Y Z : C} {γ : B ⟶ Z} {d : Z ⟶ A} {g : Y ⟶ A}
    {h : B ⟶ A} (hd : γ ≫ d = h) :
    pullbackSectionMap hd (g := g) ≫ pullback.fst h g = pullback.snd (pullback.fst d g) γ :=
  pullback.lift_fst _ _ _

@[reassoc]
private lemma pullbackSectionMap_snd {A B Y Z : C} {γ : B ⟶ Z} {d : Z ⟶ A} {g : Y ⟶ A}
    {h : B ⟶ A} (hd : γ ≫ d = h) :
    pullbackSectionMap hd (g := g) ≫ pullback.snd h g =
      pullback.fst (pullback.fst d g) γ ≫ pullback.snd d g :=
  pullback.lift_snd _ _ _

private lemma isIso_pullbackSectionMap
    {A B Y Z : C} {γ : B ⟶ Z} {d : Z ⟶ A} {g : Y ⟶ A} {h : B ⟶ A} (hd : γ ≫ d = h) :
    IsIso (pullbackSectionMap hd (g := g)) := by
  let β₁ : pullback h g ⟶ pullback d g :=
    pullback.lift (pullback.fst h g ≫ γ) (pullback.snd h g) (by rw [assoc, hd, pullback.condition])
  let β : pullback h g ⟶ pullback (pullback.fst d g) γ :=
    pullback.lift β₁ (pullback.fst h g) (by simp [β₁])
  refine ⟨⟨β, ?_, ?_⟩⟩
  · refine @pullback.hom_ext C _ _ _ _ (pullback.fst d g) γ _ _ _ _ ?_
      (by simp [β, pullbackSectionMap_fst])
    refine @pullback.hom_ext C _ _ _ _ d g _ _ _ _ ?_ ?_
    · rw [assoc, assoc, id_comp, ← assoc β, pullback.lift_fst, ← assoc (pullbackSectionMap hd)]
      calc (pullbackSectionMap hd ≫ β₁) ≫ pullback.fst d g
        _ = pullbackSectionMap hd ≫ (β₁ ≫ pullback.fst d g) := assoc _ _ _
        _ = (pullbackSectionMap hd ≫ pullback.fst h g) ≫ γ := by rw [pullback.lift_fst, assoc]
        _ = pullback.fst (pullback.fst d g) γ ≫ pullback.fst d g := by
            rw [pullbackSectionMap_fst, pullback.condition]
    · rw [assoc, assoc, id_comp, ← assoc β, pullback.lift_fst, pullback.lift_snd,
        pullbackSectionMap_snd]
  · apply pullback.hom_ext <;> simp [β, β₁, pullbackSectionMap_fst, pullbackSectionMap_snd]

private lemma pullback_overPullback_nat
    {X E ZI : C} (i : X ⟶ E) (f : X ⟶ ZI) (H : E ⟶ ZI) (hH : i ≫ H = f)
    {W' W₀ : Over ZI} (m : W' ⟶ W₀) :
    pullback.map W'.hom f W'.hom H (𝟙 W'.left) i (𝟙 ZI) (by rw [comp_id, id_comp])
        (by rw [comp_id, hH]) ≫ ((Over.pullback H).map m).left =
      ((Over.pullback f).map m).left ≫
        pullback.map W₀.hom f W₀.hom H (𝟙 W₀.left) i (𝟙 ZI) (by rw [comp_id, id_comp])
          (by rw [comp_id, hH]) := by
  refine pullback.hom_ext ?_ ?_
  · rw [assoc, assoc]; simp only [Over.pullback_map_left, pullback.lift_fst,
      pullback.lift_fst_assoc, comp_id]
  · rw [assoc, assoc]; simp only [Over.pullback_map_left, pullback.lift_snd,
      pullback.lift_snd_assoc]

private lemma weakEquivalence_pullback_map_of_isFibrant_trivialCofibration_fibration
    {X E Y Z : C} [IsFibrant Z] (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g]
    (i : X ⟶ E) (pX : E ⟶ X) (pZ : E ⟶ Z)
    [Cofibration i] [WeakEquivalence i] [Fibration pX] [WeakEquivalence pX]
    (hiX : i ≫ pX = 𝟙 X) (hiZ : i ≫ pZ = f) :
    WeakEquivalence (pullback.map f g pZ g i (𝟙 Y) (𝟙 Z) (by simp [hiZ]) (by simp)) := by
  let facZ := factorizationData (trivialCofibrations C) (fibrations C) (prod.lift (𝟙 Z) (𝟙 Z))
  let ZI := facZ.Z; let c := facZ.i; let δ := facZ.p
  let d₀ := δ ≫ prod.fst; let d₁ := δ ≫ prod.snd
  have hc₀ : c ≫ d₀ = 𝟙 Z := by rw [← assoc, facZ.fac, prod.lift_fst]
  have hc₁ : c ≫ d₁ = 𝟙 Z := by rw [← assoc, facZ.fac, prod.lift_snd]
  have : Fibration d₀ := have := fibration_prod_fst (A := Z) (B := Z); inferInstance
  have : Fibration d₁ := have := fibration_prod_snd (A := Z) (B := Z); inferInstance
  have : WeakEquivalence d₀ := weakEquivalence_of_precomp_of_fac hc₀
  have : WeakEquivalence d₁ := weakEquivalence_of_precomp_of_fac hc₁
  have hsqH : CommSq (f ≫ c) i δ (prod.lift (pX ≫ f) pZ) :=
    ⟨prod.hom_ext
      (by rw [assoc, assoc, ← assoc c, facZ.fac, prod.lift_fst, comp_id, assoc, prod.lift_fst,
            ← assoc i, hiX, id_comp])
      (by rw [assoc, assoc, ← assoc c, facZ.fac, prod.lift_snd, comp_id, assoc, prod.lift_snd,
            hiZ])⟩
  let H := hsqH.lift
  have hiH : i ≫ H = f ≫ c := hsqH.fac_left
  have hHd₀ : H ≫ d₀ = pX ≫ f := by rw [← assoc, hsqH.fac_right, prod.lift_fst]
  have hHd₁ : H ≫ d₁ = pZ := by rw [← assoc, hsqH.fac_right, prod.lift_snd]
  let w₀Z := pullback.fst d₀ g; let w₀Y := pullback.snd d₀ g
  let w₁Z := pullback.fst d₁ g; let w₁Y := pullback.snd d₁ g
  have hw₀Z_fib : Fibration w₀Z := by
    dsimp [w₀Z]; rw [fibration_iff]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₀ g).flip (mem_fibrations g)
  have hw₁Z_fib : Fibration w₁Z := by
    dsimp [w₁Z]; rw [fibration_iff]
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₁ g).flip (mem_fibrations g)
  have : WeakEquivalence w₀Y := (weakEquivalence_iff _).mpr
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₀ g) (mem_trivialFibrations d₀)).2
  have : WeakEquivalence w₁Y := (weakEquivalence_iff _).mpr
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback d₁ g) (mem_trivialFibrations d₁)).2
  let s₀ := pullback.lift (g ≫ c) (𝟙 Y) (by rw [assoc, hc₀, comp_id, id_comp])
  let facW := factorizationData (trivialCofibrations C) (fibrations C) s₀
  have : Cofibration facW.i := ((mem_trivialCofibrations_iff facW.i).mp facW.hi).1
  let w'Z := facW.p ≫ w₀Z
  have hw'Z_fib : Fibration w'Z := inferInstance
  have : WeakEquivalence (s₀ ≫ w₀Y) := by
    have : s₀ ≫ w₀Y = 𝟙 Y := by simp [s₀, w₀Y]
    rw [this]; infer_instance
  have : WeakEquivalence (facW.p ≫ w₀Y) :=
    weakEquivalence_of_precomp_of_fac (by rw [← assoc, facW.fac])
  have hqW_weq : WeakEquivalence facW.p := weakEquivalence_of_postcomp facW.p w₀Y
  have hsqL : CommSq (𝟙 Y) facW.i g (w'Z ≫ d₁) :=
    ⟨by rw [← assoc, ← assoc facW.i, facW.fac]; simp [s₀, w₀Z, assoc, hc₁]⟩
  let LW := hsqL.lift
  have : WeakEquivalence LW := weakEquivalence_of_precomp_of_fac hsqL.fac_left
  let m₁ := pullback.lift w'Z LW hsqL.fac_right.symm
  have hm₁_weq : WeakEquivalence m₁ :=
    weakEquivalence_of_postcomp_of_fac (pullback.lift_snd w'Z LW hsqL.fac_right.symm)
  let OW₀ : Over ZI := Over.mk w₀Z; let OW' : Over ZI := Over.mk w'Z
  let OW₁ : Over ZI := Over.mk w₁Z
  have : IsFibrant OW₀ := (isFibrant_over_iff OW₀).mpr hw₀Z_fib
  have : IsFibrant OW' := (isFibrant_over_iff OW').mpr hw'Z_fib
  have : IsFibrant OW₁ := (isFibrant_over_iff OW₁).mpr hw₁Z_fib
  let mq : OW' ⟶ OW₀ := Over.homMk facW.p rfl
  let mm : OW' ⟶ OW₁ := Over.homMk m₁ (pullback.lift_fst _ _ _)
  have : WeakEquivalence mq := (weakEquivalences_over_iff ZI mq).mpr hqW_weq
  have : WeakEquivalence mm := (weakEquivalences_over_iff ZI mm).mpr hm₁_weq
  have hHq_weq : WeakEquivalence (((Over.pullback H).map mq).left) := (weakEquivalences_over_iff E
    _).mp (Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant (Over.pullback H) mq)
  have hHm_weq : WeakEquivalence (((Over.pullback H).map mm).left) := (weakEquivalences_over_iff E
    _).mp (Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant (Over.pullback H) mm)
  have hXq_weq : WeakEquivalence (((Over.pullback (f ≫ c)).map mq).left) :=
    (weakEquivalences_over_iff X _).mp
      (Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant (Over.pullback (f ≫ c)) mq)
  have hXm_weq : WeakEquivalence (((Over.pullback (f ≫ c)).map mm).left) :=
    (weakEquivalences_over_iff X _).mp
      (Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant (Over.pullback (f ≫ c)) mm)
  let φ₀ := pullback.map w₀Z (f ≫ c) w₀Z H (𝟙 _) i (𝟙 ZI) (by rw [comp_id, id_comp])
    (by rw [comp_id, hiH])
  let φ' := pullback.map w'Z (f ≫ c) w'Z H (𝟙 _) i (𝟙 ZI) (by rw [comp_id, id_comp])
    (by rw [comp_id, hiH])
  let φ₁ := pullback.map w₁Z (f ≫ c) w₁Z H (𝟙 _) i (𝟙 ZI) (by rw [comp_id, id_comp])
    (by rw [comp_id, hiH])
  have hnat_q : φ' ≫ ((Over.pullback H).map mq).left =
      ((Over.pullback (f ≫ c)).map mq).left ≫ φ₀ := pullback_overPullback_nat i (f ≫ c) H hiH mq
  have hnat_m : φ' ≫ ((Over.pullback H).map mm).left =
      ((Over.pullback (f ≫ c)).map mm).left ≫ φ₁ := pullback_overPullback_nat i (f ≫ c) H hiH mm
  have hfc₀ : (f ≫ c) ≫ d₀ = f := by rw [assoc, hc₀, comp_id]
  have hfc₁ : (f ≫ c) ≫ d₁ = f := by rw [assoc, hc₁, comp_id]
  let αX₀ := pullbackSectionMap hfc₀ (g := g); let αE₀ := pullbackSectionMap hHd₀ (g := g)
  have : IsIso αX₀ := isIso_pullbackSectionMap hfc₀
  have : IsIso αE₀ := isIso_pullbackSectionMap hHd₀
  have hφ₀_eq : φ₀ ≫ αE₀ = αX₀ ≫ pullback.map f g (pX ≫ f) g i (𝟙 Y) (𝟙 Z)
      (by rw [← assoc, hiX, id_comp, comp_id]) (by simp) := by
    apply pullback.hom_ext
    · rw [assoc, pullbackSectionMap_fst, assoc, pullback.lift_fst,
        pullbackSectionMap_fst_assoc, pullback.lift_snd]
    · rw [assoc, pullbackSectionMap_snd, assoc, pullback.lift_snd, comp_id,
        pullbackSectionMap_snd, ← assoc, pullback.lift_fst, comp_id]
  have := weakEquivalence_pullback_map_over_of_trivialFibrations
    (pX ≫ f) g f g pX (𝟙 Y) rfl (id_comp g)
  have hsec_eq :
      pullback.map f g (pX ≫ f) g i (𝟙 Y) (𝟙 Z)
          (by rw [← assoc, hiX, id_comp, comp_id]) (by simp) ≫
        pullback.map (pX ≫ f) g f g pX (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 (pullback f g) := by
    apply pullback.hom_ext <;> simp [hiX]
  have := weakEquivalence_of_postcomp_of_fac hsec_eq
  have : WeakEquivalence φ₀ := by
    have : WeakEquivalence (φ₀ ≫ αE₀) := by rw [hφ₀_eq]; infer_instance
    exact weakEquivalence_of_postcomp φ₀ αE₀
  have : WeakEquivalence φ' := by
    have : WeakEquivalence (φ' ≫ ((Over.pullback H).map mq).left) := by
      rw [show φ' ≫ ((Over.pullback H).map mq).left = _ from hnat_q]; infer_instance
    exact weakEquivalence_of_postcomp φ' ((Over.pullback H).map mq).left
  have : WeakEquivalence φ₁ := by
    have : WeakEquivalence (((Over.pullback (f ≫ c)).map mm).left ≫ φ₁) := by
      rw [show ((Over.pullback (f ≫ c)).map mm).left ≫ φ₁ = _ from hnat_m.symm]; infer_instance
    exact weakEquivalence_of_precomp ((Over.pullback (f ≫ c)).map mm).left φ₁
  let αX₁ := pullbackSectionMap hfc₁ (g := g); let αE₁ := pullbackSectionMap hHd₁ (g := g)
  have : IsIso αX₁ := isIso_pullbackSectionMap hfc₁
  have : IsIso αE₁ := isIso_pullbackSectionMap hHd₁
  have hfinal : inv αX₁ ≫ φ₁ ≫ αE₁ =
      pullback.map f g pZ g i (𝟙 Y) (𝟙 Z) (by simp [hiZ]) (by simp) := by
    rw [IsIso.inv_comp_eq]; apply pullback.hom_ext
    · rw [assoc, pullbackSectionMap_fst, assoc, pullback.lift_fst,
        pullbackSectionMap_fst_assoc, pullback.lift_snd]
    · rw [assoc, pullbackSectionMap_snd, assoc, pullback.lift_snd, comp_id,
        pullbackSectionMap_snd, ← assoc, pullback.lift_fst, comp_id]
  rw [← hfinal]; infer_instance

/-- In any model category `C`, every strict pullback square of fibrant objects `(X, Z)` whose
right vertical leg `g : Y ⟶ Z` is a fibration is unconditionally a homotopy pullback square. -/
theorem isHomotopyPullback_of_isPullback_of_fibration_of_isFibrant
    {P X Y Z : C} [IsFibrant X] [IsFibrant Z]
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration g]
    (sq : IsPullback p₁ p₂ f g) : IsHomotopyPullback p₁ p₂ f g := by
  let fac := factorizationData (trivialCofibrations C) (fibrations C) (prod.lift (𝟙 X) f)
  have : Cofibration fac.i := ((mem_trivialCofibrations_iff fac.i).mp fac.hi).1
  let pX := fac.p ≫ prod.fst; let pZ := fac.p ≫ prod.snd
  have : Fibration pX := have := fibration_prod_fst (A := X) (B := Z); inferInstance
  have hpZ_fib : Fibration pZ := have := fibration_prod_snd (A := X) (B := Z); inferInstance
  have hiX : fac.i ≫ pX = 𝟙 X := by rw [← assoc, fac.fac, prod.lift_fst]
  have hiZ : fac.i ≫ pZ = f := by rw [← assoc, fac.fac, prod.lift_snd]
  have : WeakEquivalence pX := weakEquivalence_of_precomp_of_fac hiX
  let d : HomotopyPullbackSquare f g :=
    { leftObj := fac.Z, baseObj := Z, rightObj := Y, left := pZ, right := g
      mapLeft := fac.i, mapBase := 𝟙 Z, mapRight := 𝟙 Y
      weakEquivalence_mapLeft := inferInstance, weakEquivalence_mapBase := inferInstance
      weakEquivalence_mapRight := inferInstance, isFibrant_baseObj := inferInstance
      fibration_left := hpZ_fib, fibration_right := inferInstance
      fac_left := by rw [hiZ, comp_id], fac_right := by rw [id_comp, comp_id]
      apex := pullback pZ g, fst := pullback.fst pZ g, snd := pullback.snd pZ g
      isPullback := IsPullback.of_hasPullback pZ g }
  have hlift_eq : d.lift p₁ p₂ sq.w =
      sq.isoPullback.hom ≫ pullback.map f g pZ g fac.i (𝟙 Y) (𝟙 Z) (by simp [hiZ]) (by simp) := by
    apply pullback.hom_ext
    · rw [assoc, pullback.lift_fst]; exact (d.lift_fst p₁ p₂ sq.w).trans (by simp [d])
    · rw [assoc, pullback.lift_snd]; exact (d.lift_snd p₁ p₂ sq.w).trans (by simp [d])
  have := weakEquivalence_pullback_map_of_isFibrant_trivialCofibration_fibration
    f g fac.i pX pZ hiX hiZ
  exact (isHomotopyPullback_iff p₁ p₂ f g).mpr ⟨sq.w, d, by rw [hlift_eq]; infer_instance⟩

/-- In any model category `C`, when `X` and `Z` are fibrant, one-leg fibrant replacement computes
`IsHomotopyPullback` for any factorization `Y —j→ Y' —g'→ Z` (`WeakEquivalence j`,
`Fibration g'`, `j ≫ g' = g`) and pullback square `(fst, snd, f, g')`. -/
theorem isHomotopyPullback_iff_oneLeg_of_isFibrant
    {P X Y Z Y' Q : C} [IsFibrant X] [IsFibrant Z]
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {j : Y ⟶ Y'} {g' : Y' ⟶ Z} [WeakEquivalence j] [Fibration g'] (hfac : j ≫ g' = g)
    {fst : Q ⟶ X} {snd : Q ⟶ Y'} (sq : IsPullback fst snd f g') :
    IsHomotopyPullback p₁ p₂ f g ↔
      ∃ h : p₁ ≫ f = p₂ ≫ g, WeakEquivalence (sq.lift p₁ (p₂ ≫ j) (by rw [h, assoc, hfac])) :=
  isHomotopyPullback_iff_oneLeg_of_aux hfac sq
    (isHomotopyPullback_of_isPullback_of_fibration_of_isFibrant sq)

/-! #### Pasting Law for Homotopy Pullbacks (Unconditional) -/

/-- **Pasting law for homotopy pullbacks**: given two horizontally adjacent commutative squares
whose right-hand square `(p₁, p₂, f, g)` is a homotopy pullback, the outer rectangle is a
homotopy pullback if and only if the left-hand square `(a₁, a₂, h, p₁)` is a homotopy pullback. -/
theorem isHomotopyPullback_pasting_left
    {A P Y W X Z : C} {a₁ : A ⟶ W} {a₂ : A ⟶ P} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    {h : W ⟶ X} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hL : a₁ ≫ h = a₂ ≫ p₁) (hR : IsHomotopyPullback p₁ p₂ f g) :
    IsHomotopyPullback a₁ (a₂ ≫ p₂) (h ≫ f) g ↔ IsHomotopyPullback a₁ a₂ h p₁ := by
  let dR := HomotopyPullbackSquare.ofFactorization f g
  let c := dR.lift p₁ p₂ hR.w
  have : WeakEquivalence c := hR.weakEquivalence_lift dR
  let facW := factorizationData (trivialCofibrations C) (fibrations C) (h ≫ dR.mapLeft)
  let dL : HomotopyPullbackSquare h p₁ :=
    { leftObj := facW.Z, baseObj := dR.leftObj, rightObj := dR.apex
      left := facW.p, right := dR.fst, mapLeft := facW.i, mapBase := dR.mapLeft, mapRight := c
      weakEquivalence_mapLeft := inferInstance, weakEquivalence_mapBase := inferInstance
      weakEquivalence_mapRight := inferInstance, isFibrant_baseObj := inferInstance
      fibration_left := inferInstance, fibration_right := inferInstance
      fac_left := facW.fac, fac_right := dR.lift_fst p₁ p₂ hR.w
      apex := pullback facW.p dR.fst
      fst := pullback.fst facW.p dR.fst, snd := pullback.snd facW.p dR.fst
      isPullback := IsPullback.of_hasPullback facW.p dR.fst }
  let dOuter : HomotopyPullbackSquare (h ≫ f) g :=
    { leftObj := facW.Z, baseObj := dR.baseObj, rightObj := dR.rightObj
      left := facW.p ≫ dR.left, right := dR.right
      mapLeft := facW.i, mapBase := dR.mapBase, mapRight := dR.mapRight
      weakEquivalence_mapLeft := inferInstance, weakEquivalence_mapBase := inferInstance
      weakEquivalence_mapRight := inferInstance, isFibrant_baseObj := inferInstance
      fibration_left := inferInstance, fibration_right := inferInstance
      fac_left := by rw [← assoc, facW.fac, assoc, dR.fac_left, assoc], fac_right := dR.fac_right
      apex := pullback facW.p dR.fst
      fst := pullback.fst facW.p dR.fst, snd := pullback.snd facW.p dR.fst ≫ dR.snd
      isPullback := (IsPullback.of_hasPullback facW.p dR.fst).paste_vert dR.isPullback }
  have hOuter : a₁ ≫ (h ≫ f) = (a₂ ≫ p₂) ≫ g := by rw [← assoc, hL, assoc, hR.w, assoc]
  have hlift_eq : dL.lift a₁ a₂ hL = dOuter.lift a₁ (a₂ ≫ p₂) hOuter :=
    dOuter.isPullback.hom_ext (by rw [dOuter.lift_fst]; exact dL.lift_fst a₁ a₂ hL) (by
      rw [dOuter.lift_snd]
      change dL.lift a₁ a₂ hL ≫ dL.snd ≫ dR.snd = (a₂ ≫ p₂) ≫ dR.mapRight
      rw [← assoc, dL.lift_snd, assoc]
      change a₂ ≫ c ≫ dR.snd = (a₂ ≫ p₂) ≫ dR.mapRight
      rw [dR.lift_snd, assoc])
  refine ⟨fun hO ↦ ?_, fun hLeft ↦ ?_⟩
  · rw [isHomotopyPullback_iff]; exact ⟨hL, dL, hlift_eq ▸ hO.weakEquivalence_lift dOuter⟩
  · rw [isHomotopyPullback_iff]; exact ⟨hOuter, dOuter, hlift_eq ▸ hLeft.weakEquivalence_lift dL⟩

end HomotopyPullback

/-! ### Part 2: Homotopy Pushouts and Opposite Duality -/

section HomotopyPushout

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A Reedy cofibrant span replacement of a span `X ←f— A —g→ Y` in a model category `C`,
consisting of a levelwise weak equivalence `(mapLeft, mapBase, mapRight)` from a Reedy cofibrant
span `leftObj ←left— baseObj —right→ rightObj` (`IsCofibrant baseObj`, `Cofibration left`,
`Cofibration right`) to `(f, g)`, together with a pushout square for `(left, right)`. -/
structure HomotopyPushoutSquare {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) where
  /-- The replaced base vertex `A'`. -/ baseObj : C
  /-- The replaced left vertex `X'`. -/ leftObj : C
  /-- The replaced right vertex `Y'`. -/ rightObj : C
  /-- The replaced left leg `f' : A' ⟶ X'`. -/ left : baseObj ⟶ leftObj
  /-- The replaced right leg `g' : A' ⟶ Y'`. -/ right : baseObj ⟶ rightObj
  /-- Weak equivalence `u : A' ⟶ A`. -/ mapBase : baseObj ⟶ A
  /-- Weak equivalence `v : X' ⟶ X`. -/ mapLeft : leftObj ⟶ X
  /-- Weak equivalence `w : Y' ⟶ Y`. -/ mapRight : rightObj ⟶ Y
  /-- Proof that `mapBase` is a weak equivalence. -/
  weakEquivalence_mapBase : WeakEquivalence mapBase
  /-- Proof that `mapLeft` is a weak equivalence. -/
  weakEquivalence_mapLeft : WeakEquivalence mapLeft
  /-- Proof that `mapRight` is a weak equivalence. -/
  weakEquivalence_mapRight : WeakEquivalence mapRight
  /-- Proof that `baseObj` is cofibrant. -/ isCofibrant_baseObj : IsCofibrant baseObj
  /-- Proof that `left` is a cofibration. -/ cofibration_left : Cofibration left
  /-- Proof that `right` is a cofibration. -/ cofibration_right : Cofibration right
  /-- Commutativity of the left replacement square `left ≫ mapLeft = mapBase ≫ f`. -/
  fac_left : left ≫ mapLeft = mapBase ≫ f
  /-- Commutativity of the right replacement square `right ≫ mapRight = mapBase ≫ g`. -/
  fac_right : right ≫ mapRight = mapBase ≫ g
  /-- Apex of the pushout square for `(left, right)`. -/ apex : C
  /-- First coprojection of the pushout square. -/ inl : leftObj ⟶ apex
  /-- Second coprojection of the pushout square. -/ inr : rightObj ⟶ apex
  /-- Proof that `(left, right, inl, inr)` is a pushout square. -/
  isPushout : IsPushout left right inl inr

namespace HomotopyPushoutSquare

variable {A X Y : C} {f : A ⟶ X} {g : A ⟶ Y}

/-- The base replacement map `d.mapBase` is a weak equivalence. -/
instance instWeakEquivalenceMapBase (d : HomotopyPushoutSquare f g) : WeakEquivalence d.mapBase :=
  d.weakEquivalence_mapBase
/-- The left replacement map `d.mapLeft` is a weak equivalence. -/
instance instWeakEquivalenceMapLeft (d : HomotopyPushoutSquare f g) : WeakEquivalence d.mapLeft :=
  d.weakEquivalence_mapLeft
/-- The right replacement map `d.mapRight` is a weak equivalence. -/
instance instWeakEquivalenceMapRight (d : HomotopyPushoutSquare f g) :
    WeakEquivalence d.mapRight := d.weakEquivalence_mapRight
/-- The replaced base `d.baseObj` is cofibrant. -/
instance instIsCofibrantBaseObj (d : HomotopyPushoutSquare f g) : IsCofibrant d.baseObj :=
  d.isCofibrant_baseObj
/-- The replaced left leg `d.left` is a cofibration. -/
instance instCofibrationLeft (d : HomotopyPushoutSquare f g) : Cofibration d.left :=
  d.cofibration_left
/-- The replaced right leg `d.right` is a cofibration. -/
instance instCofibrationRight (d : HomotopyPushoutSquare f g) : Cofibration d.right :=
  d.cofibration_right
/-- The replaced left vertex `d.leftObj` is cofibrant. -/
instance instIsCofibrantLeftObj (d : HomotopyPushoutSquare f g) : IsCofibrant d.leftObj :=
  isCofibrant_of_cofibration d.left
/-- The replaced right vertex `d.rightObj` is cofibrant. -/
instance instIsCofibrantRightObj (d : HomotopyPushoutSquare f g) : IsCofibrant d.rightObj :=
  isCofibrant_of_cofibration d.right
/-- The first coprojection `d.inl` is a cofibration, being the cobase change of `d.right`. -/
instance instCofibrationInl (d : HomotopyPushoutSquare f g) : Cofibration d.inl := by
  rw [cofibration_iff]; exact MorphismProperty.of_isPushout d.isPushout (mem_cofibrations d.right)
/-- The second coprojection `d.inr` is a cofibration, being the cobase change of `d.left`. -/
instance instCofibrationInr (d : HomotopyPushoutSquare f g) : Cofibration d.inr := by
  rw [cofibration_iff]
  exact MorphismProperty.of_isPushout d.isPushout.flip (mem_cofibrations d.left)
/-- The pushout apex `d.apex` is cofibrant. -/
instance instIsCofibrantApex (d : HomotopyPushoutSquare f g) : IsCofibrant d.apex :=
  isCofibrant_of_cofibration d.inl

/-- The canonical comparison morphism `d.apex ⟶ Q` induced by a commutative square
`f ≫ q₁ = g ≫ q₂`. -/
noncomputable def desc (d : HomotopyPushoutSquare f g) {Q : C} (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q)
    (h : f ≫ q₁ = g ≫ q₂) : d.apex ⟶ Q :=
  d.isPushout.desc (d.mapLeft ≫ q₁) (d.mapRight ≫ q₂)
    (by rw [← assoc, d.fac_left, assoc, h, ← assoc, ← d.fac_right, assoc])

/-- Precomposition of the comparison morphism with `d.inl` recovers `d.mapLeft ≫ q₁`. -/
@[simp, grind =]
theorem inl_desc (d : HomotopyPushoutSquare f g) {Q : C} (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q)
    (h : f ≫ q₁ = g ≫ q₂) : d.inl ≫ d.desc q₁ q₂ h = d.mapLeft ≫ q₁ := d.isPushout.inl_desc _ _ _

/-- Precomposition of the comparison morphism with `d.inr` recovers `d.mapRight ≫ q₂`. -/
@[simp, grind =]
theorem inr_desc (d : HomotopyPushoutSquare f g) {Q : C} (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q)
    (h : f ≫ q₁ = g ≫ q₂) : d.inr ≫ d.desc q₁ q₂ h = d.mapRight ≫ q₂ := d.isPushout.inr_desc _ _ _

/-- Opposite duality sending a Reedy cofibrant span replacement of `(f, g)` in `C` to a Reedy
fibrant cospan replacement of `(f.op, g.op)` in `Cᵒᵖ`. -/
@[expose]
def op (d : HomotopyPushoutSquare f g) : HomotopyPullbackSquare f.op g.op where
  leftObj := Opposite.op d.leftObj; baseObj := Opposite.op d.baseObj
  rightObj := Opposite.op d.rightObj; left := d.left.op; right := d.right.op
  mapLeft := d.mapLeft.op; mapBase := d.mapBase.op; mapRight := d.mapRight.op
  weakEquivalence_mapLeft := (weakEquivalences_op_iff d.mapLeft).mpr d.weakEquivalence_mapLeft
  weakEquivalence_mapBase := (weakEquivalences_op_iff d.mapBase).mpr d.weakEquivalence_mapBase
  weakEquivalence_mapRight := (weakEquivalences_op_iff d.mapRight).mpr d.weakEquivalence_mapRight
  isFibrant_baseObj := (isFibrant_op_iff _).mpr d.isCofibrant_baseObj
  fibration_left := (fibration_op_iff d.left).mpr d.cofibration_left
  fibration_right := (fibration_op_iff d.right).mpr d.cofibration_right
  fac_left := Quiver.Hom.unop_inj (by simpa using d.fac_left)
  fac_right := Quiver.Hom.unop_inj (by simpa using d.fac_right)
  apex := Opposite.op d.apex; fst := d.inl.op; snd := d.inr.op; isPullback := d.isPushout.op.flip

/-- Inverse opposite duality sending a Reedy fibrant cospan replacement of `(f.op, g.op)` in
`Cᵒᵖ` to a Reedy cofibrant span replacement of `(f, g)` in `C`. -/
@[expose]
def unop (d : HomotopyPullbackSquare f.op g.op) : HomotopyPushoutSquare f g where
  baseObj := Opposite.unop d.baseObj; leftObj := Opposite.unop d.leftObj
  rightObj := Opposite.unop d.rightObj; left := d.left.unop; right := d.right.unop
  mapBase := d.mapBase.unop; mapLeft := d.mapLeft.unop; mapRight := d.mapRight.unop
  weakEquivalence_mapBase := (weakEquivalences_unop_iff d.mapBase).mpr d.weakEquivalence_mapBase
  weakEquivalence_mapLeft := (weakEquivalences_unop_iff d.mapLeft).mpr d.weakEquivalence_mapLeft
  weakEquivalence_mapRight := (weakEquivalences_unop_iff d.mapRight).mpr d.weakEquivalence_mapRight
  isCofibrant_baseObj := (isFibrant_op_iff _).mp d.isFibrant_baseObj
  cofibration_left := (cofibration_unop_iff d.left).mpr d.fibration_left
  cofibration_right := (cofibration_unop_iff d.right).mpr d.fibration_right
  fac_left := Quiver.Hom.op_inj (by simpa using d.fac_left)
  fac_right := Quiver.Hom.op_inj (by simpa using d.fac_right)
  apex := Opposite.unop d.apex; inl := d.fst.unop; inr := d.snd.unop
  isPushout := d.isPullback.flip.unop

/-- Swapping the two legs of a Reedy cofibrant span replacement produces a replacement for
`(g, f)`. -/
@[expose]
def flip (d : HomotopyPushoutSquare f g) : HomotopyPushoutSquare g f where
  baseObj := d.baseObj; leftObj := d.rightObj; rightObj := d.leftObj
  left := d.right; right := d.left
  mapBase := d.mapBase; mapLeft := d.mapRight; mapRight := d.mapLeft
  weakEquivalence_mapBase := d.weakEquivalence_mapBase
  weakEquivalence_mapLeft := d.weakEquivalence_mapRight
  weakEquivalence_mapRight := d.weakEquivalence_mapLeft
  isCofibrant_baseObj := d.isCofibrant_baseObj
  cofibration_left := d.cofibration_right; cofibration_right := d.cofibration_left
  fac_left := d.fac_right; fac_right := d.fac_left
  apex := d.apex; inl := d.inr; inr := d.inl; isPushout := d.isPushout.flip

/-- Canonical Reedy cofibrant span replacement constructed from
`HomotopyPullbackSquare.ofFactorization` in `Cᵒᵖ`. -/
noncomputable def ofFactorization (f : A ⟶ X) (g : A ⟶ Y) : HomotopyPushoutSquare f g :=
  HomotopyPushoutSquare.unop (HomotopyPullbackSquare.ofFactorization f.op g.op)

/-- Any strict pushout square for a span `(f, g)` that is already Reedy cofibrant (`IsCofibrant A`,
`Cofibration f`, `Cofibration g`) defines a Reedy cofibrant replacement with identity replacement
maps. -/
@[expose]
def ofReedyCofibrant {Q : C} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} (sq : IsPushout f g q₁ q₂)
    [hA : IsCofibrant A] [hf : Cofibration f] [hg : Cofibration g] :
    HomotopyPushoutSquare f g where
  baseObj := A; leftObj := X; rightObj := Y; left := f; right := g
  mapBase := 𝟙 A; mapLeft := 𝟙 X; mapRight := 𝟙 Y
  weakEquivalence_mapBase := inferInstance; weakEquivalence_mapLeft := inferInstance
  weakEquivalence_mapRight := inferInstance
  isCofibrant_baseObj := hA; cofibration_left := hf; cofibration_right := hg
  fac_left := (comp_id f).trans (id_comp f).symm; fac_right := (comp_id g).trans (id_comp g).symm
  apex := Q; inl := q₁; inr := q₂; isPushout := sq

end HomotopyPushoutSquare

/-- A commutative square `(f, g, q₁, q₂)` is a *homotopy pushout square* if it commutes and for
every Reedy cofibrant span replacement `d` of `(f, g)`, the canonical comparison morphism
`d.desc q₁ q₂ h : d.apex ⟶ Q` is a weak equivalence. -/
@[expose]
def IsHomotopyPushout {A X Y Q : C} (f : A ⟶ X) (g : A ⟶ Y) (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q) : Prop :=
  ∃ h : f ≫ q₁ = g ≫ q₂, ∀ d : HomotopyPushoutSquare f g, WeakEquivalence (d.desc q₁ q₂ h)

/-- Definitional unfolding of `IsHomotopyPushout`. -/
theorem isHomotopyPushout_def {A X Y Q : C} (f : A ⟶ X) (g : A ⟶ Y) (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q) :
    IsHomotopyPushout f g q₁ q₂ =
      (∃ h : f ≫ q₁ = g ≫ q₂, ∀ d : HomotopyPushoutSquare f g, WeakEquivalence (d.desc q₁ q₂ h)) :=
  rfl

/-- A homotopy pushout square commutes. -/
theorem IsHomotopyPushout.w {A X Y Q : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    (h : IsHomotopyPushout f g q₁ q₂) : f ≫ q₁ = g ≫ q₂ := h.1

/-- The comparison morphism from any Reedy cofibrant span replacement into a homotopy pushout
square is a weak equivalence. -/
theorem IsHomotopyPushout.weakEquivalence_desc {A X Y Q : C} {f : A ⟶ X} {g : A ⟶ Y}
    {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} (h : IsHomotopyPushout f g q₁ q₂)
    (d : HomotopyPushoutSquare f g) : WeakEquivalence (d.desc q₁ q₂ h.w) := h.2 d

private lemma op_desc_eq_lift {A X Y Q : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    (h : f ≫ q₁ = g ≫ q₂) (d : HomotopyPushoutSquare f g) :
    (d.desc q₁ q₂ h).op = d.op.lift q₁.op q₂.op (Quiver.Hom.unop_inj h) :=
  d.op.isPullback.hom_ext (by rw [d.op.lift_fst]; exact Quiver.Hom.unop_inj (d.inl_desc q₁ q₂ h))
    (by rw [d.op.lift_snd]; exact Quiver.Hom.unop_inj (d.inr_desc q₁ q₂ h))

private lemma unop_lift_eq_desc {A X Y Q : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    (h : f ≫ q₁ = g ≫ q₂) (d : HomotopyPullbackSquare f.op g.op) :
    (d.lift q₁.op q₂.op (Quiver.Hom.unop_inj h)).unop =
      (HomotopyPushoutSquare.unop d).desc q₁ q₂ h :=
  (HomotopyPushoutSquare.unop d).isPushout.hom_ext
    (by rw [(HomotopyPushoutSquare.unop d).inl_desc]
        exact congrArg Quiver.Hom.unop (d.lift_fst q₁.op q₂.op (Quiver.Hom.unop_inj h)))
    (by rw [(HomotopyPushoutSquare.unop d).inr_desc]
        exact congrArg Quiver.Hom.unop (d.lift_snd q₁.op q₂.op (Quiver.Hom.unop_inj h)))

/-- **Opposite duality**: a square `(f, g, q₁, q₂)` in `C` is a homotopy pushout if and only if
its opposite square `(q₁.op, q₂.op, f.op, g.op)` in `Cᵒᵖ` is a homotopy pullback. -/
@[grind =]
theorem isHomotopyPushout_iff_isHomotopyPullback_op {A X Y Q : C} (f : A ⟶ X) (g : A ⟶ Y)
    (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q) :
    IsHomotopyPushout f g q₁ q₂ ↔ IsHomotopyPullback q₁.op q₂.op f.op g.op := by
  refine ⟨fun ⟨h, hd⟩ ↦ ⟨Quiver.Hom.unop_inj h, fun d ↦ ?_⟩,
    fun ⟨h, hd⟩ ↦ ⟨Quiver.Hom.op_inj (by simpa using h), fun d ↦ ?_⟩⟩
  · rw [← weakEquivalences_unop_iff, unop_lift_eq_desc h d]; exact hd (HomotopyPushoutSquare.unop d)
  · rw [← weakEquivalences_op_iff, op_desc_eq_lift (Quiver.Hom.op_inj (by simpa using h)) d]
    exact hd d.op

/-- **Independence of Reedy cofibrant replacement**: a commutative square is a homotopy pushout
square if and only if the comparison morphism is a weak equivalence for *some* Reedy cofibrant span
replacement of `(f, g)`. -/
@[grind =]
theorem isHomotopyPushout_iff {A X Y Q : C} (f : A ⟶ X) (g : A ⟶ Y) (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q) :
    IsHomotopyPushout f g q₁ q₂ ↔ ∃ (h : f ≫ q₁ = g ≫ q₂) (d : HomotopyPushoutSquare f g),
      WeakEquivalence (d.desc q₁ q₂ h) := by
  rw [isHomotopyPushout_iff_isHomotopyPullback_op, isHomotopyPullback_iff]
  refine ⟨fun ⟨h, d, hd⟩ ↦ ?_, fun ⟨h, d, hd⟩ ↦ ?_⟩
  · have h' : f ≫ q₁ = g ≫ q₂ := Quiver.Hom.op_inj (by simpa using h)
    refine ⟨h', HomotopyPushoutSquare.unop d, ?_⟩
    rw [← unop_lift_eq_desc h' d]; exact (weakEquivalences_unop_iff _).mpr hd
  · refine ⟨Quiver.Hom.unop_inj h, d.op, ?_⟩
    rw [← op_desc_eq_lift h d]; exact (weakEquivalences_op_iff _).mpr hd

/-- Symmetry of homotopy pushout squares. -/
theorem IsHomotopyPushout.flip {A X Y Q : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    (h : IsHomotopyPushout f g q₁ q₂) : IsHomotopyPushout g f q₂ q₁ := by
  rw [isHomotopyPushout_iff_isHomotopyPullback_op] at h ⊢; exact h.flip

/-- A square `(f, g, q₁, q₂)` is a homotopy pushout if and only if its transpose `(g, f, q₂, q₁)`
is a homotopy pushout. -/
theorem isHomotopyPushout_flip_iff {A X Y Q : C} (f : A ⟶ X) (g : A ⟶ Y) (q₁ : X ⟶ Q) (q₂ : Y ⟶ Q) :
    IsHomotopyPushout f g q₁ q₂ ↔ IsHomotopyPushout g f q₂ q₁ :=
  ⟨IsHomotopyPushout.flip, IsHomotopyPushout.flip⟩

/-- Every strict pushout square for a Reedy cofibrant span (`IsCofibrant A`, `Cofibration f`,
`Cofibration g`) is unconditionally a homotopy pushout square. -/
theorem isHomotopyPushout_of_isPushout_of_reedyCofibrant {A X Y Q : C}
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    [IsCofibrant A] [Cofibration f] [Cofibration g]
    (sq : IsPushout f g q₁ q₂) : IsHomotopyPushout f g q₁ q₂ := by
  have : IsFibrant (Opposite.op A) := (isFibrant_op_iff _).mpr inferInstance
  rw [isHomotopyPushout_iff_isHomotopyPullback_op]
  exact isHomotopyPullback_of_isPullback_of_reedyFibrant sq.op.flip

/-- **Existence of homotopy pushouts**: every span `X ←f— A —g→ Y` admits a Reedy cofibrant span
replacement `(u, v, w)` from `(f', g')` together with a homotopy pushout square for `(f', g')`. -/
theorem exists_isHomotopyPushout {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    ∃ (A' X' Y' : C) (u : A' ⟶ A) (v : X' ⟶ X) (w : Y' ⟶ Y)
      (f' : A' ⟶ X') (g' : A' ⟶ Y') (Q : C) (q₁' : X' ⟶ Q) (q₂' : Y' ⟶ Q),
      WeakEquivalence u ∧ WeakEquivalence v ∧ WeakEquivalence w ∧
      IsCofibrant A' ∧ Cofibration f' ∧ Cofibration g' ∧
      f' ≫ v = u ≫ f ∧ g' ≫ w = u ≫ g ∧ IsHomotopyPushout f' g' q₁' q₂' := by
  obtain ⟨X'op, Y'op, A'op, vop, wop, uop, f'op, g'op, Qop, q₁'op, q₂'op,
    hvop, hwop, huop, hA'op, hf'op, hg'op, hfac₁, hfac₂, hpb⟩ := exists_isHomotopyPullback f.op g.op
  refine ⟨Opposite.unop A'op, Opposite.unop X'op, Opposite.unop Y'op,
    uop.unop, vop.unop, wop.unop, f'op.unop, g'op.unop, Opposite.unop Qop, q₁'op.unop, q₂'op.unop,
    (weakEquivalences_unop_iff uop).mpr huop, (weakEquivalences_unop_iff vop).mpr hvop,
    (weakEquivalences_unop_iff wop).mpr hwop, (isFibrant_op_iff _).mp hA'op,
    (cofibration_unop_iff f'op).mpr hf'op, (cofibration_unop_iff g'op).mpr hg'op,
    Quiver.Hom.op_inj (by simpa using hfac₁), Quiver.Hom.op_inj (by simpa using hfac₂), ?_⟩
  rw [isHomotopyPushout_iff_isHomotopyPullback_op]; simpa using hpb

/-- In a left proper model category `C`, every strict pushout square whose left vertical leg `f` is
a cofibration is a homotopy pushout square. -/
theorem isHomotopyPushout_of_isPushout_of_cofibration [IsLeftProper C] {A X Y Q : C}
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} [Cofibration f]
    (sq : IsPushout f g q₁ q₂) : IsHomotopyPushout f g q₁ q₂ := by
  rw [isHomotopyPushout_iff_isHomotopyPullback_op]
  exact isHomotopyPullback_of_isPullback_of_fibration_left sq.op.flip

/-- In a left proper model category `C`, every strict pushout square whose right horizontal leg `g`
is a cofibration is a homotopy pushout square. -/
theorem isHomotopyPushout_of_isPushout_of_cofibration_right [IsLeftProper C] {A X Y Q : C}
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} [Cofibration g]
    (sq : IsPushout f g q₁ q₂) : IsHomotopyPushout f g q₁ q₂ :=
  (isHomotopyPushout_of_isPushout_of_cofibration sq.flip).flip

/-- **Unconditional homotopy invariance of homotopy pushouts**: in any model category `C`, a
levelwise weak equivalence of spans `(u, v, w)` between two homotopy pushout squares induces a weak
equivalence `φ : Q ⟶ Q'` on apexes. -/
theorem isHomotopyPushout_invariance
    {A X Y Q A' X' Y' Q' : C}
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {q₁' : X' ⟶ Q'} {q₂' : Y' ⟶ Q'}
    {u : A ⟶ A'} {v : X ⟶ X'} {w : Y ⟶ Y'} {φ : Q ⟶ Q'}
    [WeakEquivalence u] [WeakEquivalence v] [WeakEquivalence w]
    (hQ : IsHomotopyPushout f g q₁ q₂) (hQ' : IsHomotopyPushout f' g' q₁' q₂')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g')
    (hφ₁ : q₁ ≫ φ = v ≫ q₁') (hφ₂ : q₂ ≫ φ = w ≫ q₂') : WeakEquivalence φ :=
  (weakEquivalences_op_iff φ).mp <| isHomotopyPullback_invariance
    (u := v.op) (v := u.op) (w := w.op) (φ := φ.op)
    ((isHomotopyPushout_iff_isHomotopyPullback_op ..).mp hQ')
    ((isHomotopyPushout_iff_isHomotopyPullback_op ..).mp hQ)
    (Quiver.Hom.unop_inj hf.symm) (Quiver.Hom.unop_inj hg.symm)
    (Quiver.Hom.unop_inj hφ₁) (Quiver.Hom.unop_inj hφ₂)

/-- Homotopy pushout squares are invariant under levelwise weak equivalences of squares in any
model category `C`. -/
theorem isHomotopyPushout_iff_of_weakEquivalence
    {A X Y Q A' X' Y' Q' : C}
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {q₁' : X' ⟶ Q'} {q₂' : Y' ⟶ Q'}
    {u : A ⟶ A'} {v : X ⟶ X'} {w : Y ⟶ Y'} {φ : Q ⟶ Q'}
    [WeakEquivalence u] [WeakEquivalence v] [WeakEquivalence w] [WeakEquivalence φ]
    (hsq : f ≫ q₁ = g ≫ q₂) (hsq' : f' ≫ q₁' = g' ≫ q₂')
    (hf : f ≫ v = u ≫ f') (hg : g ≫ w = u ≫ g')
    (hφ₁ : q₁ ≫ φ = v ≫ q₁') (hφ₂ : q₂ ≫ φ = w ≫ q₂') :
    IsHomotopyPushout f g q₁ q₂ ↔ IsHomotopyPushout f' g' q₁' q₂' := by
  rw [isHomotopyPushout_iff_isHomotopyPullback_op, isHomotopyPushout_iff_isHomotopyPullback_op]
  exact (isHomotopyPullback_iff_of_weakEquivalence (u := v.op) (v := u.op) (w := w.op)
    (φ := φ.op) (Quiver.Hom.unop_inj hsq') (Quiver.Hom.unop_inj hsq)
    (Quiver.Hom.unop_inj hf.symm) (Quiver.Hom.unop_inj hg.symm)
    (Quiver.Hom.unop_inj hφ₁) (Quiver.Hom.unop_inj hφ₂)).symm

private lemma isHomotopyPushout_iff_oneLeg_of_aux
    {A X Y Q A' R : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    {f' : A ⟶ A'} {p : A' ⟶ X} [WeakEquivalence p] (hfac : f' ≫ p = f)
    {inl : A' ⟶ R} {inr : Y ⟶ R} (sq : IsPushout f' g inl inr)
    (hR : IsHomotopyPushout f' g inl inr) :
    IsHomotopyPushout f g q₁ q₂ ↔
      ∃ h : f ≫ q₁ = g ≫ q₂, WeakEquivalence (sq.desc (p ≫ q₁) q₂ (by rw [← assoc, hfac, h])) := by
  refine ⟨fun hQ ↦ ⟨hQ.w, ?_⟩, fun ⟨h, _⟩ ↦ ?_⟩
  · exact isHomotopyPushout_invariance (u := 𝟙 A) (v := p) (w := 𝟙 Y) hR hQ
      (by simp [hfac]) (by simp) (by simp) (by simp)
  · have hdesc : f' ≫ p ≫ q₁ = g ≫ q₂ := by rw [← assoc, hfac, h]
    let φ := sq.desc (p ≫ q₁) q₂ hdesc
    exact (isHomotopyPushout_iff_of_weakEquivalence (φ := φ) (u := 𝟙 A) (v := p) (w := 𝟙 Y)
      sq.w h (by rw [hfac, id_comp]) (by simp) (by simp [φ]) (by simp [φ])).mp hR

/-- In a left proper model category `C`, one-leg cofibrant replacement computes `IsHomotopyPushout`
for any factorization `A —f'→ A' —p→ X` (`Cofibration f'`, `WeakEquivalence p`, `f' ≫ p = f`) and
pushout square `(f', g, inl, inr)`. -/
theorem isHomotopyPushout_iff_oneLeg_of_isLeftProper [IsLeftProper C]
    {A X Y Q A' R : C} {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    {f' : A ⟶ A'} {p : A' ⟶ X} [Cofibration f'] [WeakEquivalence p] (hfac : f' ≫ p = f)
    {inl : A' ⟶ R} {inr : Y ⟶ R} (sq : IsPushout f' g inl inr) :
    IsHomotopyPushout f g q₁ q₂ ↔
      ∃ h : f ≫ q₁ = g ≫ q₂, WeakEquivalence (sq.desc (p ≫ q₁) q₂ (by rw [← assoc, hfac, h])) :=
  isHomotopyPushout_iff_oneLeg_of_aux hfac sq (isHomotopyPushout_of_isPushout_of_cofibration sq)

/-- In any model category `C`, every strict pushout square of cofibrant objects `(A, Y)` whose
left vertical leg `f : A ⟶ X` is a cofibration is unconditionally a homotopy pushout square. -/
theorem isHomotopyPushout_of_isPushout_of_cofibration_of_isCofibrant
    {A X Y Q : C} [IsCofibrant A] [IsCofibrant Y]
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} [Cofibration f]
    (sq : IsPushout f g q₁ q₂) : IsHomotopyPushout f g q₁ q₂ := by
  have : IsFibrant (Opposite.op Y) := (isFibrant_op_iff _).mpr inferInstance
  have : IsFibrant (Opposite.op A) := (isFibrant_op_iff _).mpr inferInstance
  rw [isHomotopyPushout_iff_isHomotopyPullback_op, isHomotopyPullback_flip_iff]
  exact isHomotopyPullback_of_isPullback_of_fibration_of_isFibrant sq.op

/-- In any model category `C`, when `A` and `Y` are cofibrant, one-leg cofibrant replacement
computes `IsHomotopyPushout` for any factorization `A —f'→ A' —p→ X` (`Cofibration f'`,
`WeakEquivalence p`, `f' ≫ p = f`) and pushout square `(f', g, inl, inr)`. -/
theorem isHomotopyPushout_iff_oneLeg_of_isCofibrant
    {A X Y Q A' R : C} [IsCofibrant A] [IsCofibrant Y]
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q}
    {f' : A ⟶ A'} {p : A' ⟶ X} [Cofibration f'] [WeakEquivalence p] (hfac : f' ≫ p = f)
    {inl : A' ⟶ R} {inr : Y ⟶ R} (sq : IsPushout f' g inl inr) :
    IsHomotopyPushout f g q₁ q₂ ↔
      ∃ h : f ≫ q₁ = g ≫ q₂, WeakEquivalence (sq.desc (p ≫ q₁) q₂ (by rw [← assoc, hfac, h])) :=
  isHomotopyPushout_iff_oneLeg_of_aux hfac sq
    (isHomotopyPushout_of_isPushout_of_cofibration_of_isCofibrant sq)

/-- **Pasting law for homotopy pushouts**: given two horizontally adjacent commutative squares
whose left-hand square `(f, g, q₁, q₂)` is a homotopy pushout, the outer rectangle is a homotopy
pushout if and only if the right-hand square `(q₂, k, r₁, r₂)` is a homotopy pushout. -/
theorem isHomotopyPushout_pasting_right
    {A Y W X Q R : C} {f : A ⟶ X} {g : A ⟶ Y} {k : Y ⟶ W}
    {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} {r₁ : Q ⟶ R} {r₂ : W ⟶ R}
    (hR : q₂ ≫ r₁ = k ≫ r₂) (hL : IsHomotopyPushout f g q₁ q₂) :
    IsHomotopyPushout f (g ≫ k) (q₁ ≫ r₁) r₂ ↔ IsHomotopyPushout q₂ k r₁ r₂ := by
  rw [isHomotopyPushout_iff_isHomotopyPullback_op, isHomotopyPushout_iff_isHomotopyPullback_op,
    isHomotopyPullback_flip_iff (q₁ ≫ r₁).op r₂.op, isHomotopyPullback_flip_iff r₁.op r₂.op]
  have hL' : IsHomotopyPullback q₂.op q₁.op g.op f.op :=
    ((isHomotopyPushout_iff_isHomotopyPullback_op f g q₁ q₂).mp hL).flip
  have hP := isHomotopyPullback_pasting_left
    (by simpa using congrArg Quiver.Hom.op hR.symm : r₂.op ≫ k.op = r₁.op ≫ q₂.op) hL'
  simpa only [← op_comp] using hP

end HomotopyPushout

/-! ### Part 3: Preservation by Quillen Functors -/

section QuillenPreservation

/-- **Right Quillen preservation**: a right Quillen functor `G : D ⥤ C` that preserves pullbacks
and terminal objects preserves homotopy pullback squares whose vertices are fibrant in `D`. -/
theorem IsRightQuillen.preserves_isHomotopyPullback
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D]
    {C : Type u₂} [Category.{v₂} C] [ModelCategory C]
    (G : D ⥤ C) [G.IsRightQuillen]
    [PreservesLimitsOfShape WalkingCospan G] [PreservesLimit (Functor.empty.{0} D) G]
    {P X Y Z : D} [IsFibrant P] [IsFibrant X] [IsFibrant Y] [IsFibrant Z]
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsHomotopyPullback p₁ p₂ f g) :
    IsHomotopyPullback (G.map p₁) (G.map p₂) (G.map f) (G.map g) := by
  let d := HomotopyPullbackSquare.ofFactorization f g
  have : WeakEquivalence (d.lift p₁ p₂ h.w) := h.weakEquivalence_lift d
  have hL : WeakEquivalence (G.map d.mapLeft) :=
    Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant G d.mapLeft
  have hB : WeakEquivalence (G.map d.mapBase) :=
    Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant G d.mapBase
  have hR : WeakEquivalence (G.map d.mapRight) :=
    Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant G d.mapRight
  have hW : WeakEquivalence (G.map (d.lift p₁ p₂ h.w)) :=
    Functor.IsRightQuillen.map_weakEquivalence_of_isFibrant G (d.lift p₁ p₂ h.w)
  have : IsFibrant (G.obj d.baseObj) := Functor.IsRightQuillen.isFibrant_obj G
  let dG : HomotopyPullbackSquare (G.map f) (G.map g) :=
    { leftObj := G.obj d.leftObj, baseObj := G.obj d.baseObj, rightObj := G.obj d.rightObj
      left := G.map d.left, right := G.map d.right
      mapLeft := G.map d.mapLeft, mapBase := G.map d.mapBase, mapRight := G.map d.mapRight
      weakEquivalence_mapLeft := hL, weakEquivalence_mapBase := hB
      weakEquivalence_mapRight := hR, isFibrant_baseObj := inferInstance
      fibration_left := inferInstance, fibration_right := inferInstance
      fac_left := by rw [← G.map_comp, ← G.map_comp, d.fac_left]
      fac_right := by rw [← G.map_comp, ← G.map_comp, d.fac_right]
      apex := G.obj d.apex, fst := G.map d.fst, snd := G.map d.snd
      isPullback := d.isPullback.map G }
  have hG : G.map p₁ ≫ G.map f = G.map p₂ ≫ G.map g := by rw [← G.map_comp, ← G.map_comp, h.w]
  have hlift : dG.lift (G.map p₁) (G.map p₂) hG = G.map (d.lift p₁ p₂ h.w) := dG.isPullback.hom_ext
    (by rw [dG.lift_fst, ← G.map_comp, ← d.lift_fst p₁ p₂ h.w, G.map_comp])
    (by rw [dG.lift_snd, ← G.map_comp, ← d.lift_snd p₁ p₂ h.w, G.map_comp])
  rw [isHomotopyPullback_iff]; exact ⟨hG, dG, by rw [hlift]; exact hW⟩

/-- **Left Quillen preservation**: a left Quillen functor `F : C ⥤ D` that preserves pushouts and
initial objects preserves homotopy pushout squares whose vertices are cofibrant in `C`. -/
theorem IsLeftQuillen.preserves_isHomotopyPushout
    {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
    {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
    (F : C ⥤ D) [F.IsLeftQuillen]
    [PreservesColimitsOfShape WalkingSpan F] [PreservesColimit (Functor.empty.{0} C) F]
    {A X Y Q : C} [IsCofibrant A] [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Q]
    {f : A ⟶ X} {g : A ⟶ Y} {q₁ : X ⟶ Q} {q₂ : Y ⟶ Q} (h : IsHomotopyPushout f g q₁ q₂) :
    IsHomotopyPushout (F.map f) (F.map g) (F.map q₁) (F.map q₂) := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ F :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm F
  have : PreservesLimitsOfShape WalkingCospan F.op := preservesLimitsOfShape_op WalkingCospan F
  have : PreservesLimit (Functor.empty.{0} Cᵒᵖ) F.op := by
    let e : (Discrete.opposite PEmpty.{1}).functor ⋙ Functor.empty.{0} C ≅
        (Functor.empty.{0} Cᵒᵖ).leftOp :=
      NatIso.ofComponents (fun x ↦ x.unop.as.elim) (fun {x} _ ↦ x.unop.as.elim)
    have : PreservesColimit ((Discrete.opposite PEmpty.{1}).functor ⋙ Functor.empty.{0} C) F :=
      preservesColimit_of_iso_diagram F (Iso.refl _)
    have : PreservesColimit (Functor.empty.{0} Cᵒᵖ).leftOp F := preservesColimit_of_iso_diagram F e
    exact preservesLimit_op _ F
  have : IsFibrant (Opposite.op A) := (isFibrant_op_iff _).mpr inferInstance
  have : IsFibrant (Opposite.op X) := (isFibrant_op_iff _).mpr inferInstance
  have : IsFibrant (Opposite.op Y) := (isFibrant_op_iff _).mpr inferInstance
  have : IsFibrant (Opposite.op Q) := (isFibrant_op_iff _).mpr inferInstance
  rw [isHomotopyPushout_iff_isHomotopyPullback_op]
  exact IsRightQuillen.preserves_isHomotopyPullback F.op
    ((isHomotopyPushout_iff_isHomotopyPullback_op f g q₁ q₂).mp h)

end QuillenPreservation

/-! ### Part 4: Non-degenerate Concrete Example -/

section Examples

private def prodHom {a₁ b₁ a₂ b₂ : Bool} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    DiscreteHomotopy.of (a₁, b₁) ⟶ DiscreteHomotopy.of (a₂, b₂) :=
  DiscreteHomotopy.homMk ((homOfLE h₁, homOfLE h₂) : (a₁, b₁) ⟶ (a₂, b₂))

private lemma discreteBoolProd_not_weq {a₁ b₁ a₂ b₂ : Bool} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : ¬ WeakEquivalence (prodHom h₁ h₂) := by
  rw [DiscreteHomotopy.weakEquivalence_iff']; intro hIso
  let invM := DiscreteHomotopy.homToBase (inv (prodHom h₁ h₂))
  exact hne (Prod.ext (le_antisymm h₁ (leOfHom invM.1)) (le_antisymm h₂ (leOfHom invM.2)))

private lemma discreteBoolProd_ext {X Y : DiscreteHomotopy (Bool × Bool)} (u v : X ⟶ Y) : u = v :=
  Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

-- Concrete non-degenerate example on `DiscreteHomotopy (Bool × Bool)`.
example :
    ∃ (P X Y Z : DiscreteHomotopy (Bool × Bool)) (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      P ≠ X ∧ P ≠ Y ∧ P ≠ Z ∧ X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      ¬ WeakEquivalence p₁ ∧ ¬ WeakEquivalence p₂ ∧ ¬ WeakEquivalence f ∧ ¬ WeakEquivalence g ∧
      IsHomotopyPullback p₁ p₂ f g ∧ ¬ IsHomotopyPullback (p₁ ≫ f) (p₂ ≫ g) (𝟙 Z) (𝟙 Z) := by
  let P := DiscreteHomotopy.of (false, false); let X := DiscreteHomotopy.of (true, false)
  let Y := DiscreteHomotopy.of (false, true); let Z := DiscreteHomotopy.of (true, true)
  let p₁ : P ⟶ X := prodHom (by decide) (by decide)
  let p₂ : P ⟶ Y := prodHom (by decide) (by decide)
  let f : X ⟶ Z := prodHom (by decide) (by decide); let g : Y ⟶ Z := prodHom (by decide) (by decide)
  have hne : ∀ {a b : Bool × Bool}, a ≠ b → DiscreteHomotopy.of a ≠ DiscreteHomotopy.of b :=
    fun h heq ↦ h (congrArg DiscreteHomotopy.toBase heq)
  have hsq : IsPullback p₁ p₂ f g := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk p₁ p₂ (discreteBoolProd_ext _ _)) fun s ↦ ?_)
    rcases hpt : DiscreteHomotopy.toBase s.pt with ⟨a, b⟩
    have hb : b ≤ false := by
      have m := DiscreteHomotopy.homToBase s.fst; rw [hpt] at m; exact leOfHom m.2
    have ha : a ≤ false := by
      have m := DiscreteHomotopy.homToBase s.snd; rw [hpt] at m; exact leOfHom m.1
    exact ⟨by rw [← DiscreteHomotopy.of_toBase s.pt, hpt]; exact prodHom ha hb,
      discreteBoolProd_ext _ _, discreteBoolProd_ext _ _, fun _ _ ↦ discreteBoolProd_ext _ _⟩
  have hnotHPB : ¬ IsHomotopyPullback (p₁ ≫ f) (p₂ ≫ g) (𝟙 Z) (𝟙 Z) := by
    intro h
    let dId := HomotopyPullbackSquare.ofReedyFibrant (IsPullback.of_id_fst (f := 𝟙 Z))
    have hweq := h.weakEquivalence_lift dId
    have hlift : dId.lift (p₁ ≫ f) (p₂ ≫ g) h.w =
        prodHom (a₁ := false) (b₁ := false) (a₂ := true) (b₂ := true) (by decide) (by decide) :=
      discreteBoolProd_ext _ _
    exact discreteBoolProd_not_weq (a₁ := false) (b₁ := false) (a₂ := true) (b₂ := true)
      (by decide) (by decide) (by decide) (hlift ▸ hweq)
  have nw := fun {a b c d : Bool} h1 h2 hn ↦ discreteBoolProd_not_weq (a₁ := a) (b₁ := b)
    (a₂ := c) (b₂ := d) h1 h2 hn
  exact ⟨P, X, Y, Z, p₁, p₂, f, g, hne (by decide), hne (by decide), hne (by decide),
    hne (by decide), hne (by decide), hne (by decide), nw (by decide) (by decide) (by decide),
    nw (by decide) (by decide) (by decide), nw (by decide) (by decide) (by decide),
    nw (by decide) (by decide) (by decide), isHomotopyPullback_of_isPullback_of_reedyFibrant hsq,
    hnotHPB⟩

end Examples

end PaperLib.AlgebraicTopology.ModelCategory
