/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Condensed.Explicit
public import Mathlib.Condensed.TopCatAdjunction

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.Coherent.SheafComparison
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Condensed.Equivalence
import Mathlib.Condensed.Functors
import Mathlib.Condensed.TopComparison
import Mathlib.Topology.Category.CompHaus.Projective
import Mathlib.Topology.Category.Profinite.EffectiveEpi
import Mathlib.Topology.Category.Profinite.Limits
import Mathlib.Topology.Category.Profinite.Projective
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Sequences

/-!
# Pyknotic Sheaves on `κ`-Small Profinite Sets and Extremally Disconnected Comparison

Foundational sheaf theory for `κ`-small pyknotic objects (`Profinite.{u}` and `Stonean.{u}`,
cutoff universe `u`) and comparison with extensive sheaves on `Stonean.{u}` and condensed
objects on `CompHaus.{u}`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.PyknoticSixFunctors.PyknoticPresheaf`,
  `PaperLib.Condensed.PyknoticSixFunctors.PyknoticObject`,
  `PaperLib.Condensed.PyknoticSixFunctors.PyknoticSet`,
  `PaperLib.Condensed.PyknoticSixFunctors.IsPyknoticSheaf`: `u`-small pyknotic presheaves and
  coherent sheaves on `Profinite.{u}`.
* `PaperLib.Condensed.PyknoticSixFunctors.yonedaCompactHausdorff`,
  `PaperLib.Condensed.PyknoticSixFunctors.yonedaTop`,
  `PaperLib.Condensed.PyknoticSixFunctors.yonedaTopCompactlyGenerated`,
  `PaperLib.Condensed.PyknoticSixFunctors.discreteTopToPyknoticSet`,
  `PaperLib.Condensed.PyknoticSixFunctors.sequentialTopToPyknoticSet`: topological Yoneda
  embeddings into `PyknoticSet`.
* `PaperLib.Condensed.PyknoticSixFunctors.gleasonCover`,
  `PaperLib.Condensed.PyknoticSixFunctors.gleasonCoverHom`,
  `PaperLib.Condensed.PyknoticSixFunctors.pyknoticObjectEquivExtensiveStonean`,
  `PaperLib.Condensed.PyknoticSixFunctors.pyknoticObjectEquivCondensed`: projective Gleason covers
  and site-comparison equivalences.
* `PaperLib.Condensed.PyknoticSixFunctors.pyknoticBool`,
  `PaperLib.Condensed.PyknoticSixFunctors.pyknoticEmptyNotSheafPresheaf`,
  `PaperLib.Condensed.PyknoticSixFunctors.pyknoticSeqContinuousBoolPresheaf`: non-degenerate and
  sharpness presheaf witnesses.

## Main results

* `PaperLib.Condensed.PyknoticSixFunctors.pyknoticSheaf_iff_finiteCoprod_surjDescent`,
  `PaperLib.Condensed.PyknoticSixFunctors.isPyknoticSheaf_type_iff_explicit`: two-axiom and
  explicit elementwise characterizations of pyknotic sheaves.
* `PaperLib.Condensed.PyknoticSixFunctors.yonedaCompactHausdorff_isPyknoticSheaf`: Yoneda sheaf
  property for compact Hausdorff spaces.
* `PaperLib.Condensed.PyknoticSixFunctors.isStoneanPyknoticSheaf_iff_preservesFiniteProducts`,
  `PaperLib.Condensed.PyknoticSixFunctors.stoneanExtensiveSheaf_iff_preservesFiniteProducts`,
  `PaperLib.Condensed.PyknoticSixFunctors.stoneanCoherentSheaf_iff_extensiveSheaf`: coherent and
  extensive sheaf equivalences on `Stonean.{u}`.
* `PaperLib.Condensed.PyknoticSixFunctors.pyknoticSheaf_gleasonCover_equalizer`,
  `PaperLib.Condensed.PyknoticSixFunctors.pyknoticHom_ext_iff_stonean`: Gleason-cover equalizer
  descent and `Stonean` morphism extensionality.

## References

* [P. Scholze, *Lectures on Condensed Mathematics*][scholze2019condensed] (2019), Lecture 1.
* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Springer,
  Exposés II--III, doi:10.1007/bfb0081551.
* C. Barwick and P. Haine, *Pyknotic objects, I. Basic notions* (2019), arXiv:1904.09966.
-/

public section

universe u v w

open CategoryTheory Limits Opposite

namespace PaperLib.Condensed.PyknoticSixFunctors

/-! ### 1. Pyknotic Presheaves and Sheaves on `κ`-Small Profinite Sets -/

/-- A pyknotic presheaf with values in `A` (at Grothendieck cutoff universe `u`). -/
abbrev PyknoticPresheaf (A : Type w) [Category.{v} A] := Profinite.{u}ᵒᵖ ⥤ A

/-- A pyknotic presheaf of sets (landing in `Type (u + 1)`). -/
abbrev PyknoticSetPresheaf := PyknoticPresheaf.{u} (Type (u + 1))

/-- A pyknotic object in `A` is a sheaf on `Profinite.{u}` for the coherent topology. -/
abbrev PyknoticObject (A : Type w) [Category.{v} A] := Sheaf (coherentTopology Profinite.{u}) A

/-- A pyknotic set is a `Type (u + 1)`-valued coherent sheaf on `Profinite.{u}`. -/
abbrev PyknoticSet := PyknoticObject.{u} (Type (u + 1))

/-- Predicate asserting that a pyknotic presheaf is a sheaf for `coherentTopology Profinite.{u}`.
-/
abbrev IsPyknoticSheaf {A : Type w} [Category.{v} A] (F : PyknoticPresheaf.{u} A) : Prop :=
  Presheaf.IsSheaf (coherentTopology Profinite.{u}) F

/-- Definitional equality for `IsPyknoticSheaf`. -/
theorem isPyknoticSheaf_def {A : Type w} [Category.{v} A] :
    @IsPyknoticSheaf.{u, v, w} A _ = Presheaf.IsSheaf (coherentTopology Profinite.{u}) := rfl

/-- Characterization of `IsPyknoticSheaf` in terms of `Presheaf.IsSheaf`. -/
theorem isPyknoticSheaf_iff {A : Type w} [Category.{v} A] (F : PyknoticPresheaf.{u} A) :
    IsPyknoticSheaf F ↔ Presheaf.IsSheaf (coherentTopology Profinite.{u}) F := Iff.rfl

/-- Being a pyknotic sheaf is invariant under natural isomorphism of presheaves. -/
theorem isPyknoticSheaf_of_natIso {A : Type w} [Category.{v} A]
    {F G : PyknoticPresheaf.{u} A} (e : F ≅ G) (hF : IsPyknoticSheaf F) : IsPyknoticSheaf G :=
  (Presheaf.isSheaf_of_iso_iff e).mp hF

/-- Two naturally isomorphic pyknotic presheaves are simultaneously pyknotic sheaves. -/
theorem isPyknoticSheaf_iff_of_natIso {A : Type w} [Category.{v} A]
    {F G : PyknoticPresheaf.{u} A} (e : F ≅ G) : IsPyknoticSheaf F ↔ IsPyknoticSheaf G :=
  Presheaf.isSheaf_of_iso_iff e

/-- Construct a pyknotic object from a pyknotic presheaf and a proof of `IsPyknoticSheaf`. -/
abbrev pyknoticObjectMk {A : Type w} [Category.{v} A]
    (F : PyknoticPresheaf.{u} A) (hF : IsPyknoticSheaf F) : PyknoticObject.{u} A := ⟨F, hF⟩

/-- The underlying presheaf of a pyknotic object satisfies `IsPyknoticSheaf`. -/
theorem pyknoticObject_isPyknoticSheaf {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) : IsPyknoticSheaf X.obj := X.property

/-- Sections of a pyknotic object `X` over a `κ`-small profinite set `S`. -/
abbrev pyknoticSection {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) (S : Profinite.{u}) : A := X.obj.obj ⟨S⟩

/-- Unfolding lemma for `pyknoticSection`. -/
theorem pyknoticSection_apply {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) (S : Profinite.{u}) : pyknoticSection X S = X.obj.obj ⟨S⟩ := rfl

/-- Restriction morphism on sections induced by `f : S ⟶ T` in `Profinite.{u}`. -/
abbrev pyknoticMap {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) {S T : Profinite.{u}} (f : S ⟶ T) :
    pyknoticSection X T ⟶ pyknoticSection X S := X.obj.map f.op

/-- Unfolding lemma for `pyknoticMap`. -/
theorem pyknoticMap_apply {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) {S T : Profinite.{u}} (f : S ⟶ T) :
    pyknoticMap X f = X.obj.map f.op := rfl

/-- Component on `S`-sections of a morphism `φ : X ⟶ Y` of pyknotic objects. -/
abbrev pyknoticHomApp {A : Type w} [Category.{v} A]
    {X Y : PyknoticObject.{u} A} (φ : X ⟶ Y) (S : Profinite.{u}) :
    pyknoticSection X S ⟶ pyknoticSection Y S := φ.hom.app ⟨S⟩

/-- Unfolding lemma for `pyknoticHomApp`. -/
theorem pyknoticHomApp_apply {A : Type w} [Category.{v} A]
    {X Y : PyknoticObject.{u} A} (φ : X ⟶ Y) (S : Profinite.{u}) :
    pyknoticHomApp φ S = φ.hom.app ⟨S⟩ := rfl

/-- Identity morphism acts as identity on `S`-sections. -/
@[simp] theorem pyknoticHomApp_id {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) (S : Profinite.{u}) :
    pyknoticHomApp (𝟙 X) S = 𝟙 (pyknoticSection X S) := rfl

/-- Composition of morphisms of pyknotic objects acts by composition on `S`-sections. -/
@[simp] theorem pyknoticHomApp_comp {A : Type w} [Category.{v} A]
    {X Y Z : PyknoticObject.{u} A} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (S : Profinite.{u}) :
    pyknoticHomApp (φ ≫ ψ) S = pyknoticHomApp φ S ≫ pyknoticHomApp ψ S := rfl

/-- Naturality of a morphism of pyknotic objects with respect to profinite maps. -/
theorem pyknoticHomApp_naturality {A : Type w} [Category.{v} A]
    {X Y : PyknoticObject.{u} A} (φ : X ⟶ Y) {S T : Profinite.{u}} (f : S ⟶ T) :
    pyknoticMap X f ≫ pyknoticHomApp φ S = pyknoticHomApp φ T ≫ pyknoticMap Y f :=
  φ.hom.naturality f.op

/-- Extensionality for morphisms of pyknotic objects on `Profinite.{u}ᵒᵖ`. -/
theorem pyknoticObject_hom_ext {A : Type w} [Category.{v} A]
    {X Y : PyknoticObject.{u} A} (f g : X ⟶ Y)
    (h : ∀ S : Profinite.{u}ᵒᵖ, f.hom.app S = g.hom.app S) : f = g := by
  ext1; ext S; exact h S

/-- Sectionwise extensionality for morphisms of pyknotic objects over `Profinite.{u}`. -/
theorem pyknoticObject_hom_ext' {A : Type w} [Category.{v} A]
    {X Y : PyknoticObject.{u} A} (f g : X ⟶ Y)
    (h : ∀ S : Profinite.{u}, pyknoticHomApp f S = pyknoticHomApp g S) : f = g :=
  pyknoticObject_hom_ext f g fun ⟨S⟩ ↦ h S

/-! ### 2. Two-Axiom Sheaf Criterion -/

/-- Two-axiom characterization of pyknotic sheaves: `F : Profinite.{u}ᵒᵖ ⥤ A` is a pyknotic
sheaf iff `F` preserves finite products and satisfies `regularTopology.EqualizerCondition`. -/
theorem pyknoticSheaf_iff_finiteCoprod_surjDescent
    {A : Type w} [Category.{v} A] (F : PyknoticPresheaf.{u} A) :
    IsPyknoticSheaf F ↔
      Nonempty (PreservesFiniteProducts F) ∧ regularTopology.EqualizerCondition F := by
  rw [isPyknoticSheaf_iff, Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁⟩, h₂⟩, fun ⟨⟨h₁⟩, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Construct a pyknotic object from a finite-product-preserving presheaf satisfying the regular
equalizer condition. -/
noncomputable def pyknoticObjectOfTwoAxioms {A : Type w} [Category.{v} A]
    (F : PyknoticPresheaf.{u} A) [PreservesFiniteProducts F]
    (hF : regularTopology.EqualizerCondition F) : PyknoticObject.{u} A :=
  pyknoticObjectMk F ((pyknoticSheaf_iff_finiteCoprod_surjDescent F).mpr ⟨⟨inferInstance⟩, hF⟩)

/-- A pyknotic object preserves finite products. -/
theorem pyknoticObject_preservesFiniteProducts {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) : PreservesFiniteProducts X.obj :=
  ((pyknoticSheaf_iff_finiteCoprod_surjDescent X.obj).mp X.property).1.some

/-- A pyknotic object satisfies the regular equalizer condition. -/
theorem pyknoticObject_equalizerCondition {A : Type w} [Category.{v} A]
    (X : PyknoticObject.{u} A) : regularTopology.EqualizerCondition X.obj :=
  ((pyknoticSheaf_iff_finiteCoprod_surjDescent X.obj).mp X.property).2

/-- Canonical comparison map `F(S ⨿ T) → F(S) × F(T)` for a `Type (u + 1)`-valued presheaf. -/
noncomputable abbrev pyknoticBinaryProdComparison (F : PyknoticSetPresheaf.{u})
    (S T : Profinite.{u}) : F.obj ⟨S ⨿ T⟩ → F.obj ⟨S⟩ × F.obj ⟨T⟩ :=
  fun x ↦ (F.map coprod.inl.op x, F.map coprod.inr.op x)

/-- Evaluation of `pyknoticBinaryProdComparison`. -/
theorem pyknoticBinaryProdComparison_apply (F : PyknoticSetPresheaf.{u})
    (S T : Profinite.{u}) (x : F.obj ⟨S ⨿ T⟩) :
    pyknoticBinaryProdComparison F S T x = (F.map coprod.inl.op x, F.map coprod.inr.op x) := rfl

private def profiniteIsInitialPEmpty : IsInitial (Profinite.of.{u} PEmpty.{u + 1}) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ CompHausLike.ofHom _ ⟨PEmpty.elim, continuous_of_discreteTopology⟩)
    (fun _ f ↦ by ext x; exact x.elim)

private lemma type_isTerminal_iff_nonempty_subsingleton (X : Type (u + 1)) :
    Nonempty (IsTerminal X) ↔ Nonempty X ∧ Subsingleton X :=
  ⟨fun ⟨h⟩ ↦ let u := (Types.isTerminalEquivUnique X) h
      ⟨⟨u.default⟩, ⟨fun a b ↦ (u.uniq a).trans (u.uniq b).symm⟩⟩,
   fun ⟨⟨x⟩, _⟩ ↦ ⟨(Types.isTerminalEquivUnique X).symm ⟨⟨x⟩, fun y ↦ Subsingleton.elim y x⟩⟩⟩

private lemma preservesEmpty_of_singleton (F : PyknoticSetPresheaf.{u})
    (h0 : Nonempty (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) ∧
      Subsingleton (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩)) :
    PreservesLimitsOfShape (Discrete.{0} PEmpty.{1}) F := by
  obtain ⟨hTerm⟩ := (type_isTerminal_iff_nonempty_subsingleton _).mpr h0
  have _ : PreservesLimit (Functor.empty.{0} Profinite.{u}ᵒᵖ) F :=
    preservesLimit_of_preserves_limit_cone profiniteIsInitialPEmpty.{u}.op
      ((isLimitMapConeEmptyConeEquiv F (op (Profinite.of.{u} PEmpty.{u + 1}))).symm hTerm)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal F

private noncomputable def profiniteOpBinaryFan (S T : Profinite.{u}) : BinaryFan (op S) (op T) :=
  BinaryFan.mk (coprod.inl : S ⟶ S ⨿ T).op (coprod.inr : T ⟶ S ⨿ T).op

private noncomputable def profiniteOpBinaryFanIsLimit (S T : Profinite.{u}) :
    IsLimit (profiniteOpBinaryFan S T) :=
  IsLimit.mk
    (fun c ↦ ((coprodIsCoprod S T).desc
      (BinaryCofan.mk (BinaryFan.fst c).unop (BinaryFan.snd c).unop)).op)
    (fun c ⟨j⟩ ↦ match j with
      | WalkingPair.left => Quiver.Hom.unop_inj ((coprodIsCoprod S T).fac
          (BinaryCofan.mk (BinaryFan.fst c).unop (BinaryFan.snd c).unop) ⟨WalkingPair.left⟩)
      | WalkingPair.right => Quiver.Hom.unop_inj ((coprodIsCoprod S T).fac
          (BinaryCofan.mk (BinaryFan.fst c).unop (BinaryFan.snd c).unop) ⟨WalkingPair.right⟩))
    (fun c m hm ↦ by
      apply Quiver.Hom.unop_inj; apply (coprodIsCoprod S T).hom_ext
      let cc := BinaryCofan.mk (BinaryFan.fst c).unop (BinaryFan.snd c).unop
      rintro ⟨_ | _⟩
      · exact (Quiver.Hom.op_inj (hm ⟨WalkingPair.left⟩)).trans
          ((coprodIsCoprod S T).fac cc ⟨WalkingPair.left⟩).symm
      · exact (Quiver.Hom.op_inj (hm ⟨WalkingPair.right⟩)).trans
          ((coprodIsCoprod S T).fac cc ⟨WalkingPair.right⟩).symm)

private lemma preservesBinaryProducts_of_bijective (F : PyknoticSetPresheaf.{u})
    (h2 : ∀ S T : Profinite.{u}, Function.Bijective (pyknoticBinaryProdComparison F S T)) :
    PreservesLimitsOfShape (Discrete WalkingPair) F := by
  refine ⟨fun {K} ↦ ?_⟩
  let S := (K.obj ⟨WalkingPair.left⟩).unop; let T := (K.obj ⟨WalkingPair.right⟩).unop
  let inv := Function.surjInv (h2 S T).2; have hR := Function.rightInverse_surjInv (h2 S T).2
  have hLim : IsLimit (BinaryFan.mk (F.map (coprod.inl : S ⟶ S ⨿ T).op)
      (F.map (coprod.inr : T ⟶ S ⨿ T).op)) :=
    BinaryFan.IsLimit.mk _ (fun fst snd ↦ ↾fun x ↦ inv (fst x, snd x))
      (fun fst snd ↦ by ext x; exact congr_arg Prod.fst (hR (fst x, snd x)))
      (fun fst snd ↦ by ext x; exact congr_arg Prod.snd (hR (fst x, snd x)))
      (fun fst snd m hm1 hm2 ↦ by
        ext x; apply (h2 S T).1; ext
        · exact (ConcreteCategory.congr_hom hm1 x).trans
            (congr_arg Prod.fst (hR (fst x, snd x))).symm
        · exact (ConcreteCategory.congr_hom hm2 x).trans
            (congr_arg Prod.snd (hR (fst x, snd x))).symm)
  have hPres : PreservesLimit (pair (op S) (op T)) F :=
    preservesLimit_of_preserves_limit_cone (profiniteOpBinaryFanIsLimit S T)
      ((isLimitMapConeBinaryFanEquiv F _ _).symm hLim)
  let e : pair (op S) (op T) ≅ K := by
    refine NatIso.ofComponents (fun ⟨j⟩ ↦ match j with
      | WalkingPair.left => Iso.refl _ | WalkingPair.right => Iso.refl _) ?_
    rintro ⟨j₁⟩ ⟨j₂⟩ ⟨f⟩; cases j₁ <;> cases j₂ <;> cases f <;> simp [S, T]
  exact preservesLimit_of_iso_diagram F e

/-- Elementwise characterization of finite product preservation for `Type (u + 1)`-valued
pyknotic presheaves: empty space goes to a singleton and `S ⨿ T` goes to `F(S) × F(T)`. -/
theorem pyknoticPreservesFiniteProducts_iff_explicit (F : PyknoticSetPresheaf.{u}) :
    Nonempty (PreservesFiniteProducts F) ↔
      (Nonempty (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) ∧
        Subsingleton (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩)) ∧
      (∀ S T : Profinite.{u}, Function.Bijective (pyknoticBinaryProdComparison F S T)) := by
  constructor
  · rintro ⟨hF⟩
    refine ⟨(type_isTerminal_iff_nonempty_subsingleton _).mp
      ⟨profiniteIsInitialPEmpty.{u}.op.isTerminalObj F _⟩, fun S T ↦ ?_⟩
    have hCone := isLimitMapConeBinaryFanEquiv F _ _
      (isLimitOfPreserves F (profiniteOpBinaryFanIsLimit S T))
    let pt := fun y : F.obj ⟨S⟩ ↦ (↾fun _ : PUnit.{u + 2} ↦ y)
    let pt' := fun y : F.obj ⟨T⟩ ↦ (↾fun _ : PUnit.{u + 2} ↦ y)
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p ↦ (BinaryFan.IsLimit.lift' hCone (pt p.1) (pt' p.2)).1 PUnit.unit, fun x ↦ ?_,
       fun ⟨a, b⟩ ↦ Prod.ext
         (ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift' hCone (pt a) (pt' b)).2.1 PUnit.unit)
         (ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift' hCone (pt a) (pt' b)).2.2 PUnit.unit)⟩
    have huniq : (↾fun _ : PUnit.{u + 2} ↦
        (BinaryFan.IsLimit.lift' hCone (pt (F.map coprod.inl.op x))
          (pt' (F.map coprod.inr.op x))).1 PUnit.unit) = (↾fun _ : PUnit.{u + 2} ↦ x) := by
      apply BinaryFan.IsLimit.hom_ext hCone <;> ext ⟨⟩
      · exact ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift' hCone
          (pt (F.map coprod.inl.op x)) (pt' (F.map coprod.inr.op x))).2.1 PUnit.unit
      · exact ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift' hCone
          (pt (F.map coprod.inl.op x)) (pt' (F.map coprod.inr.op x))).2.2 PUnit.unit
    exact ConcreteCategory.congr_hom huniq PUnit.unit
  · rintro ⟨h0, h2⟩
    have hEmpty := preservesEmpty_of_singleton F h0
    have hPair := preservesBinaryProducts_of_bijective F h2
    have instCop : HasFiniteCoproducts Profinite.{u} :=
      @CompHausLike.instHasFiniteCoproductsOfHasExplicitFiniteCoproducts.{u, 0}
        (fun X ↦ TotallyDisconnectedSpace X)
        Profinite.instHasExplicitFiniteCoproductsTotallyDisconnectedSpaceCarrier.{0, u}
    exact ⟨@Limits.PreservesFiniteProducts.of_preserves_binary_and_terminal
      _ _ _ _ F hPair hEmpty (@Limits.hasFiniteProducts_opposite Profinite.{u} _ instCop)⟩

/-- Elementwise characterization of `regularTopology.EqualizerCondition` for `Type (u + 1)`
presheaves in terms of continuous surjections `π : S' ⟶ S`. -/
theorem pyknoticEqualizerCondition_iff_surjDescent (F : PyknoticSetPresheaf.{u}) :
    regularTopology.EqualizerCondition F ↔
      ∀ ⦃S' S : Profinite.{u}⦄ (π : S' ⟶ S), Function.Surjective π →
        Function.Bijective (regularTopology.mapToEqualizer F π
          (pullback.fst π π) (pullback.snd π π) pullback.condition) := by
  refine ⟨fun hF S' S π hπ ↦ ?_, fun hF ↦ ?_⟩
  · have _ : EffectiveEpi π := ((Profinite.effectiveEpi_tfae π).out 1 3).mpr hπ
    exact hF.bijective_mapToEqualizer_pullback π
  · apply regularTopology.EqualizerCondition.mk; intro S' S π hEpi _
    exact hF π (((Profinite.effectiveEpi_tfae π).out 1 3).mp hEpi)

/-- Explicit elementwise two-axiom characterization of `IsPyknoticSheaf` for `Type (u + 1)`
presheaves on `Profinite.{u}`. -/
theorem isPyknoticSheaf_type_iff_explicit (F : PyknoticSetPresheaf.{u}) :
    IsPyknoticSheaf F ↔
      ((Nonempty (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) ∧
          Subsingleton (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩)) ∧
        (∀ S T : Profinite.{u}, Function.Bijective (pyknoticBinaryProdComparison F S T))) ∧
      (∀ ⦃S' S : Profinite.{u}⦄ (π : S' ⟶ S), Function.Surjective π →
        Function.Bijective (regularTopology.mapToEqualizer F π
          (pullback.fst π π) (pullback.snd π π) pullback.condition)) := by
  rw [pyknoticSheaf_iff_finiteCoprod_surjDescent, pyknoticPreservesFiniteProducts_iff_explicit,
    pyknoticEqualizerCondition_iff_surjDescent]

/-- Construct a `PyknoticSet` from explicit elementwise verification of empty-space singleton,
binary coproduct-to-product bijectivity, and surjective equalizer descent. -/
noncomputable def pyknoticSetOfTwoAxioms (F : PyknoticSetPresheaf.{u})
    (h0 : Nonempty (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) ∧
      Subsingleton (F.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩))
    (h2 : ∀ S T : Profinite.{u}, Function.Bijective (pyknoticBinaryProdComparison F S T))
    (hEq : ∀ ⦃S' S : Profinite.{u}⦄ (π : S' ⟶ S), Function.Surjective π →
      Function.Bijective (regularTopology.mapToEqualizer F π
        (pullback.fst π π) (pullback.snd π π) pullback.condition)) : PyknoticSet.{u} :=
  pyknoticObjectMk F ((isPyknoticSheaf_type_iff_explicit F).mpr ⟨⟨h0, h2⟩, hEq⟩)

/-- A pyknotic set evaluates to a singleton on the empty profinite space. -/
theorem pyknoticSet_empty_nonempty_subsingleton (X : PyknoticSet.{u}) :
    Nonempty (X.obj.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) ∧
      Subsingleton (X.obj.obj ⟨Profinite.of.{u} PEmpty.{u + 1}⟩) :=
  ((isPyknoticSheaf_type_iff_explicit X.obj).mp X.property).1.1

/-- A pyknotic set sends binary coproducts of profinite sets to binary products. -/
theorem pyknoticSet_binaryCoprod_bijective (X : PyknoticSet.{u}) (S T : Profinite.{u}) :
    Function.Bijective (pyknoticBinaryProdComparison X.obj S T) :=
  ((isPyknoticSheaf_type_iff_explicit X.obj).mp X.property).1.2 S T

/-- A pyknotic set satisfies the equalizer descent condition for every continuous surjection. -/
theorem pyknoticSet_surjDescent_bijective (X : PyknoticSet.{u})
    {S' S : Profinite.{u}} (π : S' ⟶ S) (hπ : Function.Surjective π) :
    Function.Bijective (regularTopology.mapToEqualizer X.obj π
      (pullback.fst π π) (pullback.snd π π) pullback.condition) :=
  ((isPyknoticSheaf_type_iff_explicit X.obj).mp X.property).2 π hπ

/-! ### 3. Yoneda Embeddings of Compact Hausdorff, Discrete, and Sequential Spaces -/

/-- The Yoneda presheaf on `Profinite.{u}` associated to `X : CompHaus.{u}`. -/
abbrev yonedaCompactHausdorffPresheaf (X : CompHaus.{u}) : PyknoticSetPresheaf.{u} where
  obj S := ULift.{u + 1} C(S.unop, X)
  map f := ↾fun g ↦ ⟨g.down.comp f.unop.hom.hom⟩

/-- Evaluation of `yonedaCompactHausdorffPresheaf` on objects. -/
theorem yonedaCompactHausdorffPresheaf_obj (X : CompHaus.{u}) (S : Profinite.{u}ᵒᵖ) :
    (yonedaCompactHausdorffPresheaf X).obj S = ULift.{u + 1} C(S.unop, X) := rfl

/-- Evaluation of `yonedaCompactHausdorffPresheaf` on morphisms. -/
theorem yonedaCompactHausdorffPresheaf_map (X : CompHaus.{u})
    {S T : Profinite.{u}ᵒᵖ} (f : S ⟶ T) (g : ULift.{u + 1} C(S.unop, X)) :
    (yonedaCompactHausdorffPresheaf X).map f g = ⟨g.down.comp f.unop.hom.hom⟩ := rfl

private noncomputable def yonedaCompHausRestrictIso (X : CompHaus.{u}) :
    (profiniteToCompHaus.op ⋙ (compHausToCondensed.obj X).obj) ≅
      yonedaCompactHausdorffPresheaf X :=
  NatIso.ofComponents
    (fun _ ↦ { hom := ↾fun g ↦ ⟨g.down.hom.hom⟩
               inv := ↾fun g ↦ ⟨InducedCategory.homMk (TopCat.ofHom g.down)⟩
               hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ rfl)

/-- The Yoneda presheaf of any `κ`-small compact Hausdorff space is a pyknotic sheaf. -/
theorem yonedaCompactHausdorff_isPyknoticSheaf (X : CompHaus.{u}) :
    IsPyknoticSheaf (yonedaCompactHausdorffPresheaf X) :=
  (isPyknoticSheaf_iff _).mpr ((Presheaf.isSheaf_of_iso_iff (yonedaCompHausRestrictIso X)).mp
    (Condensed.isSheafProfinite (compHausToCondensed.obj X)))

/-- The Yoneda embedding `CompHaus.{u} ⥤ PyknoticSet.{u}` sending `X` to `C(-, X)`. -/
abbrev yonedaCompactHausdorff : CompHaus.{u} ⥤ PyknoticSet.{u} where
  obj X := pyknoticObjectMk (yonedaCompactHausdorffPresheaf X)
    (yonedaCompactHausdorff_isPyknoticSheaf X)
  map f := ⟨⟨fun _ ↦ ↾fun g ↦ ⟨f.hom.hom.comp g.down⟩, fun _ _ _ ↦ rfl⟩⟩

/-- Sections of `yonedaCompactHausdorff.obj X` on `S`. -/
@[simp] theorem yonedaCompactHausdorff_obj_obj (X : CompHaus.{u}) (S : Profinite.{u}ᵒᵖ) :
    (yonedaCompactHausdorff.obj X).obj.obj S = ULift.{u + 1} C(S.unop, X) := rfl

private noncomputable def yonedaCompactHausdorff_iso_compCondensed :
    yonedaCompactHausdorff.{u} ≅
      compHausToCondensed ⋙ (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse :=
  NatIso.ofComponents
    (fun X ↦ { hom := ⟨(yonedaCompHausRestrictIso X).inv⟩
               inv := ⟨(yonedaCompHausRestrictIso X).hom⟩
               hom_inv_id := Sheaf.hom_ext (yonedaCompHausRestrictIso X).inv_hom_id
               inv_hom_id := Sheaf.hom_ext (yonedaCompHausRestrictIso X).hom_inv_id })
    (fun _ ↦ by ext; rfl)

/-- The Yoneda functor `yonedaCompactHausdorff : CompHaus.{u} ⥤ PyknoticSet.{u}` is fully
faithful. -/
noncomputable def yonedaCompactHausdorffFullyFaithful :
    yonedaCompactHausdorff.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful
    (G := (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).functor)
    (Functor.FullyFaithful.ofIso (Functor.FullyFaithful.ofFullyFaithful compHausToCondensed)
      (Functor.isoWhiskerRight yonedaCompactHausdorff_iso_compCondensed _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft compHausToCondensed
          (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).counitIso ≪≫
        Functor.rightUnitor _).symm)

/-- Fullness of `yonedaCompactHausdorff`. -/
noncomputable scoped instance yonedaCompactHausdorff_full : yonedaCompactHausdorff.{u}.Full :=
  yonedaCompactHausdorffFullyFaithful.full

/-- Faithfulness of `yonedaCompactHausdorff`. -/
noncomputable scoped instance yonedaCompactHausdorff_faithful :
    yonedaCompactHausdorff.{u}.Faithful :=
  yonedaCompactHausdorffFullyFaithful.faithful

/-- The Yoneda presheaf on `Profinite.{u}` associated to `X : TopCat.{u + 1}`. -/
abbrev yonedaTopPresheaf (X : TopCat.{u + 1}) : PyknoticSetPresheaf.{u} :=
  ContinuousMap.yonedaPresheaf Profinite.toTopCat.{u} X

/-- Evaluation of `yonedaTopPresheaf` on objects. -/
theorem yonedaTopPresheaf_obj (X : TopCat.{u + 1}) (S : Profinite.{u}ᵒᵖ) :
    (yonedaTopPresheaf X).obj S = C(S.unop, X) := rfl

/-- Evaluation of `yonedaTopPresheaf` on morphisms. -/
theorem yonedaTopPresheaf_map (X : TopCat.{u + 1})
    {S T : Profinite.{u}ᵒᵖ} (f : S ⟶ T) (g : C(S.unop, X)) :
    (yonedaTopPresheaf X).map f g = ContinuousMap.comp g f.unop.hom.hom := rfl

/-- The Yoneda presheaf of any topological space `X : TopCat.{u + 1}` is a pyknotic sheaf. -/
theorem yonedaTop_isPyknoticSheaf (X : TopCat.{u + 1}) : IsPyknoticSheaf (yonedaTopPresheaf X) :=
  (TopCat.toSheafCompHausLike.{u + 1, u} (fun Y ↦ TotallyDisconnectedSpace Y) X
    (fun _ _ _ ↦ ((Profinite.effectiveEpi_tfae _).out 1 3).mp)).property

/-- The Yoneda functor `TopCat.{u + 1} ⥤ PyknoticSet.{u}` via `topCatToSheafCompHausLike`. -/
noncomputable abbrev yonedaTop : TopCat.{u + 1} ⥤ PyknoticSet.{u} :=
  topCatToSheafCompHausLike.{u + 1, u} (fun Y ↦ TotallyDisconnectedSpace Y)
    (fun _ _ _ ↦ ((Profinite.effectiveEpi_tfae _).out 1 3).mp)

/-- Sections of `yonedaTop.obj X` on `S`. -/
@[simp] theorem yonedaTop_obj_obj (X : TopCat.{u + 1}) (S : Profinite.{u}ᵒᵖ) :
    (yonedaTop.obj X).obj.obj S = C(S.unop, X) := rfl

/-- `yonedaTop` agrees with `topCatToCondensedSet` composed with `CondensedSet ≌ PyknoticSet`. -/
noncomputable def yonedaTopIsoCompCondensed :
    yonedaTop.{u} ≅
      topCatToCondensedSet ⋙ (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse :=
  NatIso.ofComponents
    (fun _ ↦ { hom := ⟨𝟙 _⟩, inv := ⟨𝟙 _⟩
               hom_inv_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
               inv_hom_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl)) })
    (fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ rfl)))

/-- `yonedaTop : TopCat.{u + 1} ⥤ PyknoticSet.{u}` is faithful. -/
noncomputable scoped instance yonedaTop_faithful : yonedaTop.{u}.Faithful := by
  have _ : (yonedaTop.{u} ⋙
      (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).functor).Faithful :=
    Functor.Faithful.of_iso (Functor.isoWhiskerRight yonedaTopIsoCompCondensed _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft topCatToCondensedSet
        (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).counitIso ≪≫
      Functor.rightUnitor _).symm
  exact Functor.Faithful.of_comp yonedaTop.{u}
    (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).functor

/-- Restriction of `yonedaTop` to `u`-compactly generated spaces `CompactlyGenerated.{u, u + 1}`.
-/
noncomputable abbrev yonedaTopCompactlyGenerated :
    CompactlyGenerated.{u, u + 1} ⥤ PyknoticSet.{u} :=
  CompactlyGenerated.compactlyGeneratedToTop ⋙ yonedaTop

private noncomputable def yonedaTopCompactlyGenerated_iso_compCondensed :
    yonedaTopCompactlyGenerated.{u} ≅
      CondensedSet.compactlyGeneratedToCondensedSet ⋙
        (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse :=
  Functor.isoWhiskerLeft CompactlyGenerated.compactlyGeneratedToTop yonedaTopIsoCompCondensed

/-- The Yoneda functor on `u`-compactly generated spaces into `PyknoticSet.{u}` is fully
faithful. -/
noncomputable def yonedaTopCompactlyGeneratedFullyFaithful :
    yonedaTopCompactlyGenerated.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofIso
    (CondensedSet.fullyFaithfulCompactlyGeneratedToCondensedSet.comp
      (Functor.FullyFaithful.ofFullyFaithful
        (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse))
    yonedaTopCompactlyGenerated_iso_compCondensed.symm

/-- Fullness of `yonedaTopCompactlyGenerated`. -/
noncomputable scoped instance yonedaTopCompactlyGenerated_full :
    yonedaTopCompactlyGenerated.{u}.Full := yonedaTopCompactlyGeneratedFullyFaithful.full

/-- Faithfulness of `yonedaTopCompactlyGenerated`. -/
noncomputable scoped instance yonedaTopCompactlyGenerated_faithful :
    yonedaTopCompactlyGenerated.{u}.Faithful := yonedaTopCompactlyGeneratedFullyFaithful.faithful

/-- Hom-set equivalence `(X ⟶ Y) ≃ (yonedaTop.obj X ⟶ yonedaTop.obj Y)` whenever `X` is
`u`-compactly generated. -/
noncomputable def yonedaTopHomEquivOfUCompactlyGenerated
    (X Y : TopCat.{u + 1}) [UCompactlyGeneratedSpace.{u} X] :
    (X ⟶ Y) ≃ (yonedaTop.obj X ⟶ yonedaTop.obj Y) :=
  let eX : condensedSetToTopCat.obj (topCatToCondensedSet.obj X) ≅ X :=
    TopCat.isoOfHomeo (CondensedSet.compactlyGeneratedAdjunctionCounitHomeo X)
  let adj := CondensedSet.topCatAdjunction.homEquiv (topCatToCondensedSet.obj X) Y
  let eCond : (X ⟶ Y) ≃ (topCatToCondensedSet.obj X ⟶ topCatToCondensedSet.obj Y) :=
    { toFun := fun f ↦ adj (eX.hom ≫ f)
      invFun := fun g ↦ eX.inv ≫ adj.symm g
      left_inv := fun f ↦ by dsimp only [adj]; rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
      right_inv := fun g ↦ by
        dsimp only [adj]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp,
          Equiv.apply_symm_apply] }
  let eEquiv := (Functor.FullyFaithful.ofFullyFaithful
    (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse).homEquiv
    (X := topCatToCondensedSet.obj X) (Y := topCatToCondensedSet.obj Y)
  (eCond.trans eEquiv).trans (Iso.homCongr
    (yonedaTopIsoCompCondensed.app X).symm (yonedaTopIsoCompCondensed.app Y).symm)

private lemma yonedaTopHomEquivOfUCompactlyGenerated_apply
    (X Y : TopCat.{u + 1}) [UCompactlyGeneratedSpace.{u} X] (f : X ⟶ Y) :
    yonedaTopHomEquivOfUCompactlyGenerated X Y f = yonedaTop.map f := by
  let eX : condensedSetToTopCat.obj (topCatToCondensedSet.obj X) ≅ X :=
    TopCat.isoOfHomeo (CondensedSet.compactlyGeneratedAdjunctionCounitHomeo X)
  have hAdj : CondensedSet.topCatAdjunction.homEquiv (topCatToCondensedSet.obj X) Y
      (eX.hom ≫ f) = topCatToCondensedSet.map f := by
    have hCounit : eX.hom = CondensedSet.topCatAdjunction.counit.app X := rfl
    rw [hCounit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      CondensedSet.topCatAdjunction.right_triangle_components, Category.id_comp]
  ext S g
  exact congr_arg
    (fun φ : ((Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse.obj
        (topCatToCondensedSet.obj X)) ⟶
      ((Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse.obj
        (topCatToCondensedSet.obj Y)) ↦ φ.hom.app S g)
    (congr_arg (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).inverse.map hAdj)

/-- For any `u`-compactly generated `X` and any `Y`, `yonedaTop.map` is bijective on `X ⟶ Y`. -/
theorem yonedaTop_map_bijective_of_uCompactlyGenerated
    (X Y : TopCat.{u + 1}) [UCompactlyGeneratedSpace.{u} X] :
    Function.Bijective (yonedaTop.map : (X ⟶ Y) → (yonedaTop.obj X ⟶ yonedaTop.obj Y)) := by
  rw [← funext (yonedaTopHomEquivOfUCompactlyGenerated_apply X Y)]
  exact (yonedaTopHomEquivOfUCompactlyGenerated X Y).bijective

private noncomputable def yonedaTopSubcategoryFullyFaithful
    (P : TopCat.{u + 1} → Prop) (hP : ∀ X : TopCat.{u + 1}, P X → UCompactlyGeneratedSpace.{u} X) :
    (ObjectProperty.ι P ⋙ yonedaTop).FullyFaithful where
  preimage {X Y} f :=
    have _ := hP X.obj X.property
    ObjectProperty.homMk ((yonedaTopHomEquivOfUCompactlyGenerated X.obj Y.obj).symm f)
  map_preimage {X Y} f := by
    have _ := hP X.obj X.property
    change yonedaTop.map ((yonedaTopHomEquivOfUCompactlyGenerated X.obj Y.obj).symm f) = f
    rw [← yonedaTopHomEquivOfUCompactlyGenerated_apply, Equiv.apply_symm_apply]
  preimage_map {X Y} f := by
    have _ := hP X.obj X.property; ext1
    change (yonedaTopHomEquivOfUCompactlyGenerated X.obj Y.obj).symm (yonedaTop.map f.hom) =
      f.hom
    rw [← yonedaTopHomEquivOfUCompactlyGenerated_apply, Equiv.symm_apply_apply]

/-- Embedding of the full subcategory of discrete topological spaces into `PyknoticSet.{u}`. -/
noncomputable abbrev discreteTopToPyknoticSet :
    ObjectProperty.FullSubcategory (fun X : TopCat.{u + 1} ↦ DiscreteTopology X) ⥤
      PyknoticSet.{u} := ObjectProperty.ι _ ⋙ yonedaTop

/-- `discreteTopToPyknoticSet` is fully faithful. -/
noncomputable def discreteTopToPyknoticSetFullyFaithful :
    discreteTopToPyknoticSet.{u}.FullyFaithful :=
  yonedaTopSubcategoryFullyFaithful _ fun _ _ ↦ inferInstance

/-- Fullness of `discreteTopToPyknoticSet`. -/
noncomputable scoped instance discreteTopToPyknoticSet_full : discreteTopToPyknoticSet.{u}.Full :=
  discreteTopToPyknoticSetFullyFaithful.full

/-- Faithfulness of `discreteTopToPyknoticSet`. -/
noncomputable scoped instance discreteTopToPyknoticSet_faithful :
    discreteTopToPyknoticSet.{u}.Faithful := discreteTopToPyknoticSetFullyFaithful.faithful

/-- For any discrete space `X` and any `Y`, `yonedaTop.map` is bijective on morphisms `X ⟶ Y`. -/
theorem discreteTop_yonedaTop_map_bijective
    (X Y : TopCat.{u + 1}) [DiscreteTopology X] :
    Function.Bijective (yonedaTop.map : (X ⟶ Y) → (yonedaTop.obj X ⟶ yonedaTop.obj Y)) :=
  yonedaTop_map_bijective_of_uCompactlyGenerated X Y

/-- Embedding of the full subcategory of sequential spaces into `PyknoticSet.{u}`. -/
noncomputable abbrev sequentialTopToPyknoticSet :
    ObjectProperty.FullSubcategory (fun X : TopCat.{u + 1} ↦ SequentialSpace X) ⥤
      PyknoticSet.{u} := ObjectProperty.ι _ ⋙ yonedaTop

/-- `sequentialTopToPyknoticSet` is fully faithful. -/
noncomputable def sequentialTopToPyknoticSetFullyFaithful :
    sequentialTopToPyknoticSet.{u}.FullyFaithful :=
  yonedaTopSubcategoryFullyFaithful _ fun _ _ ↦ inferInstance

/-- Fullness of `sequentialTopToPyknoticSet`. -/
noncomputable scoped instance sequentialTopToPyknoticSet_full :
    sequentialTopToPyknoticSet.{u}.Full :=
  sequentialTopToPyknoticSetFullyFaithful.full

/-- Faithfulness of `sequentialTopToPyknoticSet`. -/
noncomputable scoped instance sequentialTopToPyknoticSet_faithful :
    sequentialTopToPyknoticSet.{u}.Faithful := sequentialTopToPyknoticSetFullyFaithful.faithful

/-- For any sequential space `X` and any `Y`, `yonedaTop.map` is bijective on `X ⟶ Y`. -/
theorem sequentialTop_yonedaTop_map_bijective
    (X Y : TopCat.{u + 1}) [SequentialSpace X] :
    Function.Bijective (yonedaTop.map : (X ⟶ Y) → (yonedaTop.obj X ⟶ yonedaTop.obj Y)) :=
  yonedaTop_map_bijective_of_uCompactlyGenerated X Y

/-! ### 4. Projective Gleason Covers, Stonean & Condensed Equivalences, and Descent -/

/-- Canonical projective `Stonean` Gleason cover of `S : Profinite.{u}` (`S.presentation`). -/
noncomputable abbrev gleasonCover (S : Profinite.{u}) : Stonean.{u} := S.presentation

/-- Canonical continuous surjection from `gleasonCover S` onto `S`. -/
noncomputable abbrev gleasonCoverHom (S : Profinite.{u}) :
    Stonean.toProfinite.obj (gleasonCover S) ⟶ S := Profinite.presentation.π S

/-- The underlying profinite space of `gleasonCover S` is projective in `Profinite.{u}`. -/
theorem gleasonCover_projective (S : Profinite.{u}) :
    Projective (Stonean.toProfinite.obj (gleasonCover S)) := inferInstance

/-- The Gleason cover morphism `gleasonCoverHom S` is an epimorphism in `Profinite.{u}`. -/
theorem gleasonCoverHom_epi (S : Profinite.{u}) : Epi (gleasonCoverHom S) := inferInstance

/-- The Gleason cover morphism `gleasonCoverHom S` is surjective. -/
theorem gleasonCoverHom_surjective (S : Profinite.{u}) : Function.Surjective (gleasonCoverHom S) :=
  (Profinite.epi_iff_surjective (gleasonCoverHom S)).mp (gleasonCoverHom_epi S)

/-- The Gleason cover morphism `gleasonCoverHom S` is an effective epimorphism in
`Profinite.{u}`. -/
theorem gleasonCoverHom_effectiveEpi (S : Profinite.{u}) : EffectiveEpi (gleasonCoverHom S) :=
  ((Profinite.effectiveEpi_tfae (gleasonCoverHom S)).out 1 2).mpr (gleasonCoverHom_epi S)

/-- The underlying type of `gleasonCover S` is `Ultrafilter S`. -/
theorem gleasonCover_eq_ultrafilter (S : Profinite.{u}) :
    (gleasonCover S : Type u) = Ultrafilter S := rfl

/-- Every `κ`-small profinite set `S` admits a projective presentation in `Profinite.{u}`. -/
theorem gleasonCover_isProjectivePresentation (S : Profinite.{u}) :
    Nonempty (ProjectivePresentation S) := ⟨Profinite.projectivePresentation S⟩

/-- Every `κ`-small profinite set admits an effective epimorphism from a projective `Stonean`
cover. -/
theorem profinite_exists_stonean_effectiveEpi (S : Profinite.{u}) :
    ∃ (P : Stonean.{u}) (π : Stonean.toProfinite.obj P ⟶ S),
      EffectiveEpi π ∧ Function.Surjective π ∧ Projective (Stonean.toProfinite.obj P) :=
  ⟨gleasonCover S, gleasonCoverHom S, gleasonCoverHom_effectiveEpi S,
    gleasonCoverHom_surjective S, gleasonCover_projective S⟩

/-- Canonical projective `Stonean` Gleason cover of `X : CompHaus.{u}`. -/
noncomputable abbrev gleasonCompHausCover (X : CompHaus.{u}) : Stonean.{u} := X.presentation

/-- Canonical continuous surjection from `gleasonCompHausCover X` onto `X`. -/
noncomputable abbrev gleasonCompHausCoverHom (X : CompHaus.{u}) :
    (gleasonCompHausCover X).compHaus ⟶ X := CompHaus.presentation.π X

/-- `gleasonCompHausCoverHom X` is an effective epimorphism in `CompHaus.{u}`. -/
theorem gleasonCompHausCoverHom_effectiveEpi (X : CompHaus.{u}) :
    EffectiveEpi (gleasonCompHausCoverHom X) :=
  ((CompHaus.effectiveEpi_tfae (gleasonCompHausCoverHom X)).out 1 2).mpr
    (CompHaus.presentation.epi_π X)

/-- `gleasonCompHausCoverHom X` is surjective. -/
theorem gleasonCompHausCoverHom_surjective (X : CompHaus.{u}) :
    Function.Surjective (gleasonCompHausCoverHom X) :=
  (CompHaus.epi_iff_surjective (gleasonCompHausCoverHom X)).mp (CompHaus.presentation.epi_π X)

/-- Every `κ`-small compact Hausdorff space admits a projective presentation. -/
theorem gleasonCompHausCover_isProjectivePresentation (X : CompHaus.{u}) :
    Nonempty (ProjectivePresentation X) := ⟨CompHaus.projectivePresentation X⟩

/-- Equivalence between `PyknoticObject.{u} A` and extensive sheaves on `Stonean.{u}`. -/
noncomputable abbrev pyknoticObjectEquivExtensiveStonean (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X Stonean.toProfinite.{u}.op) A] :
    PyknoticObject.{u} A ≌ Sheaf (extensiveTopology Stonean.{u}) A :=
  (Condensed.StoneanProfinite.equivalence A).symm.trans Presheaf.coherentExtensiveEquivalence

/-- Equivalence between `PyknoticSet.{u}` and extensive sheaves of sets on `Stonean.{u}`. -/
noncomputable abbrev pyknoticSetEquivExtensiveStonean :
    PyknoticSet.{u} ≌ Sheaf (extensiveTopology Stonean.{u}) (Type (u + 1)) :=
  pyknoticObjectEquivExtensiveStonean (Type (u + 1))

/-- Evaluation on `Stonean.{u}` sections under `pyknoticObjectEquivExtensiveStonean`. -/
theorem pyknoticObjectEquivExtensiveStonean_functor_obj_section
    (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X Stonean.toProfinite.{u}.op) A]
    (X : PyknoticObject.{u} A) (S : Stonean.{u}) :
    ((pyknoticObjectEquivExtensiveStonean A).functor.obj X).obj.obj ⟨S⟩ =
      X.obj.obj ⟨Stonean.toProfinite.obj S⟩ := rfl

/-- Equivalence between `PyknoticObject.{u} A` and `Condensed.{u} A`. -/
noncomputable abbrev pyknoticObjectEquivCondensed (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X profiniteToCompHaus.{u}.op) A] :
    PyknoticObject.{u} A ≌ Condensed.{u} A := Condensed.ProfiniteCompHaus.equivalence A

/-- Equivalence between `PyknoticSet.{u}` and `CondensedSet.{u}`. -/
noncomputable abbrev pyknoticSetEquivCondensedSet : PyknoticSet.{u} ≌ CondensedSet.{u} :=
  pyknoticObjectEquivCondensed (Type (u + 1))

/-- Evaluation on `Profinite.{u}` sections under `(pyknoticObjectEquivCondensed A).inverse`. -/
@[simp] theorem pyknoticObjectEquivCondensed_inverse_obj_section
    (A : Type w) [Category.{v} A]
    [∀ X, HasLimitsOfShape (StructuredArrow X profiniteToCompHaus.{u}.op) A]
    (Y : Condensed.{u} A) (S : Profinite.{u}) :
    ((pyknoticObjectEquivCondensed A).inverse.obj Y).obj.obj ⟨S⟩ =
      Y.obj.obj ⟨profiniteToCompHaus.obj S⟩ := rfl

/-- A presheaf on `Stonean.{u}` is a coherent sheaf iff it preserves finite products. -/
theorem isStoneanPyknoticSheaf_iff_preservesFiniteProducts
    {A : Type w} [Category.{v} A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔ PreservesFiniteProducts F :=
  Presheaf.isSheaf_iff_preservesFiniteProducts_of_projective F

/-- A presheaf on `Stonean.{u}` is an extensive sheaf iff it preserves finite products. -/
theorem stoneanExtensiveSheaf_iff_preservesFiniteProducts
    {A : Type w} [Category.{v} A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (extensiveTopology Stonean.{u}) F ↔ PreservesFiniteProducts F :=
  Presheaf.isSheaf_iff_preservesFiniteProducts F

/-- On `Stonean.{u}`, the coherent and extensive sheaf conditions coincide. -/
theorem stoneanCoherentSheaf_iff_extensiveSheaf
    {A : Type w} [Category.{v} A] (F : Stonean.{u}ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (coherentTopology Stonean.{u}) F ↔
      Presheaf.IsSheaf (extensiveTopology Stonean.{u}) F :=
  (isStoneanPyknoticSheaf_iff_preservesFiniteProducts F).trans
    (stoneanExtensiveSheaf_iff_preservesFiniteProducts F).symm

/-- Descent stability for any surjective Stonean cover `π : Stonean.toProfinite.obj P ⟶ S`. -/
theorem pyknoticSheaf_stoneanCover_equalizer
    {A : Type w} [Category.{v} A] (X : PyknoticObject.{u} A)
    {P : Stonean.{u}} {S : Profinite.{u}} (π : Stonean.toProfinite.obj P ⟶ S)
    (hπ : Function.Surjective π) (c : PullbackCone π π) (hc : IsLimit c) :
    Nonempty (IsLimit (Fork.ofι (X.obj.map π.op)
      (regularTopology.equalizerCondition_w X.obj c))) := by
  have _ : EffectiveEpi π := ((Profinite.effectiveEpi_tfae π).out 1 3).mpr hπ
  exact pyknoticObject_equalizerCondition X π c hc

/-- Hypercompletion / descent stability on projective Gleason covers: `X(S)` is the equalizer of
`X(P) ⇉ X(P ×_S P)` for `P = gleasonCover S`. -/
theorem pyknoticSheaf_gleasonCover_equalizer
    {A : Type w} [Category.{v} A] (X : PyknoticObject.{u} A) (S : Profinite.{u})
    (c : PullbackCone (gleasonCoverHom S) (gleasonCoverHom S)) (hc : IsLimit c) :
    Nonempty (IsLimit (Fork.ofι (X.obj.map (gleasonCoverHom S).op)
      (regularTopology.equalizerCondition_w X.obj c))) :=
  pyknoticSheaf_stoneanCover_equalizer X (gleasonCoverHom S) (gleasonCoverHom_surjective S) c hc

/-- Elementwise equalizer descent on the canonical projective Gleason cover for pyknotic sets. -/
theorem pyknoticSet_gleasonCover_bijective (X : PyknoticSet.{u}) (S : Profinite.{u}) :
    Function.Bijective (regularTopology.mapToEqualizer X.obj (gleasonCoverHom S)
      (pullback.fst (gleasonCoverHom S) (gleasonCoverHom S))
      (pullback.snd (gleasonCoverHom S) (gleasonCoverHom S)) pullback.condition) :=
  pyknoticSet_surjDescent_bijective X (gleasonCoverHom S) (gleasonCoverHom_surjective S)

/-- Canonical bijection recovering `X(S)` as the equalizer of `X(gleasonCover S) ⇉ X(P ×_S P)`.
-/
noncomputable def pyknoticSetGleasonCoverEquiv (X : PyknoticSet.{u}) (S : Profinite.{u}) :
    X.obj.obj ⟨S⟩ ≃
      { x : X.obj.obj ⟨Stonean.toProfinite.obj (gleasonCover S)⟩ |
        X.obj.map (pullback.fst (gleasonCoverHom S) (gleasonCoverHom S)).op x =
          X.obj.map (pullback.snd (gleasonCoverHom S) (gleasonCoverHom S)).op x } :=
  Equiv.ofBijective _ (pyknoticSet_gleasonCover_bijective X S)

/-- 1-Hypercover descent invariance on projective covers: if `q : Q ↠ P ×_S P` is any continuous
surjection from a `Stonean` space onto the kernel pair of `π : P ↠ S`, then `X(S)` is
bijectively recovered by the equalizer of `(q ≫ pr₁)*` and `(q ≫ pr₂)*` on `X(P)`. -/
theorem pyknoticSet_gleasonHypercover_bijective (X : PyknoticSet.{u})
    {P Q : Stonean.{u}} {S : Profinite.{u}}
    (π : Stonean.toProfinite.obj P ⟶ S) (hπ : Function.Surjective π)
    (q : Stonean.toProfinite.obj Q ⟶ pullback π π) (hq : Function.Surjective q) :
    Function.Bijective (regularTopology.mapToEqualizer X.obj π
      (q ≫ pullback.fst π π) (q ≫ pullback.snd π π)
      (by simp only [Category.assoc, pullback.condition])) := by
  have hSieve : Sieve.ofArrows (fun _ : Unit ↦ Stonean.toProfinite.obj Q) (fun _ ↦ q) ∈
      coherentTopology Profinite.{u} (pullback π π) :=
    coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
      ⟨Unit, inferInstance, fun _ ↦ Stonean.toProfinite.obj Q, fun _ ↦ q,
        (effectiveEpi_iff_effectiveEpiFamily q).mp
          (((Profinite.effectiveEpi_tfae q).out 3 1).mp hq),
        fun _ ↦ Sieve.ofArrows_mk _ _ Unit.unit⟩
  have hSub : ∀ x : X.obj.obj ⟨Stonean.toProfinite.obj P⟩,
      X.obj.map (pullback.fst π π).op x = X.obj.map (pullback.snd π π).op x ↔
        X.obj.map (q ≫ pullback.fst π π).op x = X.obj.map (q ≫ pullback.snd π π).op x := by
    intro x
    refine ⟨fun hx ↦ by simp only [op_comp, Functor.map_comp, comp_apply, hx], fun hx ↦ ?_⟩
    have hFun : (↾fun _ : PUnit.{u + 2} ↦ X.obj.map (pullback.fst π π).op x) =
        (↾fun _ : PUnit.{u + 2} ↦ X.obj.map (pullback.snd π π).op x) := by
      apply X.property.hom_ext_ofArrows (fun _ : Unit ↦ q) hSieve
      rintro ⟨⟩; ext ⟨⟩; simpa [op_comp, Functor.map_comp] using hx
    exact ConcreteCategory.congr_hom hFun PUnit.unit
  let eSub := Equiv.subtypeEquivRight hSub
  have hComp : (regularTopology.mapToEqualizer X.obj π
      (q ≫ pullback.fst π π) (q ≫ pullback.snd π π)
      (by simp only [Category.assoc, pullback.condition])) =
      eSub ∘ (regularTopology.mapToEqualizer X.obj π
        (pullback.fst π π) (pullback.snd π π) pullback.condition) := by ext t; rfl
  rw [hComp]; exact eSub.bijective.comp (pyknoticSet_surjDescent_bijective X π hπ)

private lemma pyknoticHom_app_eq_of_gleasonCover
    {A : Type w} [Category.{v} A] {X Y : PyknoticObject.{u} A} {f g : X ⟶ Y} (T : Profinite.{u})
    (hT : f.hom.app ⟨Stonean.toProfinite.obj (gleasonCover T)⟩ =
      g.hom.app ⟨Stonean.toProfinite.obj (gleasonCover T)⟩) :
    pyknoticHomApp f T = pyknoticHomApp g T := by
  let P := gleasonCover T; let π := gleasonCoverHom T
  have hSieve : Sieve.ofArrows (fun _ : Unit ↦ Stonean.toProfinite.obj P) (fun _ ↦ π) ∈
      coherentTopology Profinite.{u} T :=
    coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
      ⟨Unit, inferInstance, fun _ ↦ Stonean.toProfinite.obj P, fun _ ↦ π,
        (effectiveEpi_iff_effectiveEpiFamily π).mp (gleasonCoverHom_effectiveEpi T),
        fun _ ↦ Sieve.ofArrows_mk _ _ Unit.unit⟩
  apply Y.property.hom_ext_ofArrows (fun _ : Unit ↦ π) hSieve; rintro ⟨⟩
  rw [pyknoticHomApp_apply, pyknoticHomApp_apply, ← f.hom.naturality π.op,
    ← g.hom.naturality π.op, hT]

/-- Morphisms of pyknotic objects in any category `A` are uniquely determined by their restrictions
to extremally disconnected (`Stonean`) test objects. -/
theorem pyknoticHom_ext_iff_stonean
    {A : Type w} [Category.{v} A] {X Y : PyknoticObject.{u} A} (f g : X ⟶ Y) :
    f = g ↔ ∀ S : Stonean.{u},
      f.hom.app ⟨Stonean.toProfinite.obj S⟩ = g.hom.app ⟨Stonean.toProfinite.obj S⟩ :=
  ⟨by rintro rfl S; rfl,
   fun h ↦ pyknoticObject_hom_ext' f g fun T ↦ pyknoticHom_app_eq_of_gleasonCover T (h _)⟩

/-- Morphisms of pyknotic objects are uniquely determined by their components on projective
Gleason covers `gleasonCover S`. -/
theorem pyknoticHom_ext_iff_gleasonCover
    {A : Type w} [Category.{v} A] {X Y : PyknoticObject.{u} A} (f g : X ⟶ Y) :
    f = g ↔ ∀ S : Profinite.{u},
      f.hom.app ⟨Stonean.toProfinite.obj (gleasonCover S)⟩ =
        g.hom.app ⟨Stonean.toProfinite.obj (gleasonCover S)⟩ :=
  ⟨by rintro rfl S; rfl,
   fun h ↦ pyknoticObject_hom_ext' f g fun T ↦ pyknoticHom_app_eq_of_gleasonCover T (h T)⟩

/-! ### 5. Non-Degenerate Witnesses and Sharpness Counterexamples -/

/-- The non-trivial pyknotic set associated to `ULift.{u} Bool`. -/
abbrev pyknoticBool : PyknoticSet.{u} :=
  pyknoticObjectMk (yonedaCompactHausdorffPresheaf (CompHaus.of (ULift.{u} Bool)))
    (yonedaCompactHausdorff_isPyknoticSheaf (CompHaus.of (ULift.{u} Bool)))

/-- `pyknoticBool` satisfies `IsPyknoticSheaf`. -/
theorem pyknoticBool_isPyknoticSheaf : IsPyknoticSheaf pyknoticBool.{u}.obj :=
  pyknoticObject_isPyknoticSheaf pyknoticBool.{u}

/-- The constant `true` global section of `pyknoticBool`. -/
def pyknoticBoolTrue (S : Profinite.{u}) : pyknoticBool.{u}.obj.obj ⟨S⟩ :=
  ULift.up (ContinuousMap.const S (ULift.up true))

/-- The constant `false` global section of `pyknoticBool`. -/
def pyknoticBoolFalse (S : Profinite.{u}) : pyknoticBool.{u}.obj.obj ⟨S⟩ :=
  ULift.up (ContinuousMap.const S (ULift.up false))

/-- `pyknoticBool` has non-empty sections over every profinite set `S`. -/
theorem pyknoticBool_nonempty (S : Profinite.{u}) : Nonempty (pyknoticBool.{u}.obj.obj ⟨S⟩) :=
  ⟨pyknoticBoolTrue S⟩

/-- Over `Profinite.of PUnit.{u + 1}`, `pyknoticBool` is not a subsingleton. -/
theorem pyknoticBool_not_subsingleton :
    ¬ Subsingleton (pyknoticBool.{u}.obj.obj ⟨Profinite.of PUnit.{u + 1}⟩) := by
  intro _
  have hEq : pyknoticBoolTrue (Profinite.of PUnit.{u + 1}) =
      pyknoticBoolFalse (Profinite.of PUnit.{u + 1}) := Subsingleton.elim _ _
  exact Bool.false_ne_true (congr_arg
    (fun g : pyknoticBool.{u}.obj.obj ⟨Profinite.of PUnit.{u + 1}⟩ ↦ (g.down PUnit.unit).down)
    hEq).symm

/-- Counterexample presheaf 1: constant presheaf at `PEmpty.{u + 2}`, satisfying
`regularTopology.EqualizerCondition` and binary products, yet failing empty-product preservation. -/
def pyknoticEmptyNotSheafPresheaf : PyknoticSetPresheaf.{u} :=
  (CategoryTheory.Functor.const Profinite.{u}ᵒᵖ).obj PEmpty.{u + 2}

/-- `pyknoticEmptyNotSheafPresheaf` satisfies `regularTopology.EqualizerCondition`. -/
theorem pyknoticEmptyNotSheafPresheaf_equalizerCondition :
    regularTopology.EqualizerCondition pyknoticEmptyNotSheafPresheaf.{u} := by
  apply regularTopology.EqualizerCondition.mk; intro _ _ _ _ _
  exact ⟨fun a _ _ ↦ a.elim, fun ⟨a, _⟩ ↦ a.elim⟩

/-- `pyknoticEmptyNotSheafPresheaf` is not a pyknotic sheaf. -/
theorem pyknoticEmptyNotSheafPresheaf_not_isPyknoticSheaf :
    ¬ IsPyknoticSheaf pyknoticEmptyNotSheafPresheaf.{u} := by
  intro h
  obtain ⟨x⟩ := ((isPyknoticSheaf_type_iff_explicit pyknoticEmptyNotSheafPresheaf.{u}).mp h).1.1.1
  exact x.elim

/-- Counterexample presheaf 2: sequentially continuous maps `S → Bool`, preserving all finite
products yet failing regular equalizer descent on the Gleason cover of `OnePoint ℕ`. -/
abbrev pyknoticSeqContinuousBoolPresheaf : PyknoticSetPresheaf.{u} where
  obj S := ULift.{u + 1} { f : S.unop → Bool // SeqContinuous f }
  map {S T} g := ↾fun f ↦
    ⟨⟨f.down.1 ∘ g.unop, fun _ _ hu ↦ f.down.2 (g.unop.hom.hom.continuous.seqContinuous hu)⟩⟩

private lemma seqContinuous_of_isOpenEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y} (hι : Topology.IsOpenEmbedding ι)
    (f : Y → Bool) (hf : SeqContinuous (f ∘ ι)) (p : X) (u : ℕ → Y)
    (hu : Filter.Tendsto u Filter.atTop (nhds (ι p))) :
    Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f (ι p))) := by
  have hEv : ∀ᶠ n in Filter.atTop, u n ∈ Set.range ι := hu (hι.isOpen_range.mem_nhds ⟨p, rfl⟩)
  classical
  let v : ℕ → X := fun n ↦ if hn : u n ∈ Set.range ι then Classical.choose hn else p
  have hvEq : ∀ᶠ n in Filter.atTop, ι (v n) = u n := by
    filter_upwards [hEv] with n hn
    simp only [v, dite_eq_left_of_eq_true (eq_true hn)]; exact Classical.choose_spec hn
  have hLim : Filter.Tendsto (ι ∘ v) Filter.atTop (nhds (ι p)) :=
    Filter.Tendsto.congr' (hvEq.mono fun _ hn ↦ hn.symm) hu
  refine Filter.Tendsto.congr' (hvEq.mono fun n hn ↦ ?_)
    (hf ((hι.tendsto_nhds_iff (f := v)).mpr hLim))
  simp only [Function.comp_apply, hn]

private lemma seqContinuous_sum_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ⊕ Y → Bool) :
    SeqContinuous h ↔ SeqContinuous (h ∘ Sum.inl) ∧ SeqContinuous (h ∘ Sum.inr) :=
  ⟨fun hh ↦ ⟨fun _ _ hu ↦ hh (continuous_inl.seqContinuous hu),
      fun _ _ hu ↦ hh (continuous_inr.seqContinuous hu)⟩,
   fun ⟨hL, hR⟩ _ p hu ↦ match p with
     | Sum.inl x => seqContinuous_of_isOpenEmbedding Topology.IsOpenEmbedding.inl h hL x _ hu
     | Sum.inr y => seqContinuous_of_isOpenEmbedding Topology.IsOpenEmbedding.inr h hR y _ hu⟩

private abbrev profiniteSumBinaryCofan (S T : Profinite.{u}) : BinaryCofan S T :=
  BinaryCofan.mk
    (CompHausLike.ofHom _ ⟨Sum.inl, continuous_inl⟩ : S ⟶ Profinite.of (S ⊕ T))
    (CompHausLike.ofHom _ ⟨Sum.inr, continuous_inr⟩ : T ⟶ Profinite.of (S ⊕ T))

private def profiniteSumBinaryCofanIsColimit (S T : Profinite.{u}) :
    IsColimit (profiniteSumBinaryCofan S T) :=
  BinaryCofan.IsColimit.mk _
    (fun inl inr ↦ CompHausLike.ofHom _
      ⟨Sum.elim inl inr, Continuous.sumElim inl.hom.hom.continuous inr.hom.hom.continuous⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ m hm1 hm2 ↦ by
      ext x; rcases x with x | y
      · exact ConcreteCategory.congr_hom hm1 x
      · exact ConcreteCategory.congr_hom hm2 y)

/-- `pyknoticSeqContinuousBoolPresheaf` preserves all finite products. -/
theorem pyknoticSeqContinuousBoolPresheaf_preservesFiniteProducts :
    Nonempty (PreservesFiniteProducts pyknoticSeqContinuousBoolPresheaf.{u}) := by
  rw [pyknoticPreservesFiniteProducts_iff_explicit]
  refine ⟨⟨⟨ULift.up ⟨PEmpty.elim, fun u _ _ ↦ (u 0).elim⟩⟩,
      ⟨fun ⟨a⟩ ⟨b⟩ ↦ ULift.ext (Subtype.ext (funext fun x ↦ x.elim))⟩⟩, fun S T ↦ ?_⟩
  let cSum := profiniteSumBinaryCofanIsColimit S T; let cCoprod := coprodIsCoprod S T
  let toCoprod : Profinite.of (S ⊕ T) ⟶ S ⨿ T := cSum.desc (BinaryCofan.mk coprod.inl coprod.inr)
  let ofCoprod : S ⨿ T ⟶ Profinite.of (S ⊕ T) := cCoprod.desc (profiniteSumBinaryCofan S T)
  have hInl : (profiniteSumBinaryCofan S T).inl ≫ toCoprod = coprod.inl :=
    cSum.fac (BinaryCofan.mk coprod.inl coprod.inr) ⟨WalkingPair.left⟩
  have hInr : (profiniteSumBinaryCofan S T).inr ≫ toCoprod = coprod.inr :=
    cSum.fac (BinaryCofan.mk coprod.inl coprod.inr) ⟨WalkingPair.right⟩
  have hCopInl : (coprod.inl : S ⟶ S ⨿ T) ≫ ofCoprod = (profiniteSumBinaryCofan S T).inl :=
    cCoprod.fac (profiniteSumBinaryCofan S T) ⟨WalkingPair.left⟩
  have hCopInr : (coprod.inr : T ⟶ S ⨿ T) ≫ ofCoprod = (profiniteSumBinaryCofan S T).inr :=
    cCoprod.fac (profiniteSumBinaryCofan S T) ⟨WalkingPair.right⟩
  have hRightId : ofCoprod ≫ toCoprod = 𝟙 (S ⨿ T) := by
    apply cCoprod.hom_ext; rintro ⟨_ | _⟩
    · change coprod.inl ≫ ofCoprod ≫ toCoprod = coprod.inl ≫ 𝟙 _
      rw [← Category.assoc, hCopInl, hInl, Category.comp_id]
    · change coprod.inr ≫ ofCoprod ≫ toCoprod = coprod.inr ≫ 𝟙 _
      rw [← Category.assoc, hCopInr, hInr, Category.comp_id]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun ⟨a, b⟩ ↦ ULift.up ⟨Sum.elim a.down.1 b.down.1 ∘ ofCoprod, fun _ _ hu ↦
      ((seqContinuous_sum_iff (Sum.elim a.down.1 b.down.1)).mpr ⟨a.down.2, b.down.2⟩)
        (ofCoprod.hom.hom.continuous.seqContinuous hu)⟩,
    fun x ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · apply ULift.ext; apply Subtype.ext; funext z
    have hInvHom : toCoprod (ofCoprod z) = z := ConcreteCategory.congr_hom hRightId z
    rcases hSplit : ofCoprod z with s | t
    · have hL : (coprod.inl : S ⟶ S ⨿ T) s = z := by
        rw [← hInl]; change toCoprod (Sum.inl s) = z; rw [← hSplit, hInvHom]
      change Sum.elim (x.down.1 ∘ (coprod.inl : S ⟶ S ⨿ T))
        (x.down.1 ∘ (coprod.inr : T ⟶ S ⨿ T)) (ofCoprod z) = x.down.1 z
      rw [hSplit, Sum.elim_inl, Function.comp_apply, hL]
    · have hR : (coprod.inr : T ⟶ S ⨿ T) t = z := by
        rw [← hInr]; change toCoprod (Sum.inr t) = z; rw [← hSplit, hInvHom]
      change Sum.elim (x.down.1 ∘ (coprod.inl : S ⟶ S ⨿ T))
        (x.down.1 ∘ (coprod.inr : T ⟶ S ⨿ T)) (ofCoprod z) = x.down.1 z
      rw [hSplit, Sum.elim_inr, Function.comp_apply, hR]
  · ext1
    · apply ULift.ext; apply Subtype.ext; funext s
      have hL : ofCoprod ((coprod.inl : S ⟶ S ⨿ T) s) = Sum.inl s :=
        ConcreteCategory.congr_hom hCopInl s
      change Sum.elim a.down.1 b.down.1 (ofCoprod ((coprod.inl : S ⟶ S ⨿ T) s)) = a.down.1 s
      rw [hL, Sum.elim_inl]
    · apply ULift.ext; apply Subtype.ext; funext t
      have hR : ofCoprod ((coprod.inr : T ⟶ S ⨿ T) t) = Sum.inr t :=
        ConcreteCategory.congr_hom hCopInr t
      change Sum.elim a.down.1 b.down.1 (ofCoprod ((coprod.inr : T ⟶ S ⨿ T) t)) = b.down.1 t
      rw [hR, Sum.elim_inr]

private lemma exists_clopen_sep_of_ne
    {P : Type*} [TopologicalSpace P] [ExtremallyDisconnected P] [T2Space P]
    {x y : P} (hxy : x ≠ y) : ∃ U : Set P, IsClopen U ∧ x ∈ U ∧ y ∉ U := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV, hDisj⟩ :=
    TotallySeparatedSpace.isTotallySeparated_univ (Set.mem_univ x) (Set.mem_univ y) hxy
  have hEq : U = Vᶜ := Set.Subset.antisymm hDisj.subset_compl_right
    (fun z hzV ↦ (hUV (Set.mem_univ z)).resolve_right hzV)
  exact ⟨U, ⟨hEq ▸ hV.isClosed_compl, hU⟩, hxU, fun hyU ↦ Set.disjoint_left.mp hDisj hyU hyV⟩

private lemma stonean_seq_eventually_const
    {P : Type*} [TopologicalSpace P] [T2Space P] [ExtremallyDisconnected P]
    (u : ℕ → P) (p : P) (hu : Filter.Tendsto u Filter.atTop (nhds p)) :
    ∀ᶠ n in Filter.atTop, u n = p := by
  by_contra hNotEv
  have hInf : ∀ N : ℕ, ∃ n ≥ N, u n ≠ p := by
    rw [Filter.eventually_atTop] at hNotEv; push Not at hNotEv; exact hNotEv
  let StepType := fun (_ : ℕ) ↦ Σ' (n : ℕ) (C : Set P), IsClopen C ∧ u n ∈ C ∧ p ∉ C
  let stepAux : ∀ (k : ℕ), (∀ j < k, StepType j) → StepType k := fun k prev ↦
    let K : Set P := ⋃ j : Fin k, (prev j.1 j.2).2.1
    have hKClopen : IsClopen K := isClopen_iUnion_of_finite fun j ↦ (prev j.1 j.2).2.2.1
    have hpNotK : p ∉ K := by
      simp only [K, Set.mem_iUnion, not_exists]; exact fun j ↦ (prev j.1 j.2).2.2.2.2
    have hEvK : ∃ M : ℕ, ∀ n ≥ M, u n ∈ Kᶜ :=
      Filter.eventually_atTop.mp (hu (hKClopen.isClosed.isOpen_compl.mem_nhds hpNotK))
    let M := Classical.choose hEvK
    let N := match k with | 0 => M | k' + 1 => max M ((prev k' (Nat.lt_succ_self k')).1 + 1)
    let n := Classical.choose (hInf N); have hnSpec := Classical.choose_spec (hInf N)
    have hnM : M ≤ n := by
      cases k with | zero => exact hnSpec.1 | succ _ => exact le_trans (le_max_left _ _) hnSpec.1
    have hUSpec := Classical.choose_spec (exists_clopen_sep_of_ne hnSpec.2)
    ⟨n, Classical.choose (exists_clopen_sep_of_ne hnSpec.2) \ K,
      ⟨hUSpec.1.isClosed.sdiff hKClopen.isOpen, hUSpec.1.isOpen.sdiff hKClopen.isClosed⟩,
      ⟨hUSpec.2.1, Classical.choose_spec hEvK n hnM⟩, fun hpUK ↦ hUSpec.2.2 hpUK.1⟩
  let seq := WellFounded.fix Nat.lt_wfRel.wf stepAux
  have hSeqSpec : ∀ k : ℕ, seq k = stepAux k (fun j _ ↦ seq j) :=
    fun k ↦ WellFounded.fix_eq Nat.lt_wfRel.wf stepAux k
  let φ : ℕ → ℕ := fun k ↦ (seq k).1; let C : ℕ → Set P := fun k ↦ (seq k).2.1
  have hStrict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hFst : φ (k + 1) = (stepAux (k + 1) (fun j _ ↦ seq j)).1 :=
      congr_arg PSigma.fst (hSeqSpec (k + 1))
    rw [hFst]
    exact Nat.lt_of_succ_le (le_trans (le_max_right _ _) (Classical.choose_spec (hInf _)).1)
  have hDisj : ∀ j k : ℕ, j < k → Disjoint (C k) (C j) := fun j k hjk ↦
    Set.disjoint_left.mpr fun x hxK hxJ ↦ by
      have hxK' : x ∈ (stepAux k (fun i _ ↦ seq i)).2.1 := hSeqSpec k ▸ hxK
      exact hxK'.2 (Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, hxJ⟩)
  let V : Set P := ⋃ k : ℕ, C (2 * k); let W : Set P := closure V
  have hWOpen : IsOpen W :=
    ExtremallyDisconnected.open_closure V (isOpen_iUnion fun k ↦ (seq (2 * k)).2.2.1.isOpen)
  have hpW : p ∈ W := isClosed_closure.mem_of_tendsto
    (hu.comp (hStrict.tendsto_atTop.comp
      (Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) Filter.tendsto_id)))
    (Filter.Eventually.of_forall fun k ↦ subset_closure (Set.mem_iUnion.mpr ⟨k,
      (seq (2 * k)).2.2.2.1⟩))
  obtain ⟨k, hkW⟩ := Filter.eventually_atTop.mp ((hu.comp (hStrict.tendsto_atTop.comp
    (Filter.tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) Filter.tendsto_id)))
    (hWOpen.mem_nhds hpW))
  obtain ⟨y, hyC, hyV⟩ := mem_closure_iff.mp (hkW k le_rfl)
    (C (2 * k + 1)) (seq (2 * k + 1)).2.2.1.isOpen (seq (2 * k + 1)).2.2.2.1
  obtain ⟨j, hyCj⟩ := Set.mem_iUnion.mp hyV
  rcases lt_trichotomy (2 * k + 1) (2 * j) with hlt | hEq | hgt
  · exact Set.disjoint_left.mp (hDisj _ _ hlt) hyCj hyC
  · omega
  · exact Set.disjoint_left.mp (hDisj _ _ hgt) hyC hyCj

private lemma stonean_seqContinuous_of_fun (P : Stonean.{u}) (f : P → Bool) : SeqContinuous f := by
  intro u p hu
  refine tendsto_const_nhds.congr' ((stonean_seq_eventually_const u p hu).mono fun _ hn ↦ ?_)
  simp only [Function.comp_apply, hn]

private lemma onePoint_nat_totallyDisconnected : TotallyDisconnectedSpace (OnePoint ℕ) := by
  refine ⟨fun C _ hC x hx y hy ↦ by_contra fun hxy ↦ ?_⟩
  have hClopenSome : ∀ n : ℕ, IsClopen ({OnePoint.some n} : Set (OnePoint ℕ)) := fun n ↦
    ⟨isClosed_singleton,
      Set.image_singleton ▸ OnePoint.isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete {n})⟩
  have hSubUnion : ∀ n : ℕ, C ⊆ {OnePoint.some n} ∪ {OnePoint.some n}ᶜ := fun n z _ ↦ by
    simp only [Set.mem_union, Set.mem_compl_iff]; exact em _
  rcases x with _ | n
  · rcases y with _ | m
    · exact hxy rfl
    · exact hxy (hC.subset_left_of_subset_union (hClopenSome m).2
        (hClopenSome m).1.isOpen_compl disjoint_compl_right (hSubUnion m)
        ⟨OnePoint.some m, hy, rfl⟩ hx)
  · have hSubL := hC.subset_left_of_subset_union (hClopenSome n).2
      (hClopenSome n).1.isOpen_compl disjoint_compl_right (hSubUnion n) ⟨OnePoint.some n, hx, rfl⟩
    exact hxy ((hSubL hx).trans (hSubL hy).symm)

/-- `pyknoticSeqContinuousBoolPresheaf` fails `regularTopology.EqualizerCondition` on the
projective Gleason cover of `OnePoint ℕ`. -/
theorem pyknoticSeqContinuousBoolPresheaf_not_equalizerCondition :
    ¬ regularTopology.EqualizerCondition pyknoticSeqContinuousBoolPresheaf.{u} := by
  intro hEq
  have _ : TotallyDisconnectedSpace (OnePoint ℕ) := onePoint_nat_totallyDisconnected
  have _ : TotallyDisconnectedSpace (ULift.{u} (OnePoint ℕ)) :=
    (@Homeomorph.ulift (OnePoint ℕ) _).symm.totallyDisconnectedSpace
  let S : Profinite.{u} := Profinite.of (ULift.{u} (OnePoint ℕ))
  let P : Stonean.{u} := gleasonCover S; let π : Stonean.toProfinite.obj P ⟶ S := gleasonCoverHom S
  have hSurj : Function.Surjective π := gleasonCoverHom_surjective S
  have hBij := (pyknoticEqualizerCondition_iff_surjDescent
    pyknoticSeqContinuousBoolPresheaf.{u}).mp hEq π hSurj
  let hBad : S → Bool := fun x ↦ match ULift.down x with
    | OnePoint.infty => true | OnePoint.some _ => false
  have hNotSeq : ¬ SeqContinuous hBad := by
    intro hSeq
    have hu : Filter.Tendsto (fun n : ℕ ↦ ULift.up (OnePoint.some n : OnePoint ℕ))
        Filter.atTop (nhds (ULift.up (OnePoint.infty : OnePoint ℕ))) := by
      have h1 : Filter.Tendsto (OnePoint.some : ℕ → OnePoint ℕ)
          Filter.atTop (nhds OnePoint.infty) := by
        rw [← Nat.cofinite_eq_atTop, ← Filter.cocompact_eq_cofinite,
          ← Filter.coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact (continuous_uliftUp.continuousAt.tendsto).comp h1
    exact Bool.false_ne_true (tendsto_nhds_unique (tendsto_const_nhds (x := false))
      ((hSeq hu).congr (fun _ ↦ rfl)))
  let fP : pyknoticSeqContinuousBoolPresheaf.{u}.obj ⟨Stonean.toProfinite.obj P⟩ :=
    ULift.up ⟨hBad ∘ π, stonean_seqContinuous_of_fun P (hBad ∘ π)⟩
  have hfPEq : pyknoticSeqContinuousBoolPresheaf.{u}.map (pullback.fst π π).op fP =
      pyknoticSeqContinuousBoolPresheaf.{u}.map (pullback.snd π π).op fP := by
    apply ULift.ext; apply Subtype.ext; funext z
    have hCond : π ((pullback.fst π π) z) = π ((pullback.snd π π) z) :=
      ConcreteCategory.congr_hom (@pullback.condition _ _ _ _ _ π π _) z
    change hBad (π ((pullback.fst π π) z)) = hBad (π ((pullback.snd π π) z))
    rw [hCond]
  obtain ⟨g, hg⟩ := hBij.2 ⟨fP, hfPEq⟩
  have hgEq : g.down.1 = hBad := funext fun s ↦ by
    obtain ⟨p, rfl⟩ := hSurj s; exact congr_fun (congr_arg (fun y ↦ y.1.down.1) hg) p
  exact hNotSeq (hgEq ▸ g.down.2)

/-- `pyknoticSeqContinuousBoolPresheaf` is not a pyknotic sheaf, demonstrating that finite
product preservation alone does not imply the pyknotic sheaf condition. -/
theorem pyknoticSeqContinuousBoolPresheaf_not_isPyknoticSheaf :
    ¬ IsPyknoticSheaf pyknoticSeqContinuousBoolPresheaf.{u} :=
  fun h ↦ pyknoticSeqContinuousBoolPresheaf_not_equalizerCondition
    ((pyknoticSheaf_iff_finiteCoprod_surjDescent _).mp h).2

end PaperLib.Condensed.PyknoticSixFunctors

end
