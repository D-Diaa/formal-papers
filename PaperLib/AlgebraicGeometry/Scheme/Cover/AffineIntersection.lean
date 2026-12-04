/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace
public import TauCeti.AlgebraicGeometry.Scheme.LocallyDirected

import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Gluing.Separated
import TauCeti.AlgebraicGeometry.Modules.Tilde.Hartogs
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Affine-Intersection Covers, Affine Diagonals, and Separatedness

This module develops relative and absolute affine diagonals of scheme morphisms and schemes,
indexed pre-`0`-hypercovers with affine intersections, automatic affineness of higher Čech overlaps
and affine base changes without ambient diagonal hypotheses, Zariski open-cover criteria for affine
diagonal and separatedness, and the self-pushout / punctured-plane separation hierarchy. All results
are proved unconditionally under standard Lean axioms:

- `PaperLib.AlgebraicGeometry.HasAffineDiagonal` and
  `PaperLib.AlgebraicGeometry.Scheme.HasAffineDiagonal` define relative and absolute affine
  diagonals via `IsAffineHom (pullback.diagonal f)` and `HasAffineDiagonal (terminal.from X)`
  (equivalently `IsAffineHom (prod.lift (𝟙 X) (𝟙 X))`), firing Mathlib's `IsAffineOpen.inf`,
  `IsAffineOpen.iInf`, and `IsAffineOpen.biInf` via the synthesized
  `IsAffineHom (pullback.diagonal (terminal.from X))` instance.
- Permanence of `HasAffineDiagonal`, left cancellation, relative-absolute bridges, and affineness
  of `pullback a b` for morphisms from affine schemes.
- `PaperLib.CategoryTheory.PreZeroHypercover.HasAffineIntersections` for indexed families of affine
  schemes with affine pairwise overlaps: invariance under isomorphisms, `reindex`, and `shrink`,
  automatic affineness of overlap projections and triple Čech overlaps, and affine base change
  without ambient diagonal hypotheses on `X`.
- Open-cover characterizations `PaperLib.AlgebraicGeometry.hasAffineDiagonal_openCover_tfae` and
  `PaperLib.AlgebraicGeometry.isSeparated_iff_hasAffineIntersections_and_surjective_appTop`,
  self-pushout dichotomy on `pushout j j`, non-affineness of
  `TauCeti.puncturedAffineSpaceOpens R (Fin 2)` over nontrivial commutative rings, and rational
  glued examples `PaperLib.AlgebraicGeometry.doubledAffineLineRat` and
  `PaperLib.AlgebraicGeometry.doubledAffinePlaneRat`.

## Main definitions

- `PaperLib.AlgebraicGeometry.HasAffineDiagonal`,
  `PaperLib.AlgebraicGeometry.Scheme.HasAffineDiagonal`,
  `PaperLib.CategoryTheory.PreZeroHypercover.HasAffineIntersections`.
- `PaperLib.AlgebraicGeometry.puncturedAffineLineRatOpens`,
  `PaperLib.AlgebraicGeometry.doubledAffineLineRat`,
  `PaperLib.AlgebraicGeometry.doubledAffineLineRatInl`,
  `PaperLib.AlgebraicGeometry.doubledAffineLineRatInr`,
  `PaperLib.AlgebraicGeometry.doubledAffineLineRatOpenCover`.
- `PaperLib.AlgebraicGeometry.doubledAffinePlaneRat`,
  `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatInl`,
  `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatInr`,
  `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatOpenCover`.

## Main results

- `PaperLib.AlgebraicGeometry.hasAffineDiagonal_openCover_tfae`,
  `PaperLib.AlgebraicGeometry.isSeparated_iff_hasAffineIntersections_and_surjective_appTop`.
- `PaperLib.AlgebraicGeometry.hasAffineDiagonal_pushout_self_iff`,
  `PaperLib.AlgebraicGeometry.isSeparated_pushout_self_iff`,
  `PaperLib.AlgebraicGeometry.not_isAffine_puncturedAffineSpace_fin_two`,
  `PaperLib.AlgebraicGeometry.not_isSeparated_doubledAffineLineRat`,
  `PaperLib.AlgebraicGeometry.not_hasAffineDiagonal_doubledAffinePlaneRat`.

## References

- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §§2–5, ISBN 978-3-540-05113-8.
- [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. I, Exercise 3.6; Ch. II, §§2–4, ISBN 0-387-90244-9, MR463157.
- [The Stacks Project, Sections 26.14, 26.21, and 31.5 (Tags 01JA, 01KP, 01KW, 01L2,
  01P6)](https://stacks.math.columbia.edu).

## Tags

scheme, affine diagonal, affine intersection, hypercover, separated, punctured affine plane
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.PreZeroHypercover (empty singleton)

universe w w' u

namespace PaperLib

namespace AlgebraicGeometry

/-! ### Relative and absolute morphisms with affine diagonal -/

private lemma respectsIso_isAffineHom : MorphismProperty.RespectsIso @IsAffineHom.{u} := by
  apply MorphismProperty.RespectsIso.mk <;> intro X Y Z e f hf
  · have h : IsAffineHom f := hf; infer_instance
  · have h : IsAffineHom f := hf; infer_instance

private lemma isZariskiLocalAtTarget_isAffineHom :
    IsZariskiLocalAtTarget @IsAffineHom.{u} := by
  have := respectsIso_isAffineHom.{u}
  refine IsZariskiLocalAtTarget.mk'
    (fun f U hf ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @IsAffineHom.{u}) (isPullback_morphismRestrict f U).flip hf)
    (fun {X Y} f ι U hU H ↦ isAffineHom_of_forall_exists_isAffineOpen f fun y ↦ ?_)
  have hy_top : y ∈ (⊤ : Y.Opens) := trivial
  rw [← hU, Opens.mem_iSup] at hy_top
  obtain ⟨i, hyi⟩ := hy_top
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hW_le⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyi (U i).isOpen
  have hWU : W ≤ U i := hW_le
  have hWi : IsAffineOpen ((U i).ι ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (U i).ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWU]
    exact hW
  have hpre : IsAffineOpen ((f ∣_ U i) ⁻¹ᵁ ((U i).ι ⁻¹ᵁ W)) :=
    @IsAffineOpen.preimage _ _ _ hWi (f ∣_ U i) (H i)
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (f ⁻¹ᵁ U i).ι,
    ← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (f.preimage_mono hWU)] at hpre
  exact ⟨W, hyW, hW, hpre⟩

/-- A morphism of schemes `f : X ⟶ S` has affine diagonal if `pullback.diagonal f` is affine. -/
@[mk_iff]
class HasAffineDiagonal {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- The diagonal morphism `pullback.diagonal f` of a morphism with affine diagonal is affine. -/
  isAffineHom_diagonal : IsAffineHom (pullback.diagonal f) := by infer_instance

attribute [scoped instance] HasAffineDiagonal.isAffineHom_diagonal

/-- As a morphism property on `Scheme`, `HasAffineDiagonal` is `(@IsAffineHom).diagonal`. -/
theorem hasAffineDiagonal_eq_diagonal_isAffineHom :
    @HasAffineDiagonal.{u} = MorphismProperty.diagonal @IsAffineHom.{u} := by
  ext X S f; exact ⟨fun h ↦ h.isAffineHom_diagonal, fun h ↦ ⟨h⟩⟩

namespace HasAffineDiagonal

/-- Separated morphisms (hence affine morphisms and monomorphisms) have affine diagonal. -/
instance (priority := 900) of_isSeparated {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    HasAffineDiagonal f where

/-- Every morphism of schemes with affine diagonal is quasi-separated. -/
scoped instance (priority := 900) quasiSeparated {X S : Scheme.{u}} (f : X ⟶ S)
    [HasAffineDiagonal f] : QuasiSeparated f where

/-- Having affine diagonal is invariant under left and right composition with isomorphisms. -/
instance respectsIso : MorphismProperty.RespectsIso @HasAffineDiagonal.{u} := by
  apply MorphismProperty.RespectsIso.mk <;> intro X Y Z e f hf
  · have h : HasAffineDiagonal f := hf
    have hcomp : IsAffineHom (e.hom ≫ pullback.diagonal f) := inferInstance
    rw [pullback.comp_diagonal] at hcomp
    exact ⟨@IsAffineHom.of_comp _ _ _ _ _ hcomp inferInstance⟩
  · have h : HasAffineDiagonal f := hf; refine ⟨?_⟩; rw [pullback.diagonal_comp]; infer_instance

/-- The class of scheme morphisms with affine diagonal is closed under composition. -/
instance isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @HasAffineDiagonal.{u} where
  comp_mem f g hf hg := by
    have := respectsIso_isAffineHom.{u}
    have : MorphismProperty.IsStableUnderComposition @IsAffineHom.{u} :=
      (inferInstance :
        MorphismProperty.IsMultiplicative @IsAffineHom.{u}).toIsStableUnderComposition
    have h := MorphismProperty.diagonal_isStableUnderComposition (P := @IsAffineHom.{u})
    exact ⟨h.comp_mem f g hf.isAffineHom_diagonal hg.isAffineHom_diagonal⟩

/-- The composition of two morphisms with affine diagonal has affine diagonal. -/
instance comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasAffineDiagonal f] [HasAffineDiagonal g] : HasAffineDiagonal (f ≫ g) :=
  MorphismProperty.IsStableUnderComposition.comp_mem (P := @HasAffineDiagonal.{u}) f g ‹_› ‹_›

/-- Morphisms with affine diagonal form a multiplicative morphism property on `Scheme`. -/
instance isMultiplicative : MorphismProperty.IsMultiplicative @HasAffineDiagonal.{u} where
  id_mem _ := inferInstance

/-- Having affine diagonal is stable under arbitrary base change of schemes. -/
instance isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @HasAffineDiagonal.{u} where
  of_isPullback hp hf := by
    have := respectsIso_isAffineHom.{u}
    have h := MorphismProperty.IsStableUnderBaseChange.diagonal (P := @IsAffineHom.{u})
    exact ⟨h.of_isPullback hp hf.isAffineHom_diagonal⟩

/-- First projection of a pullback along a morphism with affine diagonal has affine diagonal. -/
instance pullback_fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [HasAffineDiagonal g] :
    HasAffineDiagonal (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @HasAffineDiagonal.{u}) (IsPullback.of_hasPullback f g).flip ‹_›

/-- Second projection of a pullback along a morphism with affine diagonal has affine diagonal. -/
instance pullback_snd {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [HasAffineDiagonal f] :
    HasAffineDiagonal (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @HasAffineDiagonal.{u}) (IsPullback.of_hasPullback f g) ‹_›

/-- Having affine diagonal is Zariski-local on the target. -/
instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @HasAffineDiagonal.{u} := by
  let P : MorphismProperty Scheme.{u} := fun _ _ g ↦ IsAffineHom g
  have : MorphismProperty.RespectsIso P := respectsIso_isAffineHom.{u}
  have : IsZariskiLocalAtTarget P := isZariskiLocalAtTarget_isAffineHom.{u}
  have hdiag : IsZariskiLocalAtTarget P.diagonal := inferInstance
  refine IsZariskiLocalAtTarget.mk'
    (fun f U hf ↦ ⟨@IsZariskiLocalAtTarget.restrict _ hdiag _ _ f hf.isAffineHom_diagonal U⟩)
    (fun f ι U hU H ↦ ⟨IsZariskiLocalAtTarget.of_iSup_eq_top (P := P.diagonal)
      U hU fun i ↦ (H i).isAffineHom_diagonal⟩)

/-- Restriction of a morphism with affine diagonal over a target open subscheme has affine
diagonal. -/
instance restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [HasAffineDiagonal f] :
    HasAffineDiagonal (f ∣_ V) :=
  IsZariskiLocalAtTarget.restrict (P := @HasAffineDiagonal.{u}) ‹_› V

/-- Left cancellation: if `f ≫ g` has affine diagonal, then `f` has affine diagonal. -/
theorem of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [HasAffineDiagonal (f ≫ g)] :
    HasAffineDiagonal f := by
  have h : IsAffineHom (pullback.diagonal (f ≫ g)) := inferInstance
  rw [pullback.diagonal_comp] at h
  exact ⟨@IsAffineHom.of_comp _ _ _ _ _ h inferInstance⟩

/-- When `g` has affine diagonal, `f ≫ g` has affine diagonal if and only if `f` does. -/
theorem comp_iff {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} [HasAffineDiagonal g] :
    HasAffineDiagonal (f ≫ g) ↔ HasAffineDiagonal f :=
  ⟨fun _ ↦ of_comp f g, fun _ ↦ inferInstance⟩

/-- `HasAffineDiagonal` satisfies `MorphismProperty.HasOfPostcompProperty` against `⊤`. -/
instance hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty @HasAffineDiagonal.{u} ⊤ where
  of_postcomp f g _ _ := of_comp f g

end HasAffineDiagonal

/-- A scheme `X` has affine diagonal if `terminal.from X : X ⟶ ⊤_ Scheme` has affine diagonal. -/
@[mk_iff]
protected class Scheme.HasAffineDiagonal (X : Scheme.{u}) : Prop where
  /-- The structure morphism to the terminal scheme has affine diagonal. -/
  hasAffineDiagonal_terminal_from :
      PaperLib.AlgebraicGeometry.HasAffineDiagonal (terminal.from X) := by
    infer_instance

attribute [instance] Scheme.HasAffineDiagonal.hasAffineDiagonal_terminal_from

/-- A scheme `X` has affine diagonal iff `prod.lift (𝟙 X) (𝟙 X) : X ⟶ X ⨯ X` is affine. -/
theorem Scheme.hasAffineDiagonal_iff_isAffineHom_prod_lift {X : Scheme.{u}} :
    Scheme.HasAffineDiagonal X ↔ IsAffineHom (prod.lift (𝟙 X) (𝟙 X)) := by
  have hfac : prod.lift (𝟙 X) (𝟙 X) =
      pullback.diagonal (terminal.from X) ≫ (prodIsoPullback X X).inv := by
    apply Limits.prod.hom_ext <;> simp
  rw [hfac, IsAffineHom.comp_iff]
  exact ⟨fun h ↦ h.hasAffineDiagonal_terminal_from.isAffineHom_diagonal, fun h ↦ ⟨⟨h⟩⟩⟩

/-- On a scheme `X` with affine diagonal, `prod.lift (𝟙 X) (𝟙 X)` is an affine morphism. -/
scoped instance Scheme.instIsAffineHomProdLiftId {X : Scheme.{u}} [Scheme.HasAffineDiagonal X] :
    IsAffineHom (prod.lift (𝟙 X) (𝟙 X)) :=
  Scheme.hasAffineDiagonal_iff_isAffineHom_prod_lift.mp ‹_›

namespace Scheme.HasAffineDiagonal

/-- Every separated scheme (in particular, every affine scheme) has affine diagonal. -/
instance (priority := 900) of_isSeparated {X : Scheme.{u}} [X.IsSeparated] :
    Scheme.HasAffineDiagonal X where

/-- Every scheme with affine diagonal has a quasi-separated underlying topological space. -/
scoped instance (priority := low) quasiSeparatedSpace {X : Scheme.{u}}
    [Scheme.HasAffineDiagonal X] :
    QuasiSeparatedSpace X :=
  have : QuasiSeparated (terminal.from X) :=
    PaperLib.AlgebraicGeometry.HasAffineDiagonal.quasiSeparated _
  quasiSeparatedSpace_of_quasiSeparated (terminal.from X)

/-- Every morphism out of a scheme with affine diagonal has affine diagonal. -/
instance (priority := 900) hasAffineDiagonal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Scheme.HasAffineDiagonal X] : PaperLib.AlgebraicGeometry.HasAffineDiagonal f := by
  have h : PaperLib.AlgebraicGeometry.HasAffineDiagonal (f ≫ terminal.from Y) := by
    rw [terminal.comp_from]; infer_instance
  exact PaperLib.AlgebraicGeometry.HasAffineDiagonal.of_comp f (terminal.from Y)

/-- If `f : X ⟶ S` and `S` have affine diagonal, then `X` has affine diagonal. -/
theorem of_hasAffineDiagonal {X S : Scheme.{u}} (f : X ⟶ S)
    [PaperLib.AlgebraicGeometry.HasAffineDiagonal f] [Scheme.HasAffineDiagonal S] :
    Scheme.HasAffineDiagonal X :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

end Scheme.HasAffineDiagonal

/-- Over `S` with affine diagonal, `HasAffineDiagonal f ↔ Scheme.HasAffineDiagonal X`. -/
theorem hasAffineDiagonal_iff_scheme {X S : Scheme.{u}} [Scheme.HasAffineDiagonal S]
    (f : X ⟶ S) : HasAffineDiagonal f ↔ Scheme.HasAffineDiagonal X :=
  ⟨fun _ ↦ Scheme.HasAffineDiagonal.of_hasAffineDiagonal f, fun _ ↦ inferInstance⟩

/-- If `f : X ⟶ S` has affine diagonal over affine `S`, then `pullback a b` is affine for any
morphisms `a : U ⟶ X` and `b : V ⟶ X` from affine schemes `U` and `V`. -/
theorem isAffine_pullback_of_hasAffineDiagonal {X S U V : Scheme.{u}} (f : X ⟶ S)
    [HasAffineDiagonal f] [IsAffine S] (a : U ⟶ X) (b : V ⟶ X) [IsAffine U] [IsAffine V] :
    IsAffine (pullback a b) :=
  IsAffine.of_isPullback (pullback_map_diagonal_isPullback a b f).flip

/-- On a scheme `X` with affine diagonal, `pullback a b` is affine for any morphisms `a : U ⟶ X`
and `b : V ⟶ X` from affine schemes `U` and `V`. -/
theorem isAffine_pullback_of_isAffine {X U V : Scheme.{u}} [Scheme.HasAffineDiagonal X]
    (a : U ⟶ X) (b : V ⟶ X) [IsAffine U] [IsAffine V] : IsAffine (pullback a b) :=
  isAffine_pullback_of_hasAffineDiagonal (terminal.from X) a b

end AlgebraicGeometry

/-! ### Indexed families with affine intersections and higher Čech overlaps -/

namespace CategoryTheory.PreZeroHypercover

open PaperLib.AlgebraicGeometry

section DefsAndInvariance
variable {X : Scheme.{u}}

/-- A pre-`0`-hypercover `𝒰` of `X` has affine intersections if every leg `𝒰.X i` is affine and
every pairwise fiber product `pullback (𝒰.f i) (𝒰.f j)` over `X` is an affine scheme. -/
@[expose]
def HasAffineIntersections (𝒰 : PreZeroHypercover.{w} X) : Prop :=
  (∀ i : 𝒰.I₀, IsAffine (𝒰.X i)) ∧ ∀ i j : 𝒰.I₀, IsAffine (pullback (𝒰.f i) (𝒰.f j))

/-- Definitional unfolding of `PreZeroHypercover.HasAffineIntersections`. -/
theorem hasAffineIntersections_def (𝒰 : PreZeroHypercover.{w} X) :
    HasAffineIntersections 𝒰 =
      ((∀ i : 𝒰.I₀, IsAffine (𝒰.X i)) ∧ ∀ i j : 𝒰.I₀, IsAffine (pullback (𝒰.f i) (𝒰.f j))) :=
  rfl

/-- Logical characterization of `PreZeroHypercover.HasAffineIntersections`. -/
@[grind =]
theorem hasAffineIntersections_iff {𝒰 : PreZeroHypercover.{w} X} :
    HasAffineIntersections 𝒰 ↔
      (∀ i : 𝒰.I₀, IsAffine (𝒰.X i)) ∧ ∀ i j : 𝒰.I₀, IsAffine (pullback (𝒰.f i) (𝒰.f j)) :=
  Iff.rfl

/-- Every component scheme `𝒰.X i` of a family with affine intersections is affine. -/
theorem HasAffineIntersections.isAffine_X {𝒰 : PreZeroHypercover.{w} X}
    (h𝒰 : HasAffineIntersections 𝒰) (i : 𝒰.I₀) : IsAffine (𝒰.X i) := h𝒰.1 i

/-- Every pairwise overlap `pullback (𝒰.f i) (𝒰.f j)` of an affine-intersection family is
affine. -/
theorem HasAffineIntersections.isAffine_pullback {𝒰 : PreZeroHypercover.{w} X}
    (h𝒰 : HasAffineIntersections 𝒰) (i j : 𝒰.I₀) :
    IsAffine (pullback (𝒰.f i) (𝒰.f j)) := h𝒰.2 i j

/-- The empty family `PreZeroHypercover.empty X` vacuously has affine intersections. -/
@[simp]
theorem hasAffineIntersections_empty (X : Scheme.{u}) :
    HasAffineIntersections (empty.{w} X) := ⟨fun i ↦ i.elim, fun i ↦ i.elim⟩

/-- A singleton family `singleton u` has affine intersections iff `U` and `pullback u u` are
affine. -/
@[grind =]
theorem hasAffineIntersections_singleton_iff {U : Scheme.{u}} (u : U ⟶ X) :
    HasAffineIntersections (singleton.{w} u) ↔ IsAffine U ∧ IsAffine (pullback u u) :=
  ⟨fun h ↦ ⟨h.1 PUnit.unit, h.2 PUnit.unit PUnit.unit⟩, fun h ↦ ⟨fun _ ↦ h.1, fun _ _ ↦ h.2⟩⟩

/-- A singleton family `(u : U ⟶ X)` given by a monomorphism from an affine scheme `U` has affine
intersections over an arbitrary scheme `X` (without assuming `X` has affine diagonal). -/
theorem hasAffineIntersections_singleton_of_mono {U : Scheme.{u}} (u : U ⟶ X) [Mono u]
    [IsAffine U] : HasAffineIntersections (singleton.{w} u) :=
  (hasAffineIntersections_singleton_iff u).mpr ⟨‹_›, .of_isIso (pullback.fst u u)⟩

/-- Componentwise isomorphic refinements pull `HasAffineIntersections` back across universes. -/
theorem HasAffineIntersections.of_hom_isIso {𝒰 : PreZeroHypercover.{w} X}
    {𝒱 : PreZeroHypercover.{w'} X} (h𝒱 : HasAffineIntersections 𝒱) (φ : 𝒰.Hom 𝒱)
    [∀ i, IsIso (φ.h₀ i)] : HasAffineIntersections 𝒰 := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h := h𝒱.isAffine_X (φ.s₀ i); exact .of_isIso (φ.h₀ i)
  · have h := h𝒱.isAffine_pullback (φ.s₀ i) (φ.s₀ j)
    exact .of_isIso (pullback.map (𝒰.f i) (𝒰.f j) (𝒱.f (φ.s₀ i)) (𝒱.f (φ.s₀ j))
      (φ.h₀ i) (φ.h₀ j) (𝟙 X) (by simp) (by simp))

/-- `HasAffineIntersections` is invariant under isomorphism of pre-`0`-hypercovers. -/
theorem hasAffineIntersections_congr {𝒰 𝒱 : PreZeroHypercover.{w} X} (e : 𝒰 ≅ 𝒱) :
    HasAffineIntersections 𝒰 ↔ HasAffineIntersections 𝒱 :=
  ⟨fun h ↦ h.of_hom_isIso e.inv, fun h ↦ h.of_hom_isIso e.hom⟩

/-- Restricting the index type preserves `HasAffineIntersections`. -/
theorem HasAffineIntersections.restrictIndex {𝒰 : PreZeroHypercover.{w} X}
    (h𝒰 : HasAffineIntersections 𝒰) {ι : Type w'} (g : ι → 𝒰.I₀) :
    HasAffineIntersections (𝒰.restrictIndex g) :=
  ⟨fun i ↦ h𝒰.isAffine_X (g i), fun i j ↦ h𝒰.isAffine_pullback (g i) (g j)⟩

/-- Reindexing along an equivalence `e : ι ≃ 𝒰.I₀` preserves `HasAffineIntersections`. -/
@[simp, grind =]
theorem hasAffineIntersections_reindex_iff {𝒰 : PreZeroHypercover.{w} X} {ι : Type w'}
    (e : ι ≃ 𝒰.I₀) : HasAffineIntersections (𝒰.reindex e) ↔ HasAffineIntersections 𝒰 := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun h ↦ h.restrictIndex e⟩
  · obtain ⟨i, rfl⟩ := e.surjective i; exact h.isAffine_X i
  · obtain ⟨i, rfl⟩ := e.surjective i; obtain ⟨j, rfl⟩ := e.surjective j
    exact h.isAffine_pullback i j

/-- Deduplicating `𝒰` via `PreZeroHypercover.shrink` preserves `HasAffineIntersections`. -/
@[simp, grind =]
theorem hasAffineIntersections_shrink_iff {𝒰 : PreZeroHypercover.{w} X} :
    HasAffineIntersections 𝒰.shrink ↔ HasAffineIntersections 𝒰 := by
  have hto (i : 𝒰.I₀) : IsIso (𝒰.toShrink.h₀ i) := inferInstanceAs (IsIso (𝟙 (𝒰.X i)))
  let φ : 𝒰.shrink.Hom 𝒰 :=
    { s₀ := fun i ↦ (Presieve.ofArrows_surj _ _ i.2).choose
      h₀ := fun i ↦ eqToHom (Presieve.ofArrows_surj _ _ i.2).choose_spec.1.symm
      w₀ := fun i ↦ (Presieve.ofArrows_surj _ _ i.2).choose_spec.2.symm }
  have hfrom (i : 𝒰.shrink.I₀) : IsIso (φ.h₀ i) :=
    inferInstanceAs (IsIso (eqToHom (Presieve.ofArrows_surj _ _ i.2).choose_spec.1.symm))
  exact ⟨fun h ↦ h.of_hom_isIso 𝒰.toShrink, fun h ↦ h.of_hom_isIso φ⟩

/-- On a scheme `X` with affine diagonal, every indexed family from affine schemes has affine
intersections. -/
theorem hasAffineIntersections_of_hasAffineDiagonal [Scheme.HasAffineDiagonal X]
    (𝒰 : PreZeroHypercover.{w} X) [∀ i, IsAffine (𝒰.X i)] : HasAffineIntersections 𝒰 :=
  ⟨inferInstance, fun i j ↦ isAffine_pullback_of_isAffine (𝒰.f i) (𝒰.f j)⟩

end DefsAndInvariance

section HigherCechAndBaseChange
variable {X : Scheme.{u}} {𝒰 : PreZeroHypercover.{w} X}

/-- First overlap projections `U_i ×_X U_j ⟶ U_i` of an affine-intersection family are affine. -/
theorem HasAffineIntersections.isAffineHom_pullback_fst (h𝒰 : HasAffineIntersections 𝒰)
    (i j : 𝒰.I₀) : IsAffineHom (pullback.fst (𝒰.f i) (𝒰.f j)) := by
  have h1 := h𝒰.isAffine_X i; have h2 := h𝒰.isAffine_pullback i j; infer_instance

/-- Second overlap projections `U_i ×_X U_j ⟶ U_j` of an affine-intersection family are affine. -/
theorem HasAffineIntersections.isAffineHom_pullback_snd (h𝒰 : HasAffineIntersections 𝒰)
    (i j : 𝒰.I₀) : IsAffineHom (pullback.snd (𝒰.f i) (𝒰.f j)) := by
  have h1 := h𝒰.isAffine_X j; have h2 := h𝒰.isAffine_pullback i j; infer_instance

/-- Over an arbitrary scheme `X`, if `𝒰` has affine intersections then every middle-glued triple
overlap `(U_i ×_X U_j) ×_{U_j} (U_j ×_X U_k)` is an affine scheme. -/
theorem HasAffineIntersections.isAffine_triplePullback_mid (h𝒰 : HasAffineIntersections 𝒰)
    (i j k : 𝒰.I₀) :
    IsAffine (pullback (pullback.snd (𝒰.f i) (𝒰.f j)) (pullback.fst (𝒰.f j) (𝒰.f k))) := by
  have h1 := h𝒰.isAffineHom_pullback_snd i j; have h2 := h𝒰.isAffine_pullback j k; infer_instance

/-- Over an arbitrary scheme `X`, if `𝒰` has affine intersections then every left-associated
triple overlap `(U_i ×_X U_j) ×_X U_k` is an affine scheme. -/
theorem HasAffineIntersections.isAffine_triplePullback_left (h𝒰 : HasAffineIntersections 𝒰)
    (i j k : 𝒰.I₀) :
    IsAffine (pullback (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) (𝒰.f k)) := by
  have h := h𝒰.isAffine_triplePullback_mid i j k
  let e : pullback (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) (𝒰.f k) ≅
      pullback (pullback.snd (𝒰.f i) (𝒰.f j)) (pullback.fst (𝒰.f j) (𝒰.f k)) :=
    pullback.congrHom (pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)) rfl ≪≫
      (pullbackRightPullbackFstIso (𝒰.f j) (𝒰.f k) (pullback.snd (𝒰.f i) (𝒰.f j))).symm
  exact .of_isIso e.hom

/-- Over an arbitrary scheme `X`, if `𝒰` has affine intersections then every right-associated
triple overlap `U_i ×_X (U_j ×_X U_k)` is an affine scheme. -/
theorem HasAffineIntersections.isAffine_triplePullback_right (h𝒰 : HasAffineIntersections 𝒰)
    (i j k : 𝒰.I₀) :
    IsAffine (pullback (𝒰.f i) (pullback.fst (𝒰.f j) (𝒰.f k) ≫ 𝒰.f j)) := by
  have h := h𝒰.isAffine_triplePullback_left j k i; exact .of_isIso (pullbackSymmetry _ _).hom

/-- Base change of an affine-intersection family along any affine morphism `g : Y ⟶ X` via
`PreZeroHypercover.pullback₁` has affine intersections (without assuming `X` has affine
diagonal). -/
theorem HasAffineIntersections.pullback₁ (h𝒰 : HasAffineIntersections 𝒰) {Y : Scheme.{u}}
    (g : Y ⟶ X) [IsAffineHom g] : HasAffineIntersections (𝒰.pullback₁ g) := by
  refine ⟨fun (i : 𝒰.I₀) ↦ ?_, fun (i j : 𝒰.I₀) ↦ ?_⟩
  · have h := h𝒰.isAffine_X i; exact inferInstanceAs (IsAffine (pullback g (𝒰.f i)))
  · have h := h𝒰.isAffine_pullback j i
    have hg' : IsAffineHom (pullback.snd g (𝒰.f j)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @IsAffineHom.{u}) (IsPullback.of_hasPullback g (𝒰.f j)) ‹_›
    let e : pullback (pullback.fst g (𝒰.f i)) (pullback.fst g (𝒰.f j)) ≅
        pullback (pullback.snd g (𝒰.f j)) (pullback.fst (𝒰.f j) (𝒰.f i)) :=
      pullbackSymmetry _ _ ≪≫
        pullbackRightPullbackFstIso g (𝒰.f i) (pullback.fst g (𝒰.f j)) ≪≫
        pullback.congrHom (pullback.condition (f := g) (g := 𝒰.f j)) rfl ≪≫
        (pullbackRightPullbackFstIso (𝒰.f j) (𝒰.f i) (pullback.snd g (𝒰.f j))).symm
    have hiso : IsIso e.hom := inferInstance
    have haff : IsAffine (pullback (pullback.snd g (𝒰.f j)) (pullback.fst (𝒰.f j) (𝒰.f i))) :=
      inferInstance
    exact @IsAffine.of_isIso _ _ e.hom hiso haff

/-- Base change of an affine-intersection family along any affine morphism `g : Y ⟶ X` via
`PreZeroHypercover.pullback₂` has affine intersections (without assuming `X` has affine
diagonal). -/
theorem HasAffineIntersections.pullback₂ (h𝒰 : HasAffineIntersections 𝒰) {Y : Scheme.{u}}
    (g : Y ⟶ X) [IsAffineHom g] : HasAffineIntersections (𝒰.pullback₂ g) :=
  (hasAffineIntersections_congr (𝒰.pullbackIso g)).mp (h𝒰.pullback₁ g)

end HigherCechAndBaseChange
end CategoryTheory.PreZeroHypercover

/-! ### Open-cover characterizations of affine diagonal and separatedness -/

namespace AlgebraicGeometry

open PaperLib.CategoryTheory

section OpenCoverCriteria

private theorem hasAffineDiagonal_of_hasAffineIntersections_openCover {X S : Scheme.{u}}
    (f : X ⟶ S) [IsAffine S] (𝒰 : Scheme.OpenCover.{w} X)
    (h𝒰 : PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover) :
    HasAffineDiagonal f := by
  let 𝒱 : X.OpenCover := 𝒰.ulift
  let 𝒲 := Scheme.Pullback.openCoverOfLeftRight 𝒱 𝒱 f f
  refine ⟨@IsZariskiLocalAtTarget.of_openCover _ isZariskiLocalAtTarget_isAffineHom.{u}
    _ _ (pullback.diagonal f) 𝒲 fun ⟨x, y⟩ ↦ ?_⟩
  have hpb := pullback_map_diagonal_isPullback (𝒱.f x) (𝒱.f y) f
  have hx : IsAffine (𝒱.X x) := h𝒰.isAffine_X (𝒰.idx x)
  have hy : IsAffine (𝒱.X y) := h𝒰.isAffine_X (𝒰.idx y)
  have hxy : IsAffine (pullback (𝒱.f x) (𝒱.f y)) := h𝒰.isAffine_pullback (𝒰.idx x) (𝒰.idx y)
  have hS : IsAffine (pullback (𝒱.f x ≫ f) (𝒱.f y ≫ f)) := inferInstance
  change IsAffineHom (pullback.snd (pullback.diagonal f)
    (pullback.map (𝒱.f x ≫ f) (𝒱.f y ≫ f) f f (𝒱.f x) (𝒱.f y) (𝟙 S) (by simp) (by simp)))
  rw [← hpb.isoPullback_inv_snd]; infer_instance

/-- **Open-cover characterization of affine diagonal.** For `f : X ⟶ S` into an affine scheme `S`
and any Zariski open cover `𝒰 : Scheme.OpenCover.{w} X` by affine schemes, `(1)` `HasAffineDiagonal
f`, `(2)` `Scheme.HasAffineDiagonal X`, `(3)` `pullback a b` is affine for all affine `U, V` and
`a : U ⟶ X`, `b : V ⟶ X`, and `(4)` `𝒰` has affine intersections are equivalent. -/
theorem hasAffineDiagonal_openCover_tfae {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S]
    (𝒰 : Scheme.OpenCover.{w} X) [∀ i, IsAffine (𝒰.X i)] :
    List.TFAE [HasAffineDiagonal f, Scheme.HasAffineDiagonal X,
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : U ⟶ X) (b : V ⟶ X),
        IsAffine (pullback a b),
      PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover] := by
  tfae_have 1 → 2 := fun _ ↦ Scheme.HasAffineDiagonal.of_hasAffineDiagonal f
  tfae_have 2 → 3 := fun _ _ _ _ _ a b ↦ isAffine_pullback_of_isAffine a b
  tfae_have 3 → 4 := fun h ↦ ⟨inferInstance, fun i j ↦ h (𝒰.f i) (𝒰.f j)⟩
  tfae_have 4 → 1 := hasAffineDiagonal_of_hasAffineIntersections_openCover f 𝒰
  tfae_finish

/-- Over an affine base `S`, `f : X ⟶ S` has affine diagonal iff `𝒰` has affine intersections. -/
theorem hasAffineDiagonal_iff_hasAffineIntersections_openCover {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] (𝒰 : Scheme.OpenCover.{w} X) [∀ i, IsAffine (𝒰.X i)] :
    HasAffineDiagonal f ↔ PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover :=
  (hasAffineDiagonal_openCover_tfae f 𝒰).out 1 4

/-- A scheme `X` has affine diagonal iff a given affine open cover `𝒰` has affine intersections. -/
theorem Scheme.hasAffineDiagonal_iff_hasAffineIntersections_openCover {X : Scheme.{u}}
    (𝒰 : Scheme.OpenCover.{w} X) [∀ i, IsAffine (𝒰.X i)] :
    Scheme.HasAffineDiagonal X ↔
      PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover :=
  (hasAffineDiagonal_openCover_tfae (terminal.from X) 𝒰).out 2 4

/-- A scheme `X` has affine diagonal iff `pullback a b` is affine for all `a : U ⟶ X`, `b : V ⟶ X`
from affine schemes. -/
theorem Scheme.hasAffineDiagonal_iff_forall_isAffine_pullback {X : Scheme.{u}} :
    Scheme.HasAffineDiagonal X ↔
      ∀ ⦃U V : Scheme.{u}⦄ [IsAffine U] [IsAffine V] (a : U ⟶ X) (b : V ⟶ X),
        IsAffine (pullback a b) :=
  (hasAffineDiagonal_openCover_tfae (terminal.from X) X.affineCover).out 2 3

/-- **Global-section surjectivity criterion for separatedness.** Over an affine base `S` and any
affine Zariski open cover `𝒰 : Scheme.OpenCover.{w} X`, `f : X ⟶ S` is separated iff `𝒰` has
affine intersections and `(pullback.mapDesc (𝒰.f i) (𝒰.f j) f).appTop` is surjective for all
`i, j : 𝒰.I₀`. -/
theorem isSeparated_iff_hasAffineIntersections_and_surjective_appTop {X S : Scheme.{u}}
    (f : X ⟶ S) [IsAffine S] (𝒰 : Scheme.OpenCover.{w} X) [∀ i, IsAffine (𝒰.X i)] :
    IsSeparated f ↔ PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover ∧
      ∀ i j : 𝒰.I₀, Function.Surjective (pullback.mapDesc (𝒰.f i) (𝒰.f j) f).appTop := by
  refine ⟨fun _ ↦ ⟨(hasAffineDiagonal_iff_hasAffineIntersections_openCover f 𝒰).mp inferInstance,
    fun i j ↦ ?_⟩, fun ⟨h𝒰, hsurj⟩ ↦ ?_⟩
  · have hS : IsAffine (pullback (𝒰.f i ≫ f) (𝒰.f j ≫ f)) := inferInstance
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine
      (pullback.mapDesc (𝒰.f i) (𝒰.f j) f)).2
  · let 𝒱 : X.OpenCover := 𝒰.ulift
    have hX (x : 𝒱.I₀) : IsAffine (𝒱.X x) := h𝒰.isAffine_X (𝒰.idx x)
    have hsep (x : 𝒱.I₀) : IsSeparated (𝒱.f x ≫ f) := inferInstance
    refine IsSeparated.of_openCover f 𝒱 fun x y _ ↦ ?_
    have hxy : IsAffine (pullback (𝒱.f x) (𝒱.f y)) := h𝒰.isAffine_pullback (𝒰.idx x) (𝒰.idx y)
    have hS : IsAffine (pullback (𝒱.f x ≫ f) (𝒱.f y ≫ f)) := inferInstance
    exact IsClosedImmersion.of_surjective_of_isAffine
      (pullback.mapDesc (𝒱.f x) (𝒱.f y) f) (hsurj (𝒰.idx x) (𝒰.idx y))

/-- **Absolute open-cover criterion for separated schemes.** For any Zariski open cover
`𝒰 : Scheme.OpenCover.{w} X` by affine schemes, `X` is separated iff `𝒰` has affine intersections
and `(pullback.mapDesc (𝒰.f i) (𝒰.f j) (terminal.from X)).appTop` is surjective for all `i, j`. -/
theorem Scheme.isSeparated_iff_hasAffineIntersections_and_surjective_appTop {X : Scheme.{u}}
    (𝒰 : Scheme.OpenCover.{w} X) [∀ i, IsAffine (𝒰.X i)] :
    X.IsSeparated ↔ PreZeroHypercover.HasAffineIntersections 𝒰.toPreZeroHypercover ∧
      ∀ i j : 𝒰.I₀,
        Function.Surjective (pullback.mapDesc (𝒰.f i) (𝒰.f j) (terminal.from X)).appTop :=
  (Scheme.isSeparated_iff (X := X)).trans
    (PaperLib.AlgebraicGeometry.isSeparated_iff_hasAffineIntersections_and_surjective_appTop
      (terminal.from X) 𝒰)

end OpenCoverCriteria

/-! ### Self-pushout dichotomy, the punctured affine plane, and separation of the hierarchy -/

section SelfPushoutDichotomy
variable {U Y : Scheme.{u}} [IsAffine Y] (j : U ⟶ Y) [IsOpenImmersion j]

private lemma isAffine_charts_pushoutOpenCover_self (b : (Scheme.pushoutOpenCover j j).I₀) :
    IsAffine ((Scheme.pushoutOpenCover j j).X b) := by
  cases b <;> exact inferInstanceAs (IsAffine Y)

/-- For an affine scheme `Y` and an open immersion `j : U ⟶ Y`, the two-chart pushout open cover
`Scheme.pushoutOpenCover j j` of `pushout j j` has affine intersections iff `U` is affine. -/
@[simp, grind =]
theorem hasAffineIntersections_pushoutOpenCover_self_iff :
    PreZeroHypercover.HasAffineIntersections (Scheme.pushoutOpenCover j j).toPreZeroHypercover ↔
      IsAffine U := by
  let 𝒱 : CategoryTheory.PreZeroHypercover.{0} (pushout j j) :=
    { I₀ := Bool
      X := fun _ ↦ Y
      f := fun b ↦ match b with | false => pushout.inl j j | true => pushout.inr j j }
  let e : (Scheme.pushoutOpenCover j j).toPreZeroHypercover ≅ 𝒱 :=
    CategoryTheory.PreZeroHypercover.isoMk (Equiv.refl Bool)
      (fun b ↦ match b with | false => Iso.refl Y | true => Iso.refl Y)
      (fun b ↦ match b with
        | false => (Category.id_comp _).trans (Scheme.pushoutOpenCover_f_false j j).symm
        | true => (Category.id_comp _).trans (Scheme.pushoutOpenCover_f_true j j).symm)
  rw [PreZeroHypercover.hasAffineIntersections_congr e]
  refine ⟨fun h ↦ ?_, fun _ ↦ ⟨fun _ ↦ inferInstance, fun b₁ b₂ ↦ ?_⟩⟩
  · have hpb : IsAffine (pullback (pushout.inl j j) (pushout.inr j j)) :=
      h.isAffine_pullback false true
    exact .of_isIso (Scheme.isPullback_pushout_of_isOpenImmersion j j).isoPullback.hom
  · cases b₁ <;> cases b₂
    · exact .of_isIso (pullback.fst (pushout.inl j j) (pushout.inl j j))
    · exact .of_isIso (Scheme.isPullback_pushout_of_isOpenImmersion j j).isoPullback.inv
    · exact .of_isIso (Scheme.isPullback_pushout_of_isOpenImmersion j j).flip.isoPullback.inv
    · exact .of_isIso (pullback.fst (pushout.inr j j) (pushout.inr j j))

/-- For an affine scheme `Y` and open immersion `j : U ⟶ Y`, `Scheme.HasAffineDiagonal (pushout j
j)` holds if and only if `U` is an affine scheme. -/
@[grind =]
theorem hasAffineDiagonal_pushout_self_iff :
    Scheme.HasAffineDiagonal (pushout j j) ↔ IsAffine U := by
  have hc := isAffine_charts_pushoutOpenCover_self j
  rw [Scheme.hasAffineDiagonal_iff_hasAffineIntersections_openCover (Scheme.pushoutOpenCover j j),
    hasAffineIntersections_pushoutOpenCover_self_iff]

/-- For an affine scheme `Y` and open immersion `j : U ⟶ Y`, `(pushout j j).IsSeparated` holds if
and only if `j` is a closed immersion. -/
theorem isSeparated_pushout_self_iff :
    (pushout j j).IsSeparated ↔ IsClosedImmersion j := by
  rw [Scheme.isSeparated_iff]
  have hterm : terminal.from (pushout j j) =
      pushout.desc (terminal.from Y) (terminal.from Y) (terminal.hom_ext _ _) :=
    terminal.hom_ext _ _
  have hlift :
      pullback.lift j j (terminal.hom_ext (j ≫ terminal.from Y) (j ≫ terminal.from Y)) =
        j ≫ pullback.diagonal (terminal.from Y) := by apply pullback.hom_ext <;> simp
  rw [hterm, IsSeparated.pushout_desc_iff, hlift, IsClosedImmersion.comp_iff]

end SelfPushoutDichotomy

section PuncturedAffinePlane

/-- Over any commutative ring `R`, `TauCeti.puncturedAffineSpaceOpens R (Fin 2)` equals
`D(X_0) ⊔ D(X_1)` in `Spec R[X_0, X_1]`. -/
theorem puncturedAffineSpaceOpens_fin_two_eq_sup_basicOpen (R : Type u) [CommRing R] :
    TauCeti.puncturedAffineSpaceOpens R (Fin 2) =
      (PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔ PrimeSpectrum.basicOpen (MvPolynomial.X 1) :
        (Spec (.of (MvPolynomial (Fin 2) R))).Opens) :=
  Opens.ext <| Set.ext fun (p : PrimeSpectrum (MvPolynomial (Fin 2) R)) ↦
    (TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin 2) p).trans <| by
      refine Iff.trans ?_ Opens.mem_sup.symm
      constructor
      · intro hp; by_contra! h
        exact hp fun x hx ↦ by
          rcases hx with ⟨i, rfl⟩
          match i with
          | 0 => exact (PrimeSpectrum.mem_basicOpen _ p).not_left.mp h.1
          | 1 => exact (PrimeSpectrum.mem_basicOpen _ p).not_left.mp h.2
      · rintro (h0 | h1) hp
        · exact (PrimeSpectrum.mem_basicOpen _ p).mp h0 (hp ⟨0, rfl⟩)
        · exact (PrimeSpectrum.mem_basicOpen _ p).mp h1 (hp ⟨1, rfl⟩)

/-- Over any commutative ring `R`, the punctured affine plane open subscheme is quasi-compact. -/
scoped instance compactSpace_puncturedAffineSpace_fin_two (R : Type u) [CommRing R] :
    CompactSpace (TauCeti.puncturedAffineSpaceOpens R (Fin 2)).toScheme := by
  let U := TauCeti.puncturedAffineSpaceOpens R (Fin 2)
  let x0 : MvPolynomial (Fin 2) R := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) R := MvPolynomial.X 1
  have hrange : Set.range U.ι =
      (PrimeSpectrum.basicOpen x0 : Set (PrimeSpectrum (MvPolynomial (Fin 2) R))) ∪
        (PrimeSpectrum.basicOpen x1 : Set (PrimeSpectrum (MvPolynomial (Fin 2) R))) :=
    (Scheme.Opens.range_ι U).trans
      (congrArg SetLike.coe (puncturedAffineSpaceOpens_fin_two_eq_sup_basicOpen R))
  have hcomp : IsCompact (Set.range U.ι) := hrange ▸
    (PrimeSpectrum.isCompact_basicOpen x0).union (PrimeSpectrum.isCompact_basicOpen x1)
  have hcs : CompactSpace (Set.range U.ι) := isCompact_iff_compactSpace.mp hcomp
  exact U.ι.isOpenEmbedding.isEmbedding.toHomeomorph.symm.compactSpace

/-- Over any nontrivial commutative ring `R`, `TauCeti.puncturedAffineSpaceOpens R (Fin 2)` as a
scheme is not affine. -/
theorem not_isAffine_puncturedAffineSpace_fin_two (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAffine (TauCeti.puncturedAffineSpaceOpens R (Fin 2)).toScheme := by
  intro hAff
  let U := TauCeti.puncturedAffineSpaceOpens R (Fin 2)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) R)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) R), MvPolynomial.X 1] :=
    MvPolynomial.isWeaklyRegular_map_X [(0 : Fin 2), 1] (by decide)
  have hbij_toOpen : Function.Bijective
      (StructureSheaf.toOpenₗ (MvPolynomial (Fin 2) R)
        (MvPolynomial (Fin 2) R) U) :=
    TauCeti.AlgebraicGeometry.StructureSheaf.toOpenₗ_bijective_of_isWeaklyRegular
      hreg
      (fun p hp ↦ (TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin 2) p).mpr fun h0 ↦
        (PrimeSpectrum.mem_basicOpen _ p).mp hp (h0 ⟨0, rfl⟩))
      (fun p hp ↦ (TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin 2) p).mpr fun h1 ↦
        (PrimeSpectrum.mem_basicOpen _ p).mp hp (h1 ⟨1, rfl⟩))
  have hbij_res : Function.Bijective
      ((Spec (.of (MvPolynomial (Fin 2) R))).presheaf.map U.leTop.op) :=
    (TauCeti.AlgebraicGeometry.Spec.presheaf_map_leTop_bijective_iff U).mpr hbij_toOpen
  have hiso_top : IsIso U.ι.appTop := by
    rw [ConcreteCategory.isIso_iff_bijective, Scheme.Opens.ι_appTop]
    exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).comp hbij_res
  have hiso_ι : IsIso U.ι := by
    have hU : IsAffine U.toScheme := hAff
    rw [← MorphismProperty.isomorphisms.iff,
      MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
        (arrowIsoSpecΓOfIsAffine U.ι),
      MorphismProperty.isomorphisms.iff]
    exact inferInstanceAs (IsIso (Spec.map U.ι.appTop))
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  let p0 : PrimeSpectrum (MvPolynomial (Fin 2) R) := PrimeSpectrum.comap (MvPolynomial.eval 0) q
  obtain ⟨u, hu⟩ := ((ConcreteCategory.bijective_of_isIso U.ι.base).2 : Function.Surjective U.ι) p0
  have hp0 := (TauCeti.mem_puncturedAffineSpaceOpens_iff R (Fin 2) p0).mp (hu ▸ u.2)
  exact hp0 fun x hx ↦ by
    rcases hx with ⟨i, rfl⟩
    change MvPolynomial.eval 0 (MvPolynomial.X i) ∈ q.asIdeal
    rw [MvPolynomial.eval_X, Pi.zero_apply]; exact q.asIdeal.zero_mem

/-- Over any nontrivial commutative ring `R`, `TauCeti.puncturedAffineSpaceOpens R (Fin 2)` is not
an affine open subset of `Spec R[X_0, X_1]`. -/
theorem not_isAffineOpen_puncturedAffineSpaceOpens_fin_two (R : Type u) [CommRing R]
    [Nontrivial R] : ¬ IsAffineOpen (TauCeti.puncturedAffineSpaceOpens R (Fin 2)) :=
  not_isAffine_puncturedAffineSpace_fin_two R

end PuncturedAffinePlane

section DoubledOriginExamples

/-- The punctured affine line open subset `D(X)` inside `Spec ℚ[X]`. -/
@[expose]
def puncturedAffineLineRatOpens : (Spec (.of (Polynomial ℚ))).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.puncturedAffineLineRatOpens`. -/
theorem puncturedAffineLineRatOpens_def :
    puncturedAffineLineRatOpens = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) := rfl

/-- The affine line over `ℚ` with doubled origin, glued from two copies of `Spec ℚ[X]` along
`D(X)`. -/
@[expose]
def doubledAffineLineRat : Scheme.{0} :=
  pushout puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffineLineRat`. -/
theorem doubledAffineLineRat_def :
    doubledAffineLineRat =
      pushout puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι := rfl

/-- Left affine chart open immersion `Spec ℚ[X] ⟶ doubledAffineLineRat`. -/
@[expose]
def doubledAffineLineRatInl : Spec (.of (Polynomial ℚ)) ⟶ doubledAffineLineRat :=
  pushout.inl puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffineLineRatInl`. -/
theorem doubledAffineLineRatInl_def :
    doubledAffineLineRatInl =
      pushout.inl puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι := rfl

/-- Right affine chart open immersion `Spec ℚ[X] ⟶ doubledAffineLineRat`. -/
@[expose]
def doubledAffineLineRatInr : Spec (.of (Polynomial ℚ)) ⟶ doubledAffineLineRat :=
  pushout.inr puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffineLineRatInr`. -/
theorem doubledAffineLineRatInr_def :
    doubledAffineLineRatInr =
      pushout.inr puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι := rfl

/-- Left chart inclusion into `doubledAffineLineRat` is an open immersion. -/
scoped instance instIsOpenImmersionDoubledAffineLineRatInl :
    IsOpenImmersion doubledAffineLineRatInl :=
  inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

/-- Right chart inclusion into `doubledAffineLineRat` is an open immersion. -/
scoped instance instIsOpenImmersionDoubledAffineLineRatInr :
    IsOpenImmersion doubledAffineLineRatInr :=
  inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- Two-chart affine Zariski open cover of `doubledAffineLineRat`. -/
@[expose]
def doubledAffineLineRatOpenCover : doubledAffineLineRat.OpenCover :=
  Scheme.pushoutOpenCover puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffineLineRatOpenCover`. -/
theorem doubledAffineLineRatOpenCover_def :
    doubledAffineLineRatOpenCover =
      Scheme.pushoutOpenCover puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι := rfl

/-- Left chart leg (`false`) of `doubledAffineLineRatOpenCover`. -/
@[simp]
theorem doubledAffineLineRatOpenCover_f_false :
    doubledAffineLineRatOpenCover.f false = doubledAffineLineRatInl := rfl

/-- Right chart leg (`true`) of `doubledAffineLineRatOpenCover`. -/
@[simp]
theorem doubledAffineLineRatOpenCover_f_true :
    doubledAffineLineRatOpenCover.f true = doubledAffineLineRatInr := rfl

/-- The affine line over `ℚ` with doubled origin is quasi-compact. -/
scoped instance instCompactSpaceDoubledAffineLineRat : CompactSpace doubledAffineLineRat :=
  inferInstanceAs
    (CompactSpace ↑(pushout puncturedAffineLineRatOpens.ι puncturedAffineLineRatOpens.ι))

/-- The affine line over `ℚ` with doubled origin has a nontrivial underlying space. -/
scoped instance instNontrivialDoubledAffineLineRat : Nontrivial doubledAffineLineRat := by
  let p0 := PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) ⟨(⊥ : Ideal ℚ), inferInstance⟩
  let p1 := PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ)) ⟨(⊥ : Ideal ℚ), inferInstance⟩
  refine ⟨doubledAffineLineRatInl p0, doubledAffineLineRatInl p1, fun h ↦ ?_⟩
  have hp : p0 = p1 := doubledAffineLineRatInl.isOpenEmbedding.injective h
  have hX : (Polynomial.X : Polynomial ℚ) ∈ p0.asIdeal := by
    change Polynomial.eval (0 : ℚ) Polynomial.X ∈ (⊥ : Ideal ℚ); simp
  rw [hp] at hX
  have hX1 : Polynomial.eval (1 : ℚ) Polynomial.X = 0 := Ideal.mem_bot.mp hX
  norm_num at hX1

private lemma isAffine_puncturedAffineLineRatOpens :
    IsAffine puncturedAffineLineRatOpens.toScheme := by
  change IsAffineOpen puncturedAffineLineRatOpens
  let xSec : Γ(Spec (.of (Polynomial ℚ)), ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv Polynomial.X
  have hbasic : (Spec (.of (Polynomial ℚ))).basicOpen xSec = puncturedAffineLineRatOpens := by
    rw [puncturedAffineLineRatOpens_def, basicOpen_eq_of_affine', Iso.inv_hom_id_apply]
  rw [← hbasic]; exact (isAffineOpen_top (Spec (.of (Polynomial ℚ)))).basicOpen _

/-- The two-chart open cover of `doubledAffineLineRat` has affine intersections. -/
theorem hasAffineIntersections_doubledAffineLineRatOpenCover :
    PreZeroHypercover.HasAffineIntersections doubledAffineLineRatOpenCover.toPreZeroHypercover :=
  (hasAffineIntersections_pushoutOpenCover_self_iff _).mpr isAffine_puncturedAffineLineRatOpens

/-- The affine line over `ℚ` with doubled origin has affine diagonal. -/
scoped instance instHasAffineDiagonalDoubledAffineLineRat :
    Scheme.HasAffineDiagonal doubledAffineLineRat :=
  (hasAffineDiagonal_pushout_self_iff _).mpr isAffine_puncturedAffineLineRatOpens

/-- The affine line over `ℚ` with doubled origin is not separated. -/
theorem not_isSeparated_doubledAffineLineRat : ¬ doubledAffineLineRat.IsSeparated := by
  refine (isSeparated_pushout_self_iff puncturedAffineLineRatOpens.ι).not.mpr fun hClosed ↦ ?_
  have hClosedRange : IsClosed (Set.range puncturedAffineLineRatOpens.ι) :=
    hClosed.isClosedEmbedding.isClosed_range
  rw [Scheme.Opens.range_ι, puncturedAffineLineRatOpens_def] at hClosedRange
  let F : Set (PrimeSpectrum (Polynomial ℚ)) :=
    (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) : Set (PrimeSpectrum (Polynomial ℚ)))
  change IsClosed F at hClosedRange
  let pGen : PrimeSpectrum (Polynomial ℚ) := ⟨⊥, inferInstance⟩
  let pZero := PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) ⟨(⊥ : Ideal ℚ), inferInstance⟩
  have hpGen : pGen ∈ F := (PrimeSpectrum.mem_basicOpen _ _).mpr Polynomial.X_ne_zero
  have hpZero : pZero ∈ F := by
    rw [← hClosedRange.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    intro P hP
    rw [Ideal.mem_bot.mp ((PrimeSpectrum.mem_vanishingIdeal F P).mp hP pGen hpGen)]
    exact Ideal.zero_mem _
  exact (PrimeSpectrum.mem_basicOpen _ _).mp hpZero
    (show Polynomial.eval (0 : ℚ) Polynomial.X = 0 from Polynomial.eval_X)

/-- The affine plane over `ℚ` with doubled origin, glued from two copies of `Spec ℚ[X_0, X_1]`
along `TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)`. -/
@[expose]
def doubledAffinePlaneRat : Scheme.{0} :=
  pushout (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffinePlaneRat`. -/
theorem doubledAffinePlaneRat_def :
    doubledAffinePlaneRat =
      pushout (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
        (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι := rfl

/-- Left affine chart open immersion `Spec ℚ[X_0, X_1] ⟶ doubledAffinePlaneRat`. -/
@[expose]
def doubledAffinePlaneRatInl : Spec (.of (MvPolynomial (Fin 2) ℚ)) ⟶ doubledAffinePlaneRat :=
  pushout.inl (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatInl`. -/
theorem doubledAffinePlaneRatInl_def :
    doubledAffinePlaneRatInl =
      pushout.inl (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
        (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι := rfl

/-- Right affine chart open immersion `Spec ℚ[X_0, X_1] ⟶ doubledAffinePlaneRat`. -/
@[expose]
def doubledAffinePlaneRatInr : Spec (.of (MvPolynomial (Fin 2) ℚ)) ⟶ doubledAffinePlaneRat :=
  pushout.inr (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatInr`. -/
theorem doubledAffinePlaneRatInr_def :
    doubledAffinePlaneRatInr =
      pushout.inr (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
        (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι := rfl

/-- Left chart inclusion into `doubledAffinePlaneRat` is an open immersion. -/
scoped instance instIsOpenImmersionDoubledAffinePlaneRatInl :
    IsOpenImmersion doubledAffinePlaneRatInl :=
  inferInstanceAs (IsOpenImmersion (pushout.inl _ _))

/-- Right chart inclusion into `doubledAffinePlaneRat` is an open immersion. -/
scoped instance instIsOpenImmersionDoubledAffinePlaneRatInr :
    IsOpenImmersion doubledAffinePlaneRatInr :=
  inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

/-- Two-chart affine Zariski open cover of `doubledAffinePlaneRat`. -/
@[expose]
def doubledAffinePlaneRatOpenCover : doubledAffinePlaneRat.OpenCover :=
  Scheme.pushoutOpenCover (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.doubledAffinePlaneRatOpenCover`. -/
theorem doubledAffinePlaneRatOpenCover_def :
    doubledAffinePlaneRatOpenCover =
      Scheme.pushoutOpenCover (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
        (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι := rfl

/-- Left chart leg (`false`) of `doubledAffinePlaneRatOpenCover`. -/
@[simp]
theorem doubledAffinePlaneRatOpenCover_f_false :
    doubledAffinePlaneRatOpenCover.f false = doubledAffinePlaneRatInl := rfl

/-- Right chart leg (`true`) of `doubledAffinePlaneRatOpenCover`. -/
@[simp]
theorem doubledAffinePlaneRatOpenCover_f_true :
    doubledAffinePlaneRatOpenCover.f true = doubledAffinePlaneRatInr := rfl

/-- The affine plane over `ℚ` with doubled origin is quasi-compact. -/
scoped instance instCompactSpaceDoubledAffinePlaneRat : CompactSpace doubledAffinePlaneRat :=
  inferInstanceAs (CompactSpace ↑(pushout (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι))

/-- The affine plane over `ℚ` with doubled origin has a nontrivial underlying space. -/
scoped instance instNontrivialDoubledAffinePlaneRat : Nontrivial doubledAffinePlaneRat := by
  let p0 := PrimeSpectrum.comap (MvPolynomial.eval (0 : Fin 2 → ℚ)) ⟨(⊥ : Ideal ℚ), inferInstance⟩
  let p1 := PrimeSpectrum.comap (MvPolynomial.eval (1 : Fin 2 → ℚ)) ⟨(⊥ : Ideal ℚ), inferInstance⟩
  refine ⟨doubledAffinePlaneRatInl p0, doubledAffinePlaneRatInl p1, fun h ↦ ?_⟩
  have hp : p0 = p1 := doubledAffinePlaneRatInl.isOpenEmbedding.injective h
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ p0.asIdeal := by
    change MvPolynomial.eval (0 : Fin 2 → ℚ) (MvPolynomial.X 0) ∈ (⊥ : Ideal ℚ); simp
  rw [hp] at hX
  have hX1 : MvPolynomial.eval (1 : Fin 2 → ℚ) (MvPolynomial.X 0) = 0 := Ideal.mem_bot.mp hX
  simp at hX1

/-- The affine plane over `ℚ` with doubled origin is quasi-separated. -/
scoped instance instQuasiSeparatedSpaceDoubledAffinePlaneRat :
    QuasiSeparatedSpace doubledAffinePlaneRat :=
  inferInstanceAs (QuasiSeparatedSpace ↑(pushout (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι
    (TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2)).ι))

/-- The two-chart affine open cover of `doubledAffinePlaneRat` does not have affine
intersections. -/
theorem not_hasAffineIntersections_doubledAffinePlaneRatOpenCover :
    ¬ PreZeroHypercover.HasAffineIntersections
      doubledAffinePlaneRatOpenCover.toPreZeroHypercover :=
  (hasAffineIntersections_pushoutOpenCover_self_iff _).not.mpr
    (not_isAffine_puncturedAffineSpace_fin_two ℚ)

/-- The affine plane over `ℚ` with doubled origin does not have affine diagonal. -/
theorem not_hasAffineDiagonal_doubledAffinePlaneRat :
    ¬ Scheme.HasAffineDiagonal doubledAffinePlaneRat :=
  (hasAffineDiagonal_pushout_self_iff _).not.mpr (not_isAffine_puncturedAffineSpace_fin_two ℚ)

/-- On `doubledAffinePlaneRat` (which does not have affine diagonal), the single-chart family
`PreZeroHypercover.singleton doubledAffinePlaneRatInl` nevertheless has affine intersections. -/
theorem hasAffineIntersections_singleton_doubledAffinePlaneRatInl :
    PreZeroHypercover.HasAffineIntersections (singleton doubledAffinePlaneRatInl) :=
  PreZeroHypercover.hasAffineIntersections_singleton_of_mono doubledAffinePlaneRatInl

end DoubledOriginExamples
end AlgebraicGeometry
end PaperLib
end
end
