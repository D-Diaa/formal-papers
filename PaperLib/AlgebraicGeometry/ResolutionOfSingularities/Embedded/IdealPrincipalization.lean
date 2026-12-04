/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.EmbeddedSynthesis
public import PaperLib.AlgebraicGeometry.Blowup.ChartRegularity
public import PaperLib.AlgebraicGeometry.RegularLocus.Openness
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceBlowupTower
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.MvPolynomial.Ideal
import PaperLib.AlgebraicGeometry.Normalization.Nagata
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.BlowupCollapse
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularSurfaceLog
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Witnesses
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Principalization of Coherent Ideal Sheaves in Characteristic Zero

This module formalizes smooth-center blowup towers and characteristic-zero principalization of
coherent ideal sheaves on smooth varieties (Zariski 1938; Hironaka 1964; Bierstone--Milman 1997;
Hauser 2003; W\l{}odarczyk 2005; Koll\'ar 2007, Chapter 3).

## Main definitions and results

* `IsSmoothBlowupTower`: finite towers of proper birational blowups along smooth closed centers
  over a base field `k`, with composition, isomorphism invariance, projectivity, and \'etale
  base-change stability (`IsSmoothBlowupTower.pullback_of_etale`).
* `isSmoothBlowupTower_of_isPointBlowupTower_charZero` and
  `coherentIdeal_principalization_charZero`: characteristic-zero principalization of coherent ideal
  sheaves with dense open support complement on quasi-compact smooth varieties of dimension at most
  `2` by finite smooth-center blowup towers, with regular normal crossings total transform,
  exceptional divisor, and combined boundary, plus \'etale pullback stability
  (`coherentIdeal_principalization_pullback_of_etale`).
* Arbitrary-dimension reductions: `monomialIdeal_principalization` (characteristic-free),
  `canonicalBinomialQOTree`, `IsCanonicalBinomialQOResolution`,
  `quasiOrdinary_orderReduction_charZero`, `IsMaximalContactHypersurface`, `contactBaseShiftOf`,
  `restrictWlodarczykIdeal`, `restrictTunedIdeal`, `maximalContact_homogenized_invariance_charZero`,
  and `maximalContact_tunedRestriction_invariance_charZero`.
* Ground examples and sharpness obstructions: `affinePlaneOrigin_principalization_rat`,
  `cuspidalCubic_logPrincipalization_rat`, `cusp_shearedMaximalContact_invariance_rat`,
  `narasimhanCharTwoPoly`, `charP_frobenius_maximalContact_obstruction`,
  `nonSmoothCenter_blowup_regularity_obstruction`, and `zeroIdeal_principalization_obstruction`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded

/-! ### 1. Smoothness Equivalence over Perfect and Characteristic-Zero Fields -/

section CharZeroSmoothness

/-- Over a field `k` of characteristic zero, any regular `k`-scheme locally of finite type over
`Spec k` is smooth over `Spec k`. -/
theorem smooth_of_isRegular_locallyOfFiniteType_charZero (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsRegular X] :
    Smooth f := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField f]
  ext x
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ Scheme.mem_regularLocus.mpr (IsRegular.isRegularLocalRing_stalk x)⟩

/-- Any quasi-compact scheme locally of finite type over `Spec k` is Noetherian. -/
theorem isNoetherian_of_locallyOfFiniteType_quasiCompact (k : Type u) [Field k] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] :
    IsNoetherian X := by
  have : IsNoetherian (Spec (.of k)) := {}
  exact isNoetherian_of_finiteType (X ↘ Spec (.of k))

/-- Any scheme locally of finite type over a perfect field `k` is a J-2 scheme. -/
theorem isJ2Scheme_of_locallyOfFiniteType_perfectField (k : Type u) [Field k] [PerfectField k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsJ2Scheme X := by
  have : TauCeti.Excellence.IsJ2 k := TauCeti.Excellence.IsJ2.of_perfectField k
  have : IsJ2Scheme (Spec (.of k)) := inferInstance
  exact IsJ2Scheme.of_locallyOfFiniteType f

private lemma smooth_subscheme_of_pointStalk (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (I : X.IdealSheafData) (y : X) (hsupp : (I.support : Set X) = {y})
    (hstk : I.stalkIdeal y = maximalIdeal (X.presheaf.stalk y)) :
    Smooth (I.subscheme ↘ Spec (.of k)) := by
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subscheme ↘ Spec (.of k))
  have : IsRegular I.subscheme := ⟨fun z ↦ by
    have hz : I.subschemeι z = y := by
      have hmem : I.subschemeι z ∈ (I.support : Set X) :=
        Scheme.IdealSheafData.range_subschemeι I ▸ ⟨z, rfl⟩
      simpa only [hsupp, Set.mem_singleton_iff] using hmem
    have hker : RingHom.ker (I.subschemeι.stalkMap z).hom = I.stalkIdeal (I.subschemeι z) := by
      rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, I.ker_subschemeι]
    let e : (X.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z)) ≃+*
        I.subscheme.presheaf.stalk z := (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z))
    have : (I.stalkIdeal (I.subschemeι z)).IsMaximal := hz ▸ hstk ▸ maximalIdeal.isMaximal _
    let : Field (X.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z)) :=
      Ideal.Quotient.field _
    have : IsRegularLocalRing (X.presheaf.stalk (I.subschemeι z) ⧸ I.stalkIdeal (I.subschemeι z)) :=
      (isRegularLocalRing_iff _).mpr (by
        rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot,
          ringKrullDim_eq_zero_of_field]; rfl)
    exact IsRegularLocalRing.of_ringEquiv e⟩
  exact smooth_of_isRegular_locallyOfFiniteType_charZero k (I.subscheme ↘ Spec (.of k))

/-- Every closed point `y` of a scheme locally of finite type over a characteristic-zero field `k`
defines a smooth closed center `(pointIdeal X y hy).subscheme` over `Spec k`. -/
theorem smooth_subscheme_pointIdeal_charZero (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (y : X) (hy : IsClosed ({y} : Set X)) :
    Smooth ((pointIdeal X y hy).subscheme ↘ Spec (.of k)) :=
  smooth_subscheme_of_pointStalk k (pointIdeal X y hy) y (support_pointIdeal X y hy)
    (stalkIdeal_pointIdeal_self X y hy)

end CharZeroSmoothness

/-! ### 2. Smooth-Center Blowup Towers over a Field -/

section SmoothBlowupTower

/-- `IsSmoothBlowupTower k n π` states that a `k`-morphism `π : Y ⟶ X` between schemes over
`Spec k` factors as `n` proper birational blowups along smooth closed centers over `Spec k`,
preserving smoothness at every intermediate step, followed at the top by a `k`-isomorphism. -/
inductive IsSmoothBlowupTower (k : Type u) [Field k] :
    ℕ → ∀ {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))],
      (Y ⟶ X) → Prop
  | zero {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
      (f : Y ⟶ X) [IsIso f] [f.IsOver (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] :
      IsSmoothBlowupTower k 0 f
  | succ {n : ℕ} {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
      [Smooth (X ↘ Spec (.of k))] (C : X.IdealSheafData)
      [Smooth (C.subscheme ↘ Spec (.of k))] [IsModification C.blowupToBase]
      (hbl : let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
        Smooth (C.blowup ↘ Spec (.of k)))
      (g : Y ⟶ C.blowup)
      (hg_over : let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
        g.IsOver (Spec (.of k)))
      (hg : let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
        IsSmoothBlowupTower k n g) :
      IsSmoothBlowupTower k (n + 1) (g ≫ C.blowupToBase)

/-- The identity morphism on a smooth `k`-scheme is a `0`-step smooth-center blowup tower. -/
@[simp] theorem IsSmoothBlowupTower.id (k : Type u) [Field k] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] :
    IsSmoothBlowupTower k 0 (𝟙 X) := .zero (𝟙 X)
/-- A single smooth-center modification blowup with smooth total space is a `1`-step tower. -/
theorem IsSmoothBlowupTower.single {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (C : X.IdealSheafData)
    [Smooth (C.subscheme ↘ Spec (.of k))] [IsModification C.blowupToBase]
    (hbl : let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
      Smooth (C.blowup ↘ Spec (.of k))) :
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
    IsSmoothBlowupTower k 1 C.blowupToBase := by
  let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
  have : Smooth (C.blowup ↘ Spec (.of k)) := hbl
  simpa only [Category.id_comp] using
    IsSmoothBlowupTower.succ (k := k) C hbl (𝟙 C.blowup) inferInstance (.id k C.blowup)
/-- Every smooth-center blowup tower is a morphism over `Spec k`. -/
theorem IsSmoothBlowupTower.isOver {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : π.IsOver (Spec (.of k)) := by
  cases h with
  | zero _ => exact inferInstance
  | succ C _ _ hg_over _ =>
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X ↘ Spec (.of k))⟩
    have : C.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩; have : _ := hg_over; exact inferInstance
/-- The target of any smooth-center blowup tower is smooth over `Spec k`. -/
theorem IsSmoothBlowupTower.smooth_target {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : Smooth (X ↘ Spec (.of k)) := by
  cases h <;> exact inferInstance
/-- The source of any smooth-center blowup tower is smooth over `Spec k`. -/
theorem IsSmoothBlowupTower.smooth_source {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : Smooth (Y ↘ Spec (.of k)) := by
  induction h with
  | @zero Y' X' _ _ f _ _ _ =>
    rw [← CategoryTheory.comp_over f (Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  | succ _ _ _ _ _ ih => exact ih
/-- The source of any smooth-center blowup tower is regular. -/
theorem IsSmoothBlowupTower.isRegular_source {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : IsRegular Y :=
  have : Smooth (Y ↘ Spec (.of k)) := h.smooth_source
  IsRegular.of_smooth (Y ↘ Spec (.of k))
/-- Every smooth-center blowup tower underlies a scheme-theoretic `IsBlowupTower`. -/
theorem IsSmoothBlowupTower.isBlowupTower {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : IsBlowupTower n π := by
  induction h with | zero f => exact .zero f | succ C _ g _ _ ih => exact .succ C g ih
/-- Every smooth-center blowup tower is a proper birational modification. -/
theorem IsSmoothBlowupTower.isModification {k : Type u} [Field k] {n : ℕ} {Y X : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : IsModification π := h.isBlowupTower.isModification
/-- Every smooth-center blowup tower over a Noetherian smooth `k`-scheme is projective. -/
theorem IsSmoothBlowupTower.isProjective_of_isNoetherian {k : Type u} [Field k] {n : ℕ}
    {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [IsNoetherian X] {π : Y ⟶ X} (h : IsSmoothBlowupTower k n π) : IsProjective π :=
  h.isBlowupTower.isProjective_of_isNoetherian

/-- Precomposing a smooth-center blowup tower with a `k`-isomorphism preserves tower length. -/
theorem IsSmoothBlowupTower.comp_iso_left {k : Type u} [Field k] {n : ℕ} {Z Y X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    (e : Z ⟶ Y) [IsIso e] [e.IsOver (Spec (.of k))] {π : Y ⟶ X}
    (h : IsSmoothBlowupTower k n π) : IsSmoothBlowupTower k n (e ≫ π) := by
  induction h generalizing Z with
  | zero f => exact .zero (e ≫ f)
  | @succ _ _ X' _ _ _ C _ _ hbl g hg_over _ ih =>
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X' ↘ Spec (.of k))⟩
    have : g.IsOver (Spec (.of k)) := hg_over
    rw [← Category.assoc]; exact .succ C hbl (e ≫ g) inferInstance (ih e)

/-- Transporting a smooth-center blowup tower along a target `k`-isomorphism preserves length. -/
theorem IsSmoothBlowupTower.comp_iso_right {k : Type u} [Field k] {n : ℕ} {Y X Z : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    {π : Y ⟶ X} (h : IsSmoothBlowupTower k n π)
    (e : X ⟶ Z) [IsIso e] [e.IsOver (Spec (.of k))] :
    IsSmoothBlowupTower k n (π ≫ e) := by
  induction h generalizing Z with
  | @zero Y' X' _ _ f _ _ _ =>
    have : Smooth (Z ↘ Spec (.of k)) := by
      have hcomp : inv e ≫ (X' ↘ Spec (.of k)) = Z ↘ Spec (.of k) := by
        rw [← CategoryTheory.comp_over e (Spec (.of k)), IsIso.inv_hom_id_assoc]
      rw [← hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact .zero (f ≫ e)
  | @succ n' Y' X' _ _ _ C _ _ hbl g hg_over _ ih =>
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X' ↘ Spec (.of k))⟩
    have : g.IsOver (Spec (.of k)) := hg_over
    have : Smooth (Z ↘ Spec (.of k)) := by
      have hcomp : inv e ≫ (X' ↘ Spec (.of k)) = Z ↘ Spec (.of k) := by
        rw [← CategoryTheory.comp_over e (Spec (.of k)), IsIso.inv_hom_id_assoc]
      rw [← hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    let C' : Z.IdealSheafData := C.comap (inv e)
    have hC'_comap : C'.comap e = C := by
      dsimp only [C']; rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id,
        Scheme.IdealSheafData.comap_id]
    let eBl : C.blowup ≅ C'.blowup :=
      (AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupCongr hC'_comap.symm).trans
        (AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupMapIso C' (asIso e))
    have heBl_comm : eBl.hom ≫ C'.blowupToBase = C.blowupToBase ≫ e := by
      dsimp only [eBl, Iso.trans_hom,
        AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupMapIso_hom]
      rw [Category.assoc, C'.blowupMap_blowupToBase (asIso e).hom]
      change (AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupCongr
        hC'_comap.symm).hom ≫ (C'.comap e).blowupToBase ≫ e = C.blowupToBase ≫ e
      rw [AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupCongr_hom_blowupToBase_assoc]
    have : IsModification C'.blowupToBase := by
      have : IsModification (C.blowupToBase ≫ e) := IsModification.comp C.blowupToBase e
      rw [show C'.blowupToBase = eBl.inv ≫ (C.blowupToBase ≫ e) by
        rw [← heBl_comm, Iso.inv_hom_id_assoc]]
      exact IsModification.comp eBl.inv (C.blowupToBase ≫ e)
    have : Smooth (C'.subscheme ↘ Spec (.of k)) := by
      have : Smooth ((C'.comap e).subscheme ↘ Spec (.of k)) := hC'_comap.symm ▸ inferInstance
      let p : (C'.comap e).subscheme ⟶ C'.subscheme :=
        (C'.comapIso e).hom ≫ pullback.snd e C'.subschemeι
      have hp_w : p ≫ C'.subschemeι = (C'.comap e).subschemeι ≫ e := by
        dsimp only [p]; rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          Scheme.IdealSheafData.comapIso_hom_fst]
      have : IsIso (pullback.snd e C'.subschemeι) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback e C'.subschemeι)
          (show MorphismProperty.isomorphisms Scheme e from inferInstance)
      have : IsIso p := IsIso.comp_isIso' inferInstance inferInstance
      have hsub : inv p ≫ ((C'.comap e).subscheme ↘ Spec (.of k)) =
          C'.subscheme ↘ Spec (.of k) := by
        rw [Scheme.IdealSheafData.over_eq_subschemeι_comp,
          Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc,
          show inv p ≫ (C'.comap e).subschemeι = C'.subschemeι ≫ inv e by
            rw [IsIso.inv_comp_eq, ← Category.assoc, hp_w, Category.assoc, IsIso.hom_inv_id,
              Category.comp_id],
          Category.assoc, ← CategoryTheory.comp_over e (Spec (.of k)), IsIso.inv_hom_id_assoc]
      rw [← hsub]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    let : C'.blowup.Over (Spec (.of k)) := ⟨C'.blowupToBase ≫ (Z ↘ Spec (.of k))⟩
    have : eBl.hom.IsOver (Spec (.of k)) := ⟨by
      change eBl.hom ≫ C'.blowupToBase ≫ (Z ↘ Spec (.of k)) = C.blowupToBase ≫ (X' ↘ Spec (.of k))
      rw [← Category.assoc, heBl_comm, Category.assoc, CategoryTheory.comp_over]⟩
    have hbl' : Smooth (C'.blowup ↘ Spec (.of k)) := by
      have : Smooth (C.blowup ↘ Spec (.of k)) := hbl
      have hcomp : eBl.inv ≫ (C.blowup ↘ Spec (.of k)) = C'.blowup ↘ Spec (.of k) := by
        rw [← CategoryTheory.comp_over eBl.hom (Spec (.of k)), Iso.inv_hom_id_assoc]
      rw [← hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    rw [Category.assoc, ← heBl_comm, ← Category.assoc]
    exact .succ C' hbl' (g ≫ eBl.hom) inferInstance (ih eBl.hom)

/-- Composing an `m`-step and an `n`-step smooth-center blowup tower yields an `(m + n)`-step
smooth-center blowup tower. -/
theorem IsSmoothBlowupTower.comp {k : Type u} [Field k] {m n : ℕ} {Z Y X : Scheme.{u}}
    [Scheme.Over Z (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    {g : Z ⟶ Y} {f : Y ⟶ X}
    (hg : IsSmoothBlowupTower k m g) (hf : IsSmoothBlowupTower k n f) :
    IsSmoothBlowupTower k (m + n) (g ≫ f) := by
  induction hf generalizing Z m with
  | @zero Y' X' _ _ f _ _ _ => simpa only [Nat.add_zero] using hg.comp_iso_right f
  | @succ n' Y' X' _ _ _ C _ _ hbl f' hf'_over _ ih =>
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X' ↘ Spec (.of k))⟩
    have : f'.IsOver (Spec (.of k)) := hf'_over
    have : g.IsOver (Spec (.of k)) := hg.isOver
    rw [← Category.assoc, Nat.add_succ]
    exact .succ C hbl (g ≫ f') inferInstance (ih hg)

/-- Pulling back a morphism along an arbitrary morphism preserves the property of restricting to an
isomorphism over an open subscheme: if `hpb : IsPullback π' φ' φ π` is a Cartesian square and
`π ∣_ V` is an isomorphism over `V : X.Opens`, then `π' ∣_ (φ ⁻¹ᵁ V)` is an isomorphism. -/
theorem isIso_morphismRestrict_of_isPullback {U' U X' X : Scheme.{u}}
    {π' : U' ⟶ U} {φ' : U' ⟶ X'} {φ : U ⟶ X} {π : X' ⟶ X}
    (hpb : IsPullback π' φ' φ π) (V : X.Opens) [IsIso (π ∣_ V)] :
    IsIso (π' ∣_ (φ ⁻¹ᵁ V)) := by
  let V' : U.Opens := φ ⁻¹ᵁ V
  let s : V'.toScheme ⟶ X' := (φ ∣_ V) ≫ inv (π ∣_ V) ≫ (π ⁻¹ᵁ V).ι
  have hs : s ≫ π = V'.ι ≫ φ := by
    dsimp only [s]; rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  let t : V'.toScheme ⟶ U' := hpb.lift V'.ι s hs.symm
  have ht_left : t ≫ π' = V'.ι := hpb.lift_fst _ _ _
  have ht_right : t ≫ φ' = s := hpb.lift_snd _ _ _
  have ht_range : Set.range t ⊆ Set.range (π' ⁻¹ᵁ V').ι := by
    rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; change π' (t x) ∈ V'
    rw [show π' (t x) = V'.ι x from congrArg (fun f : V'.toScheme ⟶ U ↦ f x) ht_left]; exact x.2
  let t' : V'.toScheme ⟶ (π' ⁻¹ᵁ V').toScheme := IsOpenImmersion.lift (π' ⁻¹ᵁ V').ι t ht_range
  have ht'_comp : t' ≫ (π' ⁻¹ᵁ V').ι = t := IsOpenImmersion.lift_fac _ _ _
  have hright : t' ≫ (π' ∣_ V') = 𝟙 V'.toScheme := by
    rw [← cancel_mono V'.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht'_comp,
      ht_left, Category.id_comp]
  have hleft : (π' ∣_ V') ≫ t' = 𝟙 (π' ⁻¹ᵁ V').toScheme := by
    rw [← cancel_mono (π' ⁻¹ᵁ V').ι, Category.assoc, ht'_comp, Category.id_comp]
    apply hpb.hom_ext
    · rw [Category.assoc, ht_left, morphismRestrict_ι]
    · rw [Category.assoc, ht_right]
      have hcomm : ((π' ⁻¹ᵁ V').ι ≫ φ') ≫ π = ((π' ∣_ V') ≫ (φ ∣_ V)) ≫ V.ι := by
        rw [Category.assoc, ← hpb.w, ← Category.assoc, ← morphismRestrict_ι, Category.assoc,
          ← morphismRestrict_ι, Category.assoc]
      have hrange' : Set.range ((π' ⁻¹ᵁ V').ι ≫ φ') ⊆ Set.range (π ⁻¹ᵁ V).ι := by
        rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; change π (φ' ((π' ⁻¹ᵁ V').ι x)) ∈ V
        rw [show π (φ' ((π' ⁻¹ᵁ V').ι x)) = V.ι ((φ ∣_ V) ((π' ∣_ V') x)) from
          congrArg (fun f : (π' ⁻¹ᵁ V').toScheme ⟶ X ↦ f x) hcomm]
        exact ((φ ∣_ V) ((π' ∣_ V') x)).2
      let u : (π' ⁻¹ᵁ V').toScheme ⟶ (π ⁻¹ᵁ V).toScheme :=
        IsOpenImmersion.lift (π ⁻¹ᵁ V).ι ((π' ⁻¹ᵁ V').ι ≫ φ') hrange'
      have hu_fac : u ≫ (π ⁻¹ᵁ V).ι = (π' ⁻¹ᵁ V').ι ≫ φ' := IsOpenImmersion.lift_fac _ _ _
      have hu_eq : u = (π' ∣_ V') ≫ (φ ∣_ V) ≫ inv (π ∣_ V) := by
        rw [← cancel_mono (π ∣_ V), Category.assoc, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id, ← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
          hu_fac, hcomm, Category.assoc]
      rw [show (π' ∣_ V') ≫ s = u ≫ (π ⁻¹ᵁ V).ι by simp only [s, hu_eq, Category.assoc], hu_fac]
  exact ⟨⟨t', hleft, hright⟩⟩

/-- Pulling back a modification along an étale morphism yields a modification. -/
theorem isModification_of_isPullback_etale {U' U X' X : Scheme.{u}}
    {π' : U' ⟶ U} {φ' : U' ⟶ X'} {φ : U ⟶ X} {π : X' ⟶ X}
    (hpb : IsPullback π' φ' φ π) [IsModification π] [Etale φ] :
    IsModification π' := by
  have : IsProper π' := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : Etale φ' := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨V, hV, hπV, _⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  refine ⟨⟨φ ⁻¹ᵁ V, hV.preimage φ.isOpenMap, ?_, isIso_morphismRestrict_of_isPullback hpb V⟩⟩
  rw [show (π' ⁻¹ᵁ (φ ⁻¹ᵁ V) : Set U') = φ' ⁻¹' (π ⁻¹ᵁ V : Set X') from Set.ext fun z ↦ by
    change φ (π' z) ∈ V ↔ π (φ' z) ∈ V; exact (congrArg (fun f : U' ⟶ X ↦ f z) hpb.w) ▸ Iff.rfl]
  exact hπV.preimage φ'.isOpenMap

/-- **Étale base-change functoriality of smooth-center blowup towers**: pulling back any `n`-step
smooth-center blowup tower `π : Y ⟶ X` along an étale `k`-morphism `φ : U ⟶ X` produces a
Cartesian square whose left vertical morphism `π' : Y' ⟶ U` is an `n`-step smooth-center blowup
tower over `k` and whose top horizontal morphism `φ' : Y' ⟶ Y` is étale. -/
theorem IsSmoothBlowupTower.pullback_of_etale {k : Type u} [Field k] {n : ℕ} {Y X U : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))] [Scheme.Over U (Spec (.of k))]
    {π : Y ⟶ X} (hπ : IsSmoothBlowupTower k n π)
    (φ : U ⟶ X) [φ.IsOver (Spec (.of k))] [Etale φ] :
    ∃ (Y' : Scheme.{u}) (_ : Scheme.Over Y' (Spec (.of k))) (π' : Y' ⟶ U)
      (_ : π'.IsOver (Spec (.of k))) (φ' : Y' ⟶ Y) (_ : φ'.IsOver (Spec (.of k))),
      Etale φ' ∧ IsPullback π' φ' φ π ∧ IsSmoothBlowupTower k n π' := by
  induction hπ generalizing U with
  | @zero Y' X' _ _ f _ _ _ =>
    have : Smooth (U ↘ Spec (.of k)) := by
      rw [← CategoryTheory.comp_over φ (Spec (.of k))]
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact ⟨U, inferInstance, 𝟙 U, inferInstance, φ ≫ inv f, inferInstance, inferInstance,
      IsPullback.of_horiz_isIso ⟨by simp⟩, IsSmoothBlowupTower.id k U⟩
  | @succ n' Y' X' _ _ _ C _ _ hbl g hg_over _ ih =>
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (X' ↘ Spec (.of k))⟩
    have : g.IsOver (Spec (.of k)) := hg_over; have : Flat φ := inferInstance
    have : Smooth (U ↘ Spec (.of k)) := by
      rw [← CategoryTheory.comp_over φ (Spec (.of k))]
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    let C_U : U.IdealSheafData := C.comap φ
    let : C_U.blowup.Over (Spec (.of k)) := ⟨C_U.blowupToBase ≫ (U ↘ Spec (.of k))⟩
    let φ_bl : C_U.blowup ⟶ C.blowup := C.blowupMap φ
    have : Etale φ_bl := AlgebraicGeometry.MaximalContactBlowup.FlatTransform.etale_blowupMap C φ
    have : φ_bl.IsOver (Spec (.of k)) := ⟨by
      change C.blowupMap φ ≫ C.blowupToBase ≫ (X' ↘ Spec (.of k)) =
        C_U.blowupToBase ≫ (U ↘ Spec (.of k))
      rw [← Category.assoc, C.blowupMap_blowupToBase φ, Category.assoc, CategoryTheory.comp_over]⟩
    have hpb_bot : IsPullback C_U.blowupToBase φ_bl φ C.blowupToBase :=
      (IsPullback.of_hasPullback φ C.blowupToBase).of_iso
        (AlgebraicGeometry.MaximalContactBlowup.FlatTransform.blowupBaseChangeIso C φ).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [C_U]) (by simp [φ_bl]) (by simp) (by simp)
    have : IsModification C_U.blowupToBase := isModification_of_isPullback_etale hpb_bot
    have : Smooth (C_U.subscheme ↘ Spec (.of k)) := by
      let p : C_U.subscheme ⟶ C.subscheme := (C.comapIso φ).hom ≫ pullback.snd φ C.subschemeι
      have hp_w : p ≫ C.subschemeι = C_U.subschemeι ≫ φ := by
        dsimp only [p, C_U]; rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          Scheme.IdealSheafData.comapIso_hom_fst]
      have : Etale (pullback.snd φ C.subschemeι) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback φ C.subschemeι) inferInstance
      have : Etale p := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      have hcomp : p ≫ (C.subscheme ↘ Spec (.of k)) = C_U.subscheme ↘ Spec (.of k) := by
        rw [Scheme.IdealSheafData.over_eq_subschemeι_comp,
          Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, hp_w, Category.assoc,
          CategoryTheory.comp_over]
      rw [← hcomp]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have hbl_U : Smooth (C_U.blowup ↘ Spec (.of k)) := by
      have : Smooth (C.blowup ↘ Spec (.of k)) := hbl
      rw [← CategoryTheory.comp_over φ_bl (Spec (.of k))]
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    obtain ⟨Y'', instOver'', g', hg'_over, φ'', hφ''_over, hφ''_et, hpb_top, hg'_tw⟩ := ih φ_bl
    have : C_U.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
    exact ⟨Y'', instOver'', g' ≫ C_U.blowupToBase, inferInstance, φ'', hφ''_over, hφ''_et,
      hpb_top.paste_horiz hpb_bot, .succ C_U hbl_U g' hg'_over hg'_tw⟩

end SmoothBlowupTower

/-! ### 3. Point-Blowup Upgrade and Coherent Ideal Principalization in Characteristic Zero -/

section IdealPrincipalizationCharZero

/-- In characteristic zero, every closed-point blowup tower on a smooth surface `Y` is a
smooth-center blowup tower over `Spec k`. -/
theorem isSmoothBlowupTower_of_isPointBlowupTower_charZero (k : Type u) [Field k] [CharZero k]
    {n : ℕ} {Z Y : Scheme.{u}} [instZ : Scheme.Over Z (Spec (.of k))]
    [instY : Scheme.Over Y (Spec (.of k))] [hsm : Smooth (Y ↘ Spec (.of k))]
    {f : Z ⟶ Y} [hf_over : f.IsOver (Spec (.of k))] (hf : IsPointBlowupTower n f) :
    IsSmoothBlowupTower k n f := by
  revert instZ instY hsm hf_over
  induction hf with
  | zero f => intro _ _ _ _; exact .zero f
  | @succ n' Z' Y' _ hdimY y hy g hg ih =>
    intro _ _ _ _; let hyc := isClosed_singleton_of_coheight_eq_two hdimY hy
    let C := pointIdeal Y' y hyc; have : IsRegular Y' := IsRegular.of_smooth (Y' ↘ Spec (.of k))
    have : Smooth (C.subscheme ↘ Spec (.of k)) := smooth_subscheme_pointIdeal_charZero k y hyc
    have : IsModification C.blowupToBase := isModification_pointBlowupToBase hdimY hy
    have : IsRegular C.blowup := (isRegular_and_dim_pointBlowup hdimY hy).1
    let : C.blowup.Over (Spec (.of k)) := ⟨C.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
    have : LocallyOfFiniteType (C.blowup ↘ Spec (.of k)) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have hbl : Smooth (C.blowup ↘ Spec (.of k)) :=
      smooth_of_isRegular_locallyOfFiniteType_charZero k (C.blowup ↘ Spec (.of k))
    have hg_over : g.IsOver (Spec (.of k)) := ⟨by
      change g ≫ C.blowupToBase ≫ (Y' ↘ Spec (.of k)) = Z' ↘ Spec (.of k)
      rw [← Category.assoc, CategoryTheory.comp_over]⟩
    exact .succ C hbl g hg_over (ih (hf_over := hg_over))

private lemma comap_eq_top_of_disjoint_support {X Y : Scheme.{u}} (f : X ⟶ Y)
    {I : Y.IdealSheafData} (h : (Set.range f) ⊆ (I.support.compl : Set Y)) :
    I.comap f = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]; ext x
  simp only [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Closeds.coe_bot,
    Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact h ⟨x, rfl⟩

private lemma dense_support_compl_of_isEffectiveCartier {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) : Dense (D.support.compl : Set X) := by
  refine dense_iff_inter_open.mpr fun W hW ⟨x, hxW⟩ ↦ ?_
  obtain ⟨U, hUW, hxU, a, ha, hUa⟩ := hD.exists_eq_span_singleton_le ⟨W, hW⟩ hxW
  have : Nontrivial Γ(X, U) := RingHom.domain_nontrivial (X.presheaf.germ U.1 x hxU).hom
  have hnot_nil : a ∉ nilradical Γ(X, U) := fun ⟨n, hn⟩ ↦
    zero_ne_one ((ha.pow n) (by
      change a ^ n * 0 = a ^ n * 1; rw [Ideal.mem_bot.mp hn, zero_mul, zero_mul]))
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot_nil; push Not at hnot_nil
  obtain ⟨p, hp, hap⟩ := hnot_nil
  refine ⟨U.2.fromSpec ⟨p, hp⟩, hUW (U.2.range_fromSpec.le ⟨⟨p, hp⟩, rfl⟩), fun hmem ↦ hap ?_⟩
  have hmem' : (⟨p, hp⟩ : PrimeSpectrum Γ(X, U)) ∈ PrimeSpectrum.zeroLocus (D.ideal U : Set _) :=
    (Set.ext_iff.mp (D.fromSpec_preimage_support U.2) ⟨p, hp⟩).mp hmem
  rwa [PrimeSpectrum.mem_zeroLocus, hUa, SetLike.coe_subset_coe,
    Ideal.span_singleton_le_iff_mem] at hmem'

/-- **Coherent Ideal Principalization in Characteristic Zero** (Hironaka 1964, Main Theorem II;
Bierstone--Milman 1997, Theorem 1.10; Koll\'ar 2007, Theorem 3.26): for any quasi-compact smooth
variety `X` of dimension at most `2` over a field `k` of characteristic zero and any coherent
(quasi-coherent) ideal sheaf `I : X.IdealSheafData` with dense open support complement, there
exist a finite tower of smooth-center blowups `π : X' ⟶ X` over `Spec k` and a simple (regular)
normal crossings exceptional divisor `E` on `X'` such that:
1. `π` is projective and principalizes `I` (`I.comap π` is locally principal / effective Cartier);
2. `(I.comap π).radical`, `E`, and `((I.comap π) * E).radical` are all regular normal crossings
   divisors on `X'`, with `(E.support : Set X') = π.exceptionalLocus`;
3. `π` restricts to an isomorphism over every open subscheme `U ⊆ X` on which `I.comap U.ι` is
   already effective Cartier with regular normal crossings radical. -/
theorem coherentIdeal_principalization_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ 2)
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (n : ℕ) (X' : Scheme.{u}) (_ : Scheme.Over X' (Spec (.of k)))
      (π : X' ⟶ X) (_ : π.IsOver (Spec (.of k))) (E : X'.IdealSheafData),
      IsSmoothBlowupTower k n π ∧
      IsPrincipalization I π ∧
      IsProjective π ∧
      (I.comap π).radical.IsRegularNormalCrossings ∧
      E.IsRegularNormalCrossings ∧
      (E.support : Set X') = π.exceptionalLocus ∧
      ((I.comap π) * E).radical.IsRegularNormalCrossings ∧
      (∀ U : X.Opens,
        (I.comap U.ι).IsEffectiveCartier →
        (I.comap U.ι).radical.IsRegularNormalCrossings →
        IsIso (π ∣_ U)) := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType_quasiCompact k X
  obtain ⟨n₁, X₁, h₁, hh₁_pt, hh₁_cart, hh₁_iso⟩ :=
    exists_pointBlowupTower_principalization hdim I hI
  have hreg₁_dim := hh₁_pt.isRegular_and_dim hdim; have : IsRegular X₁ := hreg₁_dim.1
  have : IsModification h₁ := hh₁_pt.isModification
  have : IsProjective h₁ := hh₁_pt.isProjective_of_isNoetherian
  have : IsNoetherian X₁ := isNoetherian_of_finiteType h₁
  let : X₁.Over (Spec (.of k)) := ⟨h₁ ≫ (X ↘ Spec (.of k))⟩
  have : h₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X₁ ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsJ2Scheme X₁ := isJ2Scheme_of_locallyOfFiniteType_perfectField k (X₁ ↘ Spec (.of k))
  have : IsNagataScheme X₁ := IsNagataScheme.of_locallyOfFiniteType_field (X₁ ↘ Spec (.of k))
  have hN1₁ : HasN1Curves X₁ := HasN1Curves.of_isNagataScheme X₁
  obtain ⟨E₁, hE₁_rnc, hE₁_supp⟩ :=
    hh₁_pt.exists_isRegularNormalCrossings_preimage_union_exceptional hdim
      (Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular X)
  have hE₁_exc : (E₁.support : Set X₁) = h₁.exceptionalLocus := by
    simpa only [Scheme.IdealSheafData.support_top, Closeds.coe_bot, Set.preimage_empty,
      Set.empty_union] using hE₁_supp
  let D₁ : X₁.IdealSheafData := ((I.comap h₁) * E₁).radical
  have hD₁_dense : Dense (D₁.support.compl : Set X₁) := by
    have hprod_cart := TauCeti.isEffectiveCartier_mul hh₁_cart hE₁_rnc.isEffectiveCartier
    have hcompl : (D₁.support.compl : Set X₁) = (((I.comap h₁) * E₁).support.compl : Set X₁) := by
      ext x; change x ∉ (D₁.support : Set X₁) ↔ x ∉ (((I.comap h₁) * E₁).support : Set X₁)
      simp only [D₁, Scheme.IdealSheafData.support_radical]
    rw [hcompl]; exact dense_support_compl_of_isEffectiveCartier hprod_cart
  obtain ⟨n₂, X₂, h₂, hh₂_pt, ⟨B, hB_rnc, hB_supp⟩, hh₂_iso⟩ :=
    exists_pointBlowupTower_isRegularNormalCrossings hreg₁_dim.2 hN1₁ D₁ hD₁_dense
  let π : X₂ ⟶ X := h₂ ≫ h₁; let : X₂.Over (Spec (.of k)) := ⟨π ≫ (X ↘ Spec (.of k))⟩
  have : π.IsOver (Spec (.of k)) := ⟨rfl⟩; have hπ_pt : IsPointBlowupTower (n₂ + n₁) π :=
    hh₂_pt.comp hh₁_pt
  have hπ_smooth := isSmoothBlowupTower_of_isPointBlowupTower_charZero k hπ_pt
  have : IsRegular X₂ := (hπ_pt.isRegular_and_dim hdim).1
  have : IsModification h₂ := hh₂_pt.isModification; have : IsModification π := hπ_pt.isModification
  have hIπ_cart : (I.comap π).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.isEffectiveCartier_comap_of_isBirational hh₁_cart h₂
  obtain ⟨E, hE_rnc, hE_supp0⟩ :=
    hπ_pt.exists_isRegularNormalCrossings_preimage_union_exceptional hdim
      (Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular X)
  have hE_exc : (E.support : Set X₂) = π.exceptionalLocus := by
    simpa only [Scheme.IdealSheafData.support_top, Closeds.coe_bot, Set.preimage_empty,
      Set.empty_union] using hE_supp0
  have : Surjective h₂ := ⟨hh₂_pt.surjective⟩
  have hcomb_supp : (((I.comap π) * E).support : Set X₂) = (B.support : Set X₂) := by
    rw [hB_supp, Scheme.IdealSheafData.support_mul, Closeds.coe_sup, hE_exc,
      Scheme.Hom.exceptionalLocus_comp_of_isReduced h₂ h₁]
    simp only [D₁, π, Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_mul,
      Scheme.IdealSheafData.support_comap, Closeds.coe_sup, Closeds.coe_preimage, hE₁_exc,
      Set.preimage_union, Set.union_assoc]; rfl
  have hcomb_rad_eq : ((I.comap π) * E).radical = B := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support,
      ← B.isReduced_subscheme_iff_radical_eq.mp hB_rnc.isReduced_subscheme,
      ← Scheme.IdealSheafData.vanishingIdeal_support, Closeds.ext hcomb_supp]
  have hcomb_rnc : ((I.comap π) * E).radical.IsRegularNormalCrossings := hcomb_rad_eq ▸ hB_rnc
  have hIπ_rad_rnc : (I.comap π).radical.IsRegularNormalCrossings :=
    hcomb_rnc.radical_of_isEffectiveCartier_of_le_radical hIπ_cart
      (fun _ ↦ Ideal.radical_mono Ideal.mul_le_left)
  have hπ_iso : ∀ U : X.Opens, (I.comap U.ι).IsEffectiveCartier →
      (I.comap U.ι).radical.IsRegularNormalCrossings → IsIso (π ∣_ U) := by
    intro U hU_cart hU_rnc; have : IsIso (h₁ ∣_ U) := hh₁_iso U hU_cart
    let V : X₁.Opens := h₁ ⁻¹ᵁ U
    have hE₁_V : E₁.comap V.ι = ⊤ := comap_eq_top_of_disjoint_support V.ι fun _ ⟨z, hz⟩ ↦ by
      rw [← hz]; change V.ι z ∉ (E₁.support : Set X₁); rw [hE₁_exc]
      exact fun hex ↦ hex ((h₁.le_maxIsoOpen_iff.mpr inferInstance) z.2)
    have hD₁_V : D₁.comap V.ι = (I.comap U.ι).radical.comap (h₁ ∣_ U) := by
      dsimp only [D₁]; rw [comap_radical_of_isOpenImmersion, Scheme.IdealSheafData.comap_mul, hE₁_V,
        Scheme.IdealSheafData.mul_top, ← Scheme.IdealSheafData.comap_comp, ← morphismRestrict_ι,
        Scheme.IdealSheafData.comap_comp, ← comap_radical_of_isOpenImmersion]
    rw [morphismRestrict_comp h₂ h₁ U]
    exact IsIso.comp_isIso' (hh₂_iso V (hD₁_V ▸ hU_rnc.of_isIso (h₁ ∣_ U))) (hh₁_iso U hU_cart)
  have hIπ_princ : IsPrincipalization I π :=
    { toIsDesingularization :=
        { toIsModification := inferInstance, isRegular_source := inferInstance }
      isEffectiveCartier_comap := hIπ_cart
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun U hU ↦ by
        have hIU : I.comap U.ι = ⊤ := comap_eq_top_of_disjoint_support U.ι fun _ ⟨u, hu⟩ ↦
          (hU (hu ▸ u.2)).2
        have : IsRegular U.toScheme := IsRegular.of_isOpenImmersion U.ι
        refine hπ_iso U (hIU ▸ Scheme.IdealSheafData.isEffectiveCartier_top _) ?_
        rw [hIU, Scheme.IdealSheafData.radical_top]
        exact Scheme.IdealSheafData.isRegularNormalCrossings_top_of_isRegular U.toScheme }
  exact ⟨n₂ + n₁, X₂, inferInstance, π, inferInstance, E, hπ_smooth, hIπ_princ,
    hπ_pt.isProjective_of_isNoetherian, hIπ_rad_rnc, hE_rnc, hE_exc, hcomb_rnc, hπ_iso⟩

/-- **Étale pullback of characteristic-zero principalizations**: given any smooth-center blowup
tower `π : X' ⟶ X` principalizing `I` and any étale `k`-morphism `φ : U ⟶ X`, the Cartesian
pullback `π' : U' ⟶ U` is a smooth-center blowup tower of the same length principalizing
`I.comap φ`. -/
theorem coherentIdeal_principalization_pullback_of_etale (k : Type u) [Field k]
    {n : ℕ} {X' X U : Scheme.{u}} [Scheme.Over X' (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [Scheme.Over U (Spec (.of k))] {I : X.IdealSheafData} {π : X' ⟶ X}
    (hπ : IsSmoothBlowupTower k n π) (hprinc : IsPrincipalization I π)
    (φ : U ⟶ X) [φ.IsOver (Spec (.of k))] [Etale φ] :
    ∃ (U' : Scheme.{u}) (_ : Scheme.Over U' (Spec (.of k))) (π' : U' ⟶ U)
      (_ : π'.IsOver (Spec (.of k))) (φ' : U' ⟶ X') (_ : φ'.IsOver (Spec (.of k))),
      Etale φ' ∧ IsPullback π' φ' φ π ∧ IsSmoothBlowupTower k n π' ∧
      IsPrincipalization (I.comap φ) π' := by
  obtain ⟨U', instOver', π', hπ'_over, φ', hφ'_over, hφ'_et, hpb, hπ'_tw⟩ := hπ.pullback_of_etale φ
  have : Smooth (X ↘ Spec (.of k)) := hπ.smooth_target
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have : IsModification π' := hπ'_tw.isModification
  have : IsRegular U' := hπ'_tw.isRegular_source; have : Flat φ' := inferInstance
  have hcart : ((I.comap φ).comap π').IsEffectiveCartier := by
    rw [← Scheme.IdealSheafData.comap_comp, hpb.w, Scheme.IdealSheafData.comap_comp]
    exact hprinc.isEffectiveCartier_comap.comap φ'
  have hprinc' : IsPrincipalization (I.comap φ) π' :=
    { toIsDesingularization :=
        { toIsModification := inferInstance, isRegular_source := inferInstance }
      isEffectiveCartier_comap := hcart
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun W hW ↦ by
        let V : X.Opens := I.support.compl
        have : IsIso (π ∣_ V) := hprinc.isIso_morphismRestrict_of_subset_regularLocus_diff_support
          V fun x hx ↦ ⟨Scheme.mem_regularLocus.mpr (IsRegular.isRegularLocalRing_stalk x), hx⟩
        have : IsIso (π' ∣_ (φ ⁻¹ᵁ V)) := isIso_morphismRestrict_of_isPullback hpb V
        have hWle : W ≤ φ ⁻¹ᵁ V := fun u hu ↦ by
          have hmem : u ∉ ((I.comap φ).support : Set U) := (hW hu).2
          rwa [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Set.mem_preimage] at hmem
        exact π'.le_maxIsoOpen_iff.mp (hWle.trans (π'.le_maxIsoOpen_iff.mpr inferInstance)) }
  exact ⟨U', instOver', π', hπ'_over, φ', hφ'_over, hφ'_et, hpb, hπ'_tw, hprinc'⟩

end IdealPrincipalizationCharZero

/-! ### 4. Arbitrary-Dimension Monomial, Binomial Quasi-Ordinary, and Maximal-Contact Reductions -/

section ArbitraryDimensionReductions

open _root_.AlgebraicGeometry.EmbeddedDesingularization
open _root_.AlgebraicGeometry.EmbeddedDesingularization.MonomialResolution
open _root_.AlgebraicGeometry.EmbeddedDesingularization.QuasiOrdinaryWeierstrass
open _root_.AlgebraicGeometry.EmbeddedDesingularization.HomogenizedIdeal
open _root_.AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact

/-- **Arbitrary-dimension canonical monomial principalization** (characteristic-free): for any
ambient dimension `n : ℕ`, any exponent tuple `a : Fin n → ℕ`, and any multiplicity `b > 0`, the
computable canonical minimal-critical coordinate-blowup tree `canonicalResolutionTree a b hb` has
root exponent `a` and resolves `(X^a, b)` in depth at most `(∑ i, a i) + 1 - b` (reducing every
leaf to `0` when `b = 1`). -/
theorem monomialIdeal_principalization {n : ℕ} (a : Fin n → ℕ) {b : ℕ} (hb : 0 < b) :
    let T := canonicalResolutionTree a b hb
    T.rootExp = a ∧
    T.IsCanonicalMonomialResolution b ∧
    T.AllLeaves (fun a' ↦ IsMonomialResolved a' b) ∧
    T.depth ≤ (∑ i : Fin n, a i) + 1 - b ∧
    (b = 1 → T.AllLeaves (fun a' ↦ a' = 0)) := by
  refine ⟨rootExp_canonicalResolutionTree a b hb,
    isCanonicalMonomialResolution_canonicalResolutionTree a b hb,
    allLeaves_resolved_canonicalResolutionTree a b hb,
    depth_canonicalResolutionTree_le a b hb, fun h1 ↦ ?_⟩
  subst h1
  exact allLeaves_eq_zero_canonicalResolutionTree_one a

/-- **Computable canonical embedded blowup tree** for the pure binomial quasi-ordinary Weierstrass
polynomial `qoPoly k b c a = z^b - c ∏ i, X_i^{a_i}`: at each unresolved node (`b ≤ ∑ i, a i`),
it blows up the unique lexicographically minimal-critical center
`MonomialResolution.canonicalMonomialCenter a b` (minimizing cardinality, then maximizing exponent
sum, then minimizing binary bitmask), avoiding any existential `Classical.choose`. -/
@[expose] def canonicalBinomialQOTree (k : Type u) [CommRing k] {n : ℕ} (b : ℕ) (c : k)
    (a : Fin n → ℕ) : QOResolutionTree k b c a :=
  if hres : ∑ i : Fin n, a i < b then QOResolutionTree.terminal hres
  else if hb0 : b = 0 then
    QOResolutionTree.blowup ∅ ⟨by omega, fun j₀ hj₀ ↦ False.elim (Finset.notMem_empty j₀ hj₀)⟩
      (fun j₀ ↦ False.elim (Finset.notMem_empty j₀.1 j₀.2))
  else
    let J := canonicalMonomialCenter a b
    have hJ : IsMinimalCriticalSubset b a J := by
      have hmc := isMinimalCritical_canonicalMonomialCenter (a := a) (b := b) hres
      exact ⟨hmc.1, hmc.2⟩
    QOResolutionTree.blowup J hJ
      (fun j₀ ↦ canonicalBinomialQOTree k b c (qoNextExp b a J j₀.1))
termination_by ∑ i : Fin n, a i
decreasing_by
  exact qoNextExp_sum_lt hJ j₀.2

/-- Predicate asserting that every blowup node of a quasi-ordinary resolution tree selects the
lexicographically canonical center `canonicalMonomialCenter`, recursively on every base chart. -/
@[expose] def IsCanonicalBinomialQOResolution {k : Type u} [CommRing k] {n b : ℕ} {c : k} :
    {a : Fin n → ℕ} → QOResolutionTree k b c a → Prop
  | _, .terminal _ => True
  | a, .blowup J _ baseCharts =>
      J = canonicalMonomialCenter a b ∧ ∀ j₀ : J, IsCanonicalBinomialQOResolution (baseCharts j₀)

/-- In the resolved base case `∑ i, a i < b`, `canonicalBinomialQOTree` is `.terminal`. -/
theorem canonicalBinomialQOTree_of_lt (k : Type u) [CommRing k] {n b : ℕ} (c : k)
    {a : Fin n → ℕ} (hres : ∑ i : Fin n, a i < b) :
    canonicalBinomialQOTree k b c a = QOResolutionTree.terminal hres := by
  rw [canonicalBinomialQOTree]; simp only [hres, ↓reduceDIte]

/-- At any unresolved node (`0 < b ≤ ∑ i, a i`), `canonicalBinomialQOTree` blows up the unique
lexicographically canonical center `canonicalMonomialCenter a b`. -/
theorem canonicalBinomialQOTree_of_ge (k : Type u) [CommRing k] {n b : ℕ} (hb : 0 < b) (c : k)
    {a : Fin n → ℕ} (hge : b ≤ ∑ i : Fin n, a i)
    (hJ : IsMinimalCriticalSubset b a (canonicalMonomialCenter a b)) :
    canonicalBinomialQOTree k b c a =
      QOResolutionTree.blowup (canonicalMonomialCenter a b) hJ
        (fun j₀ ↦ canonicalBinomialQOTree k b c
          (qoNextExp b a (canonicalMonomialCenter a b) j₀.1)) := by
  have hnot : ¬ (∑ i : Fin n, a i < b) := Nat.not_lt.mpr hge
  conv_lhs => rw [canonicalBinomialQOTree]
  simp only [hnot, hb.ne', ↓reduceDIte]

/-- Every blowup node of `canonicalBinomialQOTree k b c a` (`0 < b`) selects the canonical
lexicographic center `canonicalMonomialCenter`. -/
theorem isCanonicalBinomialQOResolution_canonicalBinomialQOTree (k : Type u) [CommRing k]
    {n b : ℕ} (hb : 0 < b) (c : k) (a : Fin n → ℕ) :
    IsCanonicalBinomialQOResolution (canonicalBinomialQOTree k b c a) := by
  suffices ∀ N : ℕ, ∀ a' : Fin n → ℕ, ∑ i : Fin n, a' i = N →
      IsCanonicalBinomialQOResolution (canonicalBinomialQOTree k b c a') from
    this (∑ i : Fin n, a i) a rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a' hsum
    by_cases hres : ∑ i : Fin n, a' i < b
    · rw [canonicalBinomialQOTree_of_lt k c hres]; trivial
    · have hmc := isMinimalCritical_canonicalMonomialCenter (a := a') (b := b) hres
      have hJ : IsMinimalCriticalSubset b a' (canonicalMonomialCenter a' b) := ⟨hmc.1, hmc.2⟩
      rw [canonicalBinomialQOTree_of_ge k hb c (Nat.le_of_not_lt hres) hJ]
      exact ⟨rfl, fun j₀ ↦ ih _ (hsum ▸ qoNextExp_sum_lt hJ j₀.2) _ rfl⟩

/-- **Arbitrary-dimension binomial quasi-ordinary Weierstrass order reduction in characteristic
zero**: for any characteristic-zero field `k`, dimension `n : ℕ`, order `b ≥ 2`, unit coefficient
`c ≠ 0`, and exponent tuple `a : Fin n → ℕ`, the computable canonical blowup tree
`canonicalBinomialQOTree k b c a` for the pure binomial `z^b - c ∏ i, X_i^{a_i}` selects
`canonicalMonomialCenter` at every blowup node, has depth at most `∑ i, a i`, and eliminates all
`k`-points of order `≥ b` on every leaf chart. -/
theorem quasiOrdinary_orderReduction_charZero (k : Type u) [Field k] [CharZero k]
    {n b : ℕ} (hb : 2 ≤ b) {c : k} (hc : c ≠ 0) (a : Fin n → ℕ) :
    let T := canonicalBinomialQOTree k b c a
    IsCanonicalBinomialQOResolution T ∧
    T.depth ≤ ∑ i : Fin n, a i ∧
    ∀ L : QOLeaf n, T.MemLeaf L →
      ∀ p : Option (Fin n) → k, ¬ HasOrderAtLeast b (L.chartPoly k b c) p := by
  dsimp only
  refine ⟨isCanonicalBinomialQOResolution_canonicalBinomialQOTree k (by omega) c a,
    QOResolutionTree.depth_le_sum (by omega : 1 ≤ b) _, fun L hL p ↦ ?_⟩
  rcases QOResolutionTree.leaf_dichotomy hb hc hL with
    ⟨_, _, rfl, -, hsmooth⟩ | ⟨_, rfl, -, hterm⟩
  · intro hord
    obtain ⟨v, hv⟩ := hsmooth p (hord [] (by simp; omega))
    exact hv (hord [v] (by simp; omega))
  · exact hterm p

/-- Full-derivative maximal-contact hypersurface predicate: `IsMaximalContactHypersurface k I b h`
asserts `0 < b`, membership of `h` in the full `(b - 1)`-th Hasse--Schmidt derivative ideal
`derivStep k (b - 1) I` generated by all coordinate derivatives of order at most `b - 1`, and unit
transverse derivative `∂_z h = 1`. -/
@[expose] def IsMaximalContactHypersurface {σ : Type u} (k : Type u) [CommRing k]
    (I : Ideal (MvPolynomial (Option σ) k)) (b : ℕ) (h : MvPolynomial (Option σ) k) : Prop :=
  0 < b ∧ h ∈ HomogenizedIdeal.derivStep k (b - 1) I ∧
    MvPolynomial.pderiv (none : Option σ) h = 1

/-- Definitional characterization of `IsMaximalContactHypersurface`. -/
theorem isMaximalContactHypersurface_iff {σ : Type u} (k : Type u) [CommRing k]
    {I : Ideal (MvPolynomial (Option σ) k)} {b : ℕ} {h : MvPolynomial (Option σ) k} :
    IsMaximalContactHypersurface k I b h ↔
      0 < b ∧ h ∈ HomogenizedIdeal.derivStep k (b - 1) I ∧
        MvPolynomial.pderiv (none : Option σ) h = 1 := Iff.rfl

/-- Every Tschirnhaus `MaximalContactHypersurface` satisfies `IsMaximalContactHypersurface`. -/
theorem IsMaximalContactHypersurface.of_tschirnhaus {σ : Type u} {k : Type u} [CommRing k]
    {I : Ideal (MvPolynomial (Option σ) k)} {b : ℕ}
    (D : MaximalContactHypersurface σ k I b) :
    IsMaximalContactHypersurface k I b D.carrier :=
  ⟨D.pos_mult, zDerivIdeal_le_derivStep k (b - 1) I D.carrier_mem_zDerivIdeal,
    D.pderiv_none_carrier⟩

/-- Base-coordinate shift `u_h ∈ k[X_σ]` extracted as the `z^0`-coefficient of `h`. -/
@[expose] noncomputable def contactBaseShiftOf {σ : Type u} {k : Type u} [CommRing k]
    (h : MvPolynomial (Option σ) k) : MvPolynomial σ k :=
  (MvPolynomial.optionEquivLeft k σ h).coeff 0

/-- Definitional equation for `contactBaseShiftOf`. -/
theorem contactBaseShiftOf_def {σ : Type u} {k : Type u} [CommRing k]
    (h : MvPolynomial (Option σ) k) :
    contactBaseShiftOf h = (MvPolynomial.optionEquivLeft k σ h).coeff 0 := rfl

/-- Restriction of W\l{}odarczyk's homogenized ideal `ℋ(I, b)` to the hypersurface `V(h)`
(`z = -u_h`). -/
@[expose] noncomputable def restrictWlodarczykIdeal {σ : Type u} [DecidableEq σ] (k : Type u)
    [CommRing k] (I : Ideal (MvPolynomial (Option σ) k)) (b : ℕ)
    (h : MvPolynomial (Option σ) k) : Ideal (MvPolynomial σ k) :=
  (restrictHyperplaneShear (none : Option σ)
    (MvPolynomial.rename Option.some (contactBaseShiftOf h)) (wlodarczykIdeal k I b)).map
      (MvPolynomial.renameEquiv k (baseOptionEquiv σ)).toRingHom

/-- Definitional equation for `restrictWlodarczykIdeal`. -/
theorem restrictWlodarczykIdeal_def {σ : Type u} [DecidableEq σ] (k : Type u) [CommRing k]
    (I : Ideal (MvPolynomial (Option σ) k)) (b : ℕ) (h : MvPolynomial (Option σ) k) :
    restrictWlodarczykIdeal k I b h =
      (restrictHyperplaneShear (none : Option σ)
        (MvPolynomial.rename Option.some (contactBaseShiftOf h)) (wlodarczykIdeal k I b)).map
          (MvPolynomial.renameEquiv k (baseOptionEquiv σ)).toRingHom := rfl

/-- Restriction of the factorial-weight tuned ideal `𝒯(I, b)` to `V(h)` (`z = -u_h`). -/
@[expose] noncomputable def restrictTunedIdeal {σ : Type u} [DecidableEq σ] (k : Type u)
    [CommRing k] (I : Ideal (MvPolynomial (Option σ) k)) (b : ℕ)
    (h : MvPolynomial (Option σ) k) : Ideal (MvPolynomial σ k) :=
  (restrictHyperplaneShear (none : Option σ)
    (MvPolynomial.rename Option.some (contactBaseShiftOf h)) (tunedIdeal k I b)).map
      (MvPolynomial.renameEquiv k (baseOptionEquiv σ)).toRingHom

/-- Definitional equation for `restrictTunedIdeal`. -/
theorem restrictTunedIdeal_def {σ : Type u} [DecidableEq σ] (k : Type u) [CommRing k]
    (I : Ideal (MvPolynomial (Option σ) k)) (b : ℕ) (h : MvPolynomial (Option σ) k) :
    restrictTunedIdeal k I b h =
      (restrictHyperplaneShear (none : Option σ)
        (MvPolynomial.rename Option.some (contactBaseShiftOf h)) (tunedIdeal k I b)).map
          (MvPolynomial.renameEquiv k (baseOptionEquiv σ)).toRingHom := rfl

private lemma eq_X_none_add_contactBaseShiftOf {σ : Type u} {k : Type u} [Field k] [CharZero k]
    {h : MvPolynomial (Option σ) k} (hder : MvPolynomial.pderiv (none : Option σ) h = 1) :
    h = MvPolynomial.X none + MvPolynomial.rename Option.some (contactBaseShiftOf h) := by
  have hren (q : MvPolynomial σ k) :
      MvPolynomial.optionEquivLeft k σ (MvPolynomial.rename Option.some q) = Polynomial.C q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ s ih => simp [ih]
  apply (MvPolynomial.optionEquivLeft k σ).injective
  have hd : Polynomial.derivative (MvPolynomial.optionEquivLeft k σ h) = 1 := by
    rw [← optionEquivLeft_pderiv_none, hder, map_one]
  rw [map_add, MvPolynomial.optionEquivLeft_X_none, contactBaseShiftOf, hren]
  refine (fun hx ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ hx)) fun n ↦ ?_
  rcases n with _ | _ | m
  · simp
  · simpa [Polynomial.coeff_derivative] using congrArg (fun p ↦ p.coeff 0) hd
  · have hcm := congrArg (fun p ↦ p.coeff (m + 1)) hd
    rw [Polynomial.coeff_derivative, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (fun hm ↦ absurd hm (Nat.succ_ne_zero m))] at hcm
    have hm_ne : ((m + 2 : ℕ) : MvPolynomial σ k) ≠ 0 := fun h0 ↦
      (Nat.cast_ne_zero (R := k)).mpr (Nat.succ_ne_zero (m + 1))
        (by simpa only [map_natCast, map_zero] using congrArg MvPolynomial.constantCoeff h0)
    have hcast : ((m + 1 : ℕ) : MvPolynomial σ k) + 1 = ((m + 2 : ℕ) : MvPolynomial σ k) := by
      norm_cast
    rw [hcast] at hcm
    simp [(mul_eq_zero.mp hcm).resolve_right hm_ne, Polynomial.coeff_X]

private lemma notMem_vars_rename_some {σ : Type u} {k : Type u} [CommRing k]
    (q : MvPolynomial σ k) : (none : Option σ) ∉ (MvPolynomial.rename Option.some q).vars := by
  classical
  intro hmem; obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Option.some q hmem)
  exact Option.some_ne_none s hs

private lemma restrictHyperplaneShear_eq_of_map_shear {σ : Type u} [DecidableEq σ] {k : Type u}
    [CommRing k] {J : Ideal (MvPolynomial (Option σ) k)} {u₁ u₂ : MvPolynomial (Option σ) k}
    (hδ_vars : (none : Option σ) ∉ (u₂ - u₁).vars)
    (hinv : J.map (shearAlgEquiv (none : Option σ) (u₂ - u₁) hδ_vars).toRingHom = J) :
    restrictHyperplaneShear (none : Option σ) u₁ J =
      restrictHyperplaneShear (none : Option σ) u₂ J := by
  have halg :
      (projBaseAlgHom k (none : Option σ)).comp (substVarAlgHom (none : Option σ) (-u₁)) =
        ((projBaseAlgHom k (none : Option σ)).comp (substVarAlgHom (none : Option σ) (-u₂))).comp
          (shearAlgEquiv (none : Option σ) (u₂ - u₁) hδ_vars).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro o
    cases o with
    | none =>
      change projBaseAlgHom k none (substVarAlgHom none (-u₁) (MvPolynomial.X none)) =
        projBaseAlgHom k none (substVarAlgHom none (-u₂)
          (substVarAlgHom none (MvPolynomial.X none + (u₂ - u₁)) (MvPolynomial.X none)))
      rw [substVarAlgHom_X_same, substVarAlgHom_X_same, map_add, substVarAlgHom_X_same,
        substVarAlgHom_eq_self_of_notMem_vars hδ_vars, show -u₂ + (u₂ - u₁) = -u₁ by ring]
    | some s =>
      have hne : (some s : Option σ) ≠ none := Option.some_ne_none s
      change projBaseAlgHom k none (substVarAlgHom none (-u₁) (MvPolynomial.X (some s))) =
        projBaseAlgHom k none (substVarAlgHom none (-u₂)
          (substVarAlgHom none (MvPolynomial.X none + (u₂ - u₁)) (MvPolynomial.X (some s))))
      rw [substVarAlgHom_X_of_ne hne, substVarAlgHom_X_of_ne hne, substVarAlgHom_X_of_ne hne]
  have hcomp :
      ((projBaseAlgHom k (none : Option σ)).comp (substVarAlgHom (none : Option σ) (-u₁))).toRingHom
        = ((projBaseAlgHom k (none : Option σ)).comp
            (substVarAlgHom (none : Option σ) (-u₂))).toRingHom.comp
              (shearAlgEquiv (none : Option σ) (u₂ - u₁) hδ_vars).toRingHom := by rw [halg]; rfl
  change J.map ((projBaseAlgHom k (none : Option σ)).comp
    (substVarAlgHom (none : Option σ) (-u₁))).toRingHom =
    J.map ((projBaseAlgHom k (none : Option σ)).comp
      (substVarAlgHom (none : Option σ) (-u₂))).toRingHom
  rw [hcomp, ← Ideal.map_map, hinv]

/-- **Arbitrary-ideal maximal-contact invariance in characteristic zero** (W\l{}odarczyk 2005,
Theorem 3.6.3; Koll\'ar 2007, Theorem 3.89): over any characteristic-zero field `k`, for any ideal
`I ⊆ k[X_σ, z]` and any two full-derivative maximal-contact hypersurfaces `h₁, h₂` satisfying
`IsMaximalContactHypersurface k I b`, the restricted W\l{}odarczyk homogenized ideals and tuned
ideals coincide identically. -/
theorem maximalContact_homogenized_invariance_charZero {σ : Type u} [DecidableEq σ]
    (k : Type u) [Field k] [CharZero k] {I : Ideal (MvPolynomial (Option σ) k)} {b : ℕ}
    {h₁ h₂ : MvPolynomial (Option σ) k}
    (hh₁ : IsMaximalContactHypersurface k I b h₁)
    (hh₂ : IsMaximalContactHypersurface k I b h₂) :
    restrictWlodarczykIdeal k I b h₁ = restrictWlodarczykIdeal k I b h₂ ∧
    restrictTunedIdeal k I b h₁ = restrictTunedIdeal k I b h₂ := by
  let u₁ : MvPolynomial (Option σ) k := MvPolynomial.rename Option.some (contactBaseShiftOf h₁)
  let u₂ : MvPolynomial (Option σ) k := MvPolynomial.rename Option.some (contactBaseShiftOf h₂)
  have hδ_eq : u₂ - u₁ = h₂ - h₁ := by
    have heq₁ := eq_X_none_add_contactBaseShiftOf hh₁.2.2
    have heq₂ := eq_X_none_add_contactBaseShiftOf hh₂.2.2
    linear_combination heq₁ - heq₂
  have hδ_mem : u₂ - u₁ ∈ derivStep k (b - 1) I := hδ_eq ▸ Ideal.sub_mem _ hh₂.2.1 hh₁.2.1
  have hδ_vars : (none : Option σ) ∉ (u₂ - u₁).vars :=
    (pderiv_eq_zero_iff_notMem_vars (none : Option σ) _).mp (by
      rw [map_sub, MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_rename_some _),
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_rename_some _), sub_self])
  exact ⟨by
    simp only [restrictWlodarczykIdeal]
    rw [restrictHyperplaneShear_eq_of_map_shear hδ_vars
      (map_shearAlgEquiv_wlodarczykIdeal I b none hδ_mem hδ_vars)], by
    simp only [restrictTunedIdeal]
    rw [restrictHyperplaneShear_eq_of_map_shear hδ_vars
      (map_shearAlgEquiv_tunedIdeal I b none hδ_mem hδ_vars)]⟩

/-- **Arbitrary-dimension maximal-contact invariance for Weierstrass polynomials** (W\l{}odarczyk
2005; Koll\'ar 2007, \S 3.5): over any characteristic-zero field `k`, for any order-`b` Weierstrass
polynomial `f ∈ k[X_σ][z]` and any two full-derivative maximal-contact hypersurfaces `h₁, h₂`
satisfying `IsMaximalContactHypersurface k ⟨f⟩ b` (for example `z + x²` for `z² - x³`), the
restricted W\l{}odarczyk homogenized ideals and tuned ideals agree identically, and the tuned
rational singular locus coincides with that of the depressed Tschirnhaus coefficient ideal. -/
theorem maximalContact_tunedRestriction_invariance_charZero {σ : Type u} [DecidableEq σ]
    (k : Type u) [Field k] [CharZero k] {b : ℕ} {f : Polynomial (MvPolynomial σ k)}
    (hw : IsWeierstrassOfOrder b f)
    {h₁ h₂ : MvPolynomial (Option σ) k}
    (hh₁ : IsMaximalContactHypersurface k
      (Ideal.span {(MvPolynomial.optionEquivLeft k σ).symm f}) b h₁)
    (hh₂ : IsMaximalContactHypersurface k
      (Ideal.span {(MvPolynomial.optionEquivLeft k σ).symm f}) b h₂) :
    let I := Ideal.span {(MvPolynomial.optionEquivLeft k σ).symm f}
    restrictWlodarczykIdeal k I b h₁ = restrictWlodarczykIdeal k I b h₂ ∧
    restrictTunedIdeal k I b h₁ = restrictTunedIdeal k I b h₂ ∧
    ratSingLocus (restrictTunedIdeal k I b h₁) b.factorial =
      (coeffMarkedIdeal (tschirnhausCentered f) b).singLocus := by
  let I : Ideal (MvPolynomial (Option σ) k) :=
    Ideal.span {(MvPolynomial.optionEquivLeft k σ).symm f}
  have hinv := maximalContact_homogenized_invariance_charZero k hh₁ hh₂
  let D₀ := tschirnhausMaximalContact hw (Ideal.subset_span (Set.mem_singleton _))
  have hh₀ := IsMaximalContactHypersurface.of_tschirnhaus D₀
  have heq₀ : restrictTunedIdeal k I b h₁ = restrictContactTunedIdeal D₀ :=
    (maximalContact_homogenized_invariance_charZero k hh₁ hh₀).2
  exact ⟨hinv.1, hinv.2, heq₀ ▸ ratSingLocus_restrictContactTunedIdeal_eq_coeffSingLocus hw D₀⟩

end ArbitraryDimensionReductions

/-! ### 5. Concrete Ground Examples and Drop-One Sharpness Obstructions -/

section GroundExamplesAndObstructions

private lemma topologicalKrullDim_affinePlaneRat_le_two :
    topologicalKrullDim (Spec (.of (MvPolynomial (Fin 2) ℚ))) ≤ 2 := by
  have h1 : topologicalKrullDim (Spec (.of (MvPolynomial (Fin 2) ℚ))) =
      ringKrullDim (MvPolynomial (Fin 2) ℚ) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin 2) ℚ)
  rw [h1, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact le_rfl

/-- **Concrete `1`-step smooth-center principalization on `𝔸²_ℚ`**: blowing up the smooth
origin center `I = (X₀, X₁)` on `𝔸²_ℚ` yields a nontrivial `1`-step smooth-center blowup tower
over `ℚ` that principalizes `I` with regular normal crossings exceptional divisor cutting out
the total transform. -/
theorem affinePlaneOrigin_principalization_rat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let I : X.IdealSheafData := affinePlaneOriginIdealSheaf
    let π : I.blowup ⟶ X := I.blowupToBase
    let _ : I.blowup.Over (Spec (.of ℚ)) := ⟨π ≫ (X ↘ Spec (.of ℚ))⟩
    ¬ I.IsEffectiveCartier ∧
    IsSmoothBlowupTower ℚ 1 π ∧
    ¬ IsIso π ∧
    IsPrincipalization I π ∧
    I.exceptionalIdealSheaf.IsRegularNormalCrossings ∧
    (I.exceptionalIdealSheaf.support : Set I.blowup) = π.exceptionalLocus := by
  dsimp only; let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let I : X.IdealSheafData := affinePlaneOriginIdealSheaf; let π : I.blowup ⟶ X := I.blowupToBase
  let : I.blowup.Over (Spec (.of ℚ)) := ⟨π ≫ (X ↘ Spec (.of ℚ))⟩
  have : π.IsOver (Spec (.of ℚ)) := ⟨rfl⟩
  have hbase := exists_embeddedLogPrincipalization_origin_affinePlaneRat
  have hlog : IsLogResolution ℚ I π := hbase.2.2.1; have hniso : ¬ IsIso π := hbase.2.2.2.2.1
  have hE_nc : I.exceptionalIdealSheaf.IsNormalCrossings ℚ := hbase.2.2.2.2.2.1
  have hE_supp : (I.exceptionalIdealSheaf.support : Set I.blowup) = π.exceptionalLocus :=
    hbase.2.2.2.2.2.2.2
  have hnot_cart : ¬ I.IsEffectiveCartier := fun hcart ↦ hniso (I.isIso_blowupToBase_iff.mpr hcart)
  have : IsModification π := hlog.toIsPrincipalization.toIsModification
  have : IsRegular I.blowup := hlog.toIsPrincipalization.isRegular_source
  have : Smooth (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (I.blowup ↘ Spec (.of ℚ)) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hbl_smooth : Smooth (I.blowup ↘ Spec (.of ℚ)) :=
    smooth_of_isRegular_locallyOfFiniteType_charZero ℚ (I.blowup ↘ Spec (.of ℚ))
  let q0 : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) :=
    ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ), RingHom.ker_isPrime _⟩
  have hq0_max : q0.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun q ↦ ⟨MvPolynomial.C q, by simp⟩
  have hker_origin : q0.asIdeal =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1} := by
    ext f; change MvPolynomial.constantCoeff f = 0 ↔ _
    refine ⟨fun hf ↦ ?_, fun hf ↦ Submodule.span_induction (by rintro _ (rfl | rfl) <;> simp)
      (map_zero _) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1]) hf⟩
    have h1 : f ∈ Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 2)) :
        Set (MvPolynomial (Fin 2) ℚ)) :=
      MvPolynomial.mem_ideal_span_X_image.mpr fun m hm ↦ by
        by_contra hne
        have hm0 : m = 0 := by ext i; by_contra hi; exact hne ⟨i, Set.mem_univ i, hi⟩
        exact MvPolynomial.mem_support_iff.mp hm (hm0 ▸ hf)
    have hrng : (MvPolynomial.X '' (Set.univ : Set (Fin 2)) :
        Set (MvPolynomial (Fin 2) ℚ)) = {MvPolynomial.X 0, MvPolynomial.X 1} := by
      ext g; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
        by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
    rwa [hrng] at h1
  let eTop := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
  have hI_top : I = Scheme.IdealSheafData.ofIdealTop
      (q0.asIdeal.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := by
    rw [hker_origin]; rfl
  have hsupp : (I.support : Set X) = {(q0 : X)} := by
    rw [hI_top, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
    ext p; simp only [PrimeSpectrum.mem_zeroLocus]
    refine ⟨fun hp ↦ PrimeSpectrum.ext (hq0_max.eq_of_le p.isPrime.ne_top fun g hg ↦
      hp (Ideal.mem_map_of_mem _ hg)).symm, ?_⟩
    rintro rfl g hg
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ eTop.surjective).mp hg
    exact (eTop.injective (show eTop g = eTop y from hyx.symm)) ▸ hy
  let eStk := (Spec.stalkIso (.of (MvPolynomial (Fin 2) ℚ)) q0).symm.commRingCatIsoToRingEquiv
  have : Nontrivial (X.presheaf.stalk (q0 : X)) := eStk.symm.toEquiv.nontrivial
  have : IsLocalRing (X.presheaf.stalk (q0 : X)) :=
    IsLocalRing.of_surjective' eStk.toRingHom eStk.surjective
  have hstk : I.stalkIdeal (q0 : X) = maximalIdeal (X.presheaf.stalk (q0 : X)) := by
    have hmap : I.stalkIdeal (q0 : X) =
        (q0.asIdeal.map (algebraMap (CommRingCat.of (MvPolynomial (Fin 2) ℚ))
          (Localization.AtPrime q0.asIdeal))).map eStk.toRingHom := by
      rw [I.stalkIdeal_eq_map_germ ⟨⊤, isAffineOpen_top X⟩ (q0 : X) trivial, hI_top]
      simp only [Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl, op_id,
        CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
      rw [Ideal.map_map, ← CommRingCat.hom_comp, ← Spec.algebraMap_stalkIso_inv q0,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom, Ideal.map_map]; rfl
    rw [hmap, Localization.AtPrime.map_eq_maximalIdeal]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eStk
  have : Smooth (I.subscheme ↘ Spec (.of ℚ)) :=
    smooth_subscheme_of_pointStalk ℚ I (q0 : X) hsupp hstk
  exact ⟨hnot_cart, IsSmoothBlowupTower.single I hbl_smooth, hniso, hlog.toIsPrincipalization,
    hE_nc.isRegularNormalCrossings, hE_supp⟩

/-- **Concrete nontrivial log-principalization of the cuspidal cubic `y² = x³` on `𝔸²_ℚ`**:
the ideal sheaf `I = (X₁² - X₀³)` is already effective Cartier, yet its reduced subscheme is
singular (not regular normal crossings). Applying `coherentIdeal_principalization_charZero`
yields a genuinely nontrivial (`¬ IsIso π`, `1 ≤ n`) finite smooth-center blowup tower over `ℚ`
making `(I.comap π).radical` and `((I.comap π) * E).radical` regular normal crossings divisors. -/
theorem cuspidalCubic_logPrincipalization_rat :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
    let I : X.IdealSheafData :=
      affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)
    I.IsEffectiveCartier ∧ ¬ I.IsRegularNormalCrossings ∧
    ∃ (n : ℕ) (X' : Scheme.{0}) (_ : Scheme.Over X' (Spec (.of ℚ)))
      (π : X' ⟶ X) (_ : π.IsOver (Spec (.of ℚ))) (E : X'.IdealSheafData),
      1 ≤ n ∧ ¬ IsIso π ∧ IsSmoothBlowupTower ℚ n π ∧ IsPrincipalization I π ∧
      (I.comap π).radical.IsRegularNormalCrossings ∧ E.IsRegularNormalCrossings ∧
      (E.support : Set X') = π.exceptionalLocus ∧
      ((I.comap π) * E).radical.IsRegularNormalCrossings := by
  dsimp only; let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 2) ℚ))
  let I : X.IdealSheafData :=
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)
  have hcart : I.IsEffectiveCartier := isEffectiveCartier_cuspidalCubic_affinePlaneRat
  have hred : IsReduced I.subscheme := isReduced_subscheme_cuspidalCubic_affinePlaneRat
  have hnot_rnc : ¬ I.IsRegularNormalCrossings := fun hrnc ↦ by
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
    let q0 : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) :=
      ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ),
        RingHom.ker_isPrime _⟩
    have hf_prime : Prime f := by
      let fp : Polynomial (Polynomial ℚ) :=
        Polynomial.X ^ 2 - Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ 3)
      have hfp_monic : fp.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
      have hdeg : fp.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some
        (Polynomial.degree_X_pow_sub_C (by decide) ((Polynomial.X : Polynomial ℚ) ^ 3))
      have hfp_irred : Irreducible fp := by
        rw [hfp_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
          Multiset.eq_zero_iff_forall_notMem]; intro g hg
        have hev := (Polynomial.mem_roots_iff_aeval_eq_zero hfp_monic.ne_zero).mp hg
        have hnd := congrArg Polynomial.natDegree (sub_eq_zero.mp (by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_C] at hev) : g ^ 2 = (Polynomial.X : Polynomial ℚ) ^ 3)
        rw [Polynomial.natDegree_pow g 2, Polynomial.natDegree_X_pow] at hnd; omega
      let e := Polynomial.Bivariate.equivMvPolynomial ℚ
      exact (show e fp = f by simp [e, fp, f, Polynomial.Bivariate.equivMvPolynomial]) ▸
        (MulEquiv.prime_iff e.toMulEquiv).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp hfp_irred)
    let e := (Spec.stalkIso (.of (MvPolynomial (Fin 2) ℚ)) q0).symm.commRingCatIsoToRingEquiv
    have : q0.asIdeal.IsPrime := q0.isPrime
    have : Nontrivial (X.presheaf.stalk (q0 : X)) := e.symm.toEquiv.nontrivial
    have : IsLocalRing (X.presheaf.stalk (q0 : X)) :=
      IsLocalRing.of_surjective' e.toRingHom e.surjective
    have hprime_stalk : (I.stalkIdeal (q0 : X)).IsPrime := by
      have hst_eq : I.stalkIdeal (q0 : X) =
          ((Ideal.span {f}).map (algebraMap (CommRingCat.of (MvPolynomial (Fin 2) ℚ))
            (Localization.AtPrime q0.asIdeal))).comap e.symm.toRingHom := by
        rw [I.stalkIdeal_eq_map_germ ⟨⊤, isAffineOpen_top X⟩ (q0 : X) trivial,
          ideal_top_affinePlanePrincipalIdealSheafRat, Ideal.map_map, ← CommRingCat.hom_comp,
          ← Spec.algebraMap_stalkIso_inv q0, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          ← Ideal.map_map]
        ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ e.apply_symm_apply z ▸ Ideal.mem_map_of_mem _ hz⟩
        obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hz
        simpa [RingEquiv.symm_apply_apply] using hw
      have : ((Ideal.span {f}).map (algebraMap (CommRingCat.of (MvPolynomial (Fin 2) ℚ))
          (Localization.AtPrime q0.asIdeal))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint q0.asIdeal.primeCompl _ (Ideal.span {f})
          ((Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime)
          (Set.disjoint_left.mpr fun a ha haf ↦
            ha (((Ideal.span_singleton_le_iff_mem q0.asIdeal).mpr (by simp [q0, f])) haf))
      rw [hst_eq]; exact Ideal.IsPrime.comap e.symm.toRingHom
    have hle_m2 : I.stalkIdeal (q0 : X) ≤ maximalIdeal (X.presheaf.stalk (q0 : X)) ^ 2 := by
      refine (Scheme.IdealSheafData.natCast_le_orderAt_iff I (q0 : X) 2).mp ?_
      rw [show I = _ from affinePlanePrincipalIdealSheafRat_def f,
        Scheme.IdealSheafData.orderAt_ofIdealTop_map_ΓSpecIso_inv
          (R := .of (MvPolynomial (Fin 2) ℚ)) (Ideal.span {f}) q0]
      change ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {f}).orderAt q0
      rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
      refine Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      rw [show f = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 0 ^ 2 by ring]
      exact sub_mem (Ideal.pow_mem_pow (by simp [q0]) 2)
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (by simp [q0]) 2))
    obtain ⟨r, t, ht, hli, hspan⟩ := hrnc.2.2.2 (q0 : X)
    obtain ⟨i, -, hi_mem⟩ := (hprime_stalk.prod_mem_iff).mp
      (hspan ▸ Ideal.mem_span_singleton_self _)
    exact hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr (hle_m2 hi_mem))
  have hdense : Dense (I.support.compl : Set X) := dense_support_compl_of_isEffectiveCartier hcart
  have : Smooth (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have : QuasiCompact (X ↘ Spec (.of ℚ)) := by rw [specOverSpec_over]; infer_instance
  obtain ⟨n, X', instOver', π, hπ_over, E, htw, hprinc, _, hrad_rnc, hE_rnc, hE_exc, hcomb_rnc,
    _⟩ :=
    coherentIdeal_principalization_charZero ℚ X topologicalKrullDim_affinePlaneRat_le_two I hdense
  have hniso : ¬ IsIso π := fun hiso ↦ by
    have : IsIso π := hiso
    have hrad : (I.comap π).radical = I.comap π := by
      rw [← comap_radical_of_isOpenImmersion, I.isReduced_subscheme_iff_radical_eq.mp hred]
    have hcomp : (I.comap π).comap (inv π) = I := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact hnot_rnc (hcomp ▸ (hrad ▸ hrad_rnc).of_isIso (inv π))
  have hn_pos : 1 ≤ n := by
    cases n with
    | zero => cases htw with | zero _ => exact (hniso inferInstance).elim
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  exact ⟨hcart, hnot_rnc, n, X', instOver', π, hπ_over, E, hn_pos, hniso, htw, hprinc,
    hrad_rnc, hE_rnc, hE_exc, hcomb_rnc⟩

section ShearedContactAndCharP

open _root_.AlgebraicGeometry.EmbeddedDesingularization.MonomialResolution
open _root_.AlgebraicGeometry.EmbeddedDesingularization.QuasiOrdinaryWeierstrass
open _root_.AlgebraicGeometry.EmbeddedDesingularization.HomogenizedIdeal
open _root_.AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact

/-- Concrete sheared maximal-contact invariance for `f = z² - x³ ∈ ℚ[x][z]`: both `h₀ = z` and
the sheared hypersurface `h₁ = z + x²` satisfy `IsMaximalContactHypersurface ℚ ⟨f⟩ 2` with
`contactBaseShiftOf h₁ = x²`, yielding identical W\l{}odarczyk homogenized and tuned restrictions
matching the Tschirnhaus coefficient singular locus. -/
theorem cusp_shearedMaximalContact_invariance_rat :
    let f : Polynomial (MvPolynomial (Fin 1) ℚ) :=
      Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0 ^ 3)
    let I : Ideal (MvPolynomial (Option (Fin 1)) ℚ) :=
      Ideal.span {(MvPolynomial.optionEquivLeft ℚ (Fin 1)).symm f}
    let h₀ : MvPolynomial (Option (Fin 1)) ℚ := MvPolynomial.X none
    let h₁ : MvPolynomial (Option (Fin 1)) ℚ :=
      MvPolynomial.X none + MvPolynomial.X (some 0) ^ 2
    IsWeierstrassOfOrder 2 f ∧
    IsMaximalContactHypersurface ℚ I 2 h₀ ∧
    IsMaximalContactHypersurface ℚ I 2 h₁ ∧
    contactBaseShiftOf h₁ = MvPolynomial.X 0 ^ 2 ∧
    restrictWlodarczykIdeal ℚ I 2 h₁ = restrictWlodarczykIdeal ℚ I 2 h₀ ∧
    restrictTunedIdeal ℚ I 2 h₁ = restrictTunedIdeal ℚ I 2 h₀ ∧
    ratSingLocus (restrictTunedIdeal ℚ I 2 h₁) (Nat.factorial 2) =
      (coeffMarkedIdeal (tschirnhausCentered f) 2).singLocus := by
  dsimp only
  let f : Polynomial (MvPolynomial (Fin 1) ℚ) :=
    Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0 ^ 3)
  let g : MvPolynomial (Option (Fin 1)) ℚ := (MvPolynomial.optionEquivLeft ℚ (Fin 1)).symm f
  let I : Ideal (MvPolynomial (Option (Fin 1)) ℚ) := Ideal.span {g}
  have hw : IsWeierstrassOfOrder 2 f :=
    ⟨by decide, Polynomial.monic_X_pow_sub_C _ (by decide),
      Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_X_pow_sub_C (by decide) _)⟩
  have hg_eq : g = MvPolynomial.X none ^ 2 - MvPolynomial.X (some 0) ^ 3 := by simp [g, f]
  have hpderiv_mem (v : Option (Fin 1)) : MvPolynomial.pderiv v g ∈ derivStep ℚ 1 I := by
    have h1 := MvPolynomial.factorial_smul_hasseDeriv_single (R := ℚ) v 1 g
    simp only [Nat.factorial_one, one_smul, Function.iterate_one] at h1
    exact h1 ▸ Ideal.subset_span
      ⟨Finsupp.single v 1, (Finsupp.degree_single v 1).le, g, Ideal.subset_span rfl, rfl⟩
  have hz_mem : (MvPolynomial.X none : MvPolynomial (Option (Fin 1)) ℚ) ∈ derivStep ℚ 1 I := by
    have hpd : MvPolynomial.pderiv (none : Option (Fin 1)) g = 2 * MvPolynomial.X none := by
      rw [hg_eq, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none 0)]; ring
    have hmem : 2 * MvPolynomial.X (none : Option (Fin 1)) ∈ derivStep ℚ 1 I :=
      hpd ▸ hpderiv_mem none
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C (2⁻¹ : ℚ)) hmem
    rwa [← mul_assoc, show MvPolynomial.C (2⁻¹ : ℚ) * (2 : MvPolynomial (Option (Fin 1)) ℚ) = 1 by
      rw [← map_ofNat MvPolynomial.C, ← MvPolynomial.C_mul]; norm_num, one_mul] at hmul
  have hx2_mem :
      (MvPolynomial.X (some 0) ^ 2 : MvPolynomial (Option (Fin 1)) ℚ) ∈ derivStep ℚ 1 I := by
    have hpd : MvPolynomial.pderiv (some (0 : Fin 1)) g = -3 * MvPolynomial.X (some 0) ^ 2 := by
      rw [hg_eq, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none 0).symm]; ring
    have hmem : -3 * MvPolynomial.X (some (0 : Fin 1)) ^ 2 ∈ derivStep ℚ 1 I :=
      hpd ▸ hpderiv_mem (some 0)
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C ((-3)⁻¹ : ℚ)) hmem
    rwa [← mul_assoc, show MvPolynomial.C ((-3)⁻¹ : ℚ) * (-3 : MvPolynomial (Option (Fin 1)) ℚ) = 1
      by rw [← map_ofNat MvPolynomial.C, ← map_neg, ← MvPolynomial.C_mul]; norm_num,
      one_mul] at hmul
  have hh₀ : IsMaximalContactHypersurface ℚ I 2 (MvPolynomial.X none) :=
    ⟨by decide, hz_mem, MvPolynomial.pderiv_X_self none⟩
  have hh₁ : IsMaximalContactHypersurface ℚ I 2
      (MvPolynomial.X none + MvPolynomial.X (some 0) ^ 2) :=
    ⟨by decide, add_mem hz_mem hx2_mem, by
      rw [map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X_of_ne (Option.some_ne_none 0)]; simp⟩
  have hshift : contactBaseShiftOf
      (MvPolynomial.X (none : Option (Fin 1)) + MvPolynomial.X (some 0) ^ 2 :
        MvPolynomial (Option (Fin 1)) ℚ) = MvPolynomial.X 0 ^ 2 := by
    rw [contactBaseShiftOf_def, map_add, MvPolynomial.optionEquivLeft_X_none, map_pow,
      MvPolynomial.optionEquivLeft_X_some, ← Polynomial.C_pow, Polynomial.coeff_add,
      Polynomial.coeff_X_zero, zero_add, Polynomial.coeff_C_zero]
  obtain ⟨hW, hT, hS⟩ := maximalContact_tunedRestriction_invariance_charZero ℚ hw hh₁ hh₀
  exact ⟨hw, hh₀, hh₁, hshift, hW, hT, hS⟩

/-- **Narasimhan's characteristic-`2` hypersurface polynomial**
`f_Nar(z, x, y, w) = z² + x y³ + y w³ + w x⁷ ∈ K[z, x, y, w]` (Narasimhan 1983; Hauser 2003;
Koll\'ar 2007, Example 3.75), whose order-`2` singular locus contains the monomial curve
`t ↦ (t³², t⁷, t¹⁹, t¹⁵)` with full `4`-dimensional Zariski tangent space at the origin. -/
@[expose] noncomputable def narasimhanCharTwoPoly (K : Type u) [CommRing K] :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 +
    MvPolynomial.X 2 * MvPolynomial.X 3 ^ 3 + MvPolynomial.X 3 * MvPolynomial.X 1 ^ 7

/-- Definitional equation for `narasimhanCharTwoPoly`. -/
theorem narasimhanCharTwoPoly_def (K : Type u) [CommRing K] :
    narasimhanCharTwoPoly K =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 +
        MvPolynomial.X 2 * MvPolynomial.X 3 ^ 3 + MvPolynomial.X 3 * MvPolynomial.X 1 ^ 7 := rfl

private lemma narasimhan_weight_unique (m : Fin 4 →₀ ℕ) :
    let w := 32 * m 0 + 7 * m 1 + 19 * m 2 + 15 * m 3
    (w = 0 ↔ m = 0) ∧ (w = 32 ↔ m = Finsupp.single 0 1) ∧
    (w = 7 ↔ m = Finsupp.single 1 1) ∧ (w = 19 ↔ m = Finsupp.single 2 1) ∧
    (w = 15 ↔ m = Finsupp.single 3 1) := by
  have h_all (d : ℕ) (m₀ : Fin 4 →₀ ℕ) (hd : d ≤ 32)
      (hm₀ : 32 * m₀ 0 + 7 * m₀ 1 + 19 * m₀ 2 + 15 * m₀ 3 = d)
      (hsol : ∀ a b c e : ℕ, a ≤ 1 → c ≤ 1 → e ≤ 2 → 32 * a + 7 * b + 19 * c + 15 * e = d →
        a = m₀ 0 ∧ b = m₀ 1 ∧ c = m₀ 2 ∧ e = m₀ 3) :
      32 * m 0 + 7 * m 1 + 19 * m 2 + 15 * m 3 = d ↔ m = m₀ :=
    ⟨fun h ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hsol (m 0) (m 1) (m 2) (m 3) (by omega) (by omega) (by omega) h
      exact Finsupp.ext fun i ↦ by fin_cases i <;> assumption, fun h ↦ h ▸ hm₀⟩
  refine ⟨h_all 0 0 (by omega) (by simp) fun _ _ _ _ _ _ _ h ↦ by simp; omega,
    h_all 32 (Finsupp.single 0 1) (by omega) (by simp) fun a _ c e ha hc he h ↦ by
      interval_cases a <;> interval_cases c <;> interval_cases e <;> simp <;> omega,
    h_all 7 (Finsupp.single 1 1) (by omega) (by simp) fun a _ c e ha hc he h ↦ by
      interval_cases a <;> interval_cases c <;> interval_cases e <;> simp <;> omega,
    h_all 19 (Finsupp.single 2 1) (by omega) (by simp) fun a _ c e ha hc he h ↦ by
      interval_cases a <;> interval_cases c <;> interval_cases e <;> simp <;> omega,
    h_all 15 (Finsupp.single 3 1) (by omega) (by simp) fun a _ c e ha hc he h ↦ by
      interval_cases a <;> interval_cases c <;> interval_cases e <;> simp <;> omega⟩

private lemma narasimhan_monomials (K : Type u) [CommRing K] :
    narasimhanCharTwoPoly K =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 +
      MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 3) 1 +
      MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 3) 1 +
      MvPolynomial.monomial (Finsupp.single 3 1 + Finsupp.single 1 7) 1 := by
  simp only [narasimhanCharTwoPoly, MvPolynomial.X_pow_eq_monomial]
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma fin4_degree_lt_two {m : Fin 4 →₀ ℕ} (hm : (m.degree : ℕ∞) < 2) :
    m = 0 ∨ ∃ i : Fin 4, m = Finsupp.single i 1 := by
  have hsum : m 0 + m 1 + m 2 + m 3 < 2 := by
    have hlt := Nat.cast_lt.mp hm; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hlt
  by_cases h0 : m 0 + m 1 + m 2 + m 3 = 0
  · exact Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega)
  · right
    have hex : ∃ i : Fin 4, m i = 1 := by
      by_contra h; push Not at h
      have h0' := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3; omega
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finsupp.ext fun i ↦ by fin_cases j <;> fin_cases i <;> simp_all <;> omega⟩

/-- **Drop-one sharpness obstruction (characteristic `p > 0` maximal-contact & Frobenius failure)**:
1. **Narasimhan's genuine maximal-contact obstruction in characteristic `2`**: over any infinite
   field `K` of characteristic `2` (for instance `AlgebraicClosure (ZMod 2)` or `RatFunc (ZMod 2)`),
   `f = narasimhanCharTwoPoly K = z² + x y³ + y w³ + w x⁷` has exact order `2` at the origin, yet
   every polynomial `h ∈ K[z, x, y, w]` vanishing on the order-`≥ 2` singular locus
   `ratSingLocus ⟨f⟩ 2` satisfies `2 ≤ h.orderAt 0` (so `h.orderAt 0 ≠ 1`: no smooth hypersurface
   at the origin contains the order-`2` locus, independent of any derivative-ideal choice).
2. **Frobenius binomial order-reduction obstruction in every characteristic `p > 0`**: for every
   prime `p`, the computable canonical blowup tree `canonicalBinomialQOTree (ZMod p) p 1 ![p]` for
   `z^p - x^p` contains the `z`-chart leaf `.zChart ![p] {0}` on which `charPPoint p` retains
   order at least `p`, refuting `quasiOrdinary_orderReduction_charZero` without `[CharZero k]`. -/
theorem charP_frobenius_maximalContact_obstruction :
    (∀ (K : Type u) [Field K] [CharP K 2] [Infinite K],
      (narasimhanCharTwoPoly K).orderAt 0 = 2 ∧
      ∀ h : MvPolynomial (Fin 4) K,
        ratSingLocus (Ideal.span {narasimhanCharTwoPoly K}) 2 ⊆ ratZeroLocus h →
        (2 : ℕ∞) ≤ h.orderAt 0) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (canonicalBinomialQOTree (ZMod p) p 1 ![p]).MemLeaf (QOLeaf.zChart ![p] {0}) ∧
      HasOrderAtLeast p ((QOLeaf.zChart ![p] {0}).chartPoly (ZMod p) p 1) (charPPoint p)) := by
  refine ⟨fun K _ _ _ ↦ ?_, fun p hp ↦ ?_⟩
  · classical
    let f : MvPolynomial (Fin 4) K := narasimhanCharTwoPoly K
    have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have h2mul (a : K) : (2 : K) * a = 0 := by rw [h2K, zero_mul]
    have hord2 : f.orderAt 0 = 2 := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hge3 : ((3 : ℕ) : ℕ∞) ≤ f.orderAt 0 := Order.succ_le_of_lt (not_le.mp hgt)
        have hc0 := (MvPolynomial.le_orderAt_iff.mp hge3) (Finsupp.single 0 2)
          (by simp only [Fin.isValue, Finsupp.degree_single, Nat.cast_ofNat]; decide)
        rw [MvPolynomial.taylor_zero, show f = narasimhanCharTwoPoly K from rfl,
          narasimhan_monomials] at hc0
        have hne (a b : Fin 4) (c d : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
            Finsupp.single a c + Finsupp.single b d ≠ Finsupp.single 0 2 := fun h ↦ by
          have := congrArg (· 0) h; simp [ha.symm, hb.symm] at this
        simp [hne 1 2 1 3 (by decide) (by decide), hne 2 3 1 3 (by decide) (by decide),
          hne 3 1 1 7 (by decide) (by decide)] at hc0
      · rw [MvPolynomial.le_orderAt_iff]; intro m hm
        rw [MvPolynomial.taylor_zero, show f = narasimhanCharTwoPoly K from rfl,
          narasimhan_monomials]
        have hdeg : m.degree < 2 := Nat.cast_lt.mp hm
        have hne (s : Fin 4 →₀ ℕ) (hs : 2 ≤ s.degree) : s ≠ m := fun h ↦ by subst h; omega
        simp [hne (Finsupp.single 0 2) (by simp),
          hne (Finsupp.single 1 1 + Finsupp.single 2 3) (by simp [map_add]),
          hne (Finsupp.single 2 1 + Finsupp.single 3 3) (by simp [map_add]),
          hne (Finsupp.single 3 1 + Finsupp.single 1 7) (by simp [map_add])]
    refine ⟨hord2, fun h hsub ↦ ?_⟩
    let γ (t : K) : Fin 4 → K := ![t ^ 32, t ^ 7, t ^ 19, t ^ 15]
    have hγ_sing (t : K) : γ t ∈ ratSingLocus (Ideal.span {f}) 2 := by
      rw [ratSingLocus_span_singleton, MvPolynomial.le_orderAt_iff]
      intro m hm
      rcases fin4_degree_lt_two hm with rfl | ⟨i, rfl⟩
      · rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_taylor,
          show MvPolynomial.eval (γ t) f = (2 : K) * ((2 : K) * t ^ 64) by
            simp only [f, narasimhanCharTwoPoly, γ, map_add, map_mul, map_pow, MvPolynomial.eval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring, h2mul]
      · have hcoeff : MvPolynomial.eval (γ t) (MvPolynomial.pderiv i f) =
            (MvPolynomial.taylor (γ t) f).coeff (Finsupp.single i 1) := by
          rw [← MvPolynomial.constantCoeff_taylor, MvPolynomial.constantCoeff_eq,
            ← MvPolynomial.pderiv_taylor, MvPolynomial.coeff_pderiv]; simp
        rw [← hcoeff]
        fin_cases i
        · change MvPolynomial.eval (γ t) (MvPolynomial.pderiv (0 : Fin 4) f) = 0
          have hpd : MvPolynomial.pderiv (0 : Fin 4) f = 2 * MvPolynomial.X 0 := by
            simp [f, narasimhanCharTwoPoly, MvPolynomial.pderiv_X]
          rw [hpd, map_mul, map_ofNat, h2K, zero_mul]
        · change MvPolynomial.eval (γ t) (MvPolynomial.pderiv (1 : Fin 4) f) = 0
          have hpd : MvPolynomial.pderiv (1 : Fin 4) f =
              MvPolynomial.X 2 ^ 3 + 7 * MvPolynomial.X 3 * MvPolynomial.X 1 ^ 6 := by
            simp [f, narasimhanCharTwoPoly, MvPolynomial.pderiv_X]; ring
          rw [hpd, show MvPolynomial.eval (γ t) _ = (2 : K) * ((4 : K) * t ^ 57) by
            simp [γ]; ring, h2mul]
        · change MvPolynomial.eval (γ t) (MvPolynomial.pderiv (2 : Fin 4) f) = 0
          have hpd : MvPolynomial.pderiv (2 : Fin 4) f =
              3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 3 := by
            simp [f, narasimhanCharTwoPoly, MvPolynomial.pderiv_X]; ring
          rw [hpd, show MvPolynomial.eval (γ t) _ = (2 : K) * ((2 : K) * t ^ 45) by
            simp [γ]; ring, h2mul]
        · change MvPolynomial.eval (γ t) (MvPolynomial.pderiv (3 : Fin 4) f) = 0
          have hpd : MvPolynomial.pderiv (3 : Fin 4) f =
              3 * MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 1 ^ 7 := by
            simp [f, narasimhanCharTwoPoly, MvPolynomial.pderiv_X]; ring
          rw [hpd, show MvPolynomial.eval (γ t) _ = (2 : K) * ((2 : K) * t ^ 49) by
            simp [γ]; ring, h2mul]
    let φ : MvPolynomial (Fin 4) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval
        ![Polynomial.X ^ 32, Polynomial.X ^ 7, Polynomial.X ^ 19, Polynomial.X ^ 15]
    have hφ_eval (t : K) (q : MvPolynomial (Fin 4) K) :
        Polynomial.eval t (φ q) = MvPolynomial.eval (γ t) q := by
      induction q using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p₁ p₂ h₁ h₂ => simp [map_add, Polynomial.eval_add, h₁, h₂]
      | mul_X p₁ i ih =>
        simp only [map_mul, Polynomial.eval_mul, ih]; fin_cases i <;> simp [φ, γ]
    have hφ_zero : φ h = 0 := by
      by_contra hne
      have hall (t : K) : t ∈ (φ h).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hφ_eval]
        exact hsub (hγ_sing t)
      exact Set.infinite_univ ((φ h).roots.toFinset.finite_toSet.subset fun t _ ↦ hall t)
    have hcoeff_eq_zero {d : ℕ} {m₀ : Fin 4 →₀ ℕ}
        (huniq : ∀ m : Fin 4 →₀ ℕ, 32 * m 0 + 7 * m 1 + 19 * m 2 + 15 * m 3 = d ↔ m = m₀) :
        h.coeff m₀ = 0 := by
      have h0 : (Polynomial.lcoeff K d) (φ h) = 0 := by rw [hφ_zero, map_zero]
      rw [h.as_sum, map_sum, map_sum] at h0
      have hterm (m : Fin 4 →₀ ℕ) :
          (Polynomial.lcoeff K d) (φ (MvPolynomial.monomial m (h.coeff m))) =
            if m = m₀ then h.coeff m else 0 := by
        have hmon : φ (MvPolynomial.monomial m (h.coeff m)) =
            Polynomial.C (h.coeff m) *
              Polynomial.X ^ (32 * m 0 + 7 * m 1 + 19 * m 2 + 15 * m 3) := by
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Polynomial.algebraMap_eq, ← pow_mul, ← pow_add]
        change (φ (MvPolynomial.monomial m (h.coeff m))).coeff d = _
        rw [hmon, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = m₀
        · simp [hm, ← (huniq m).mpr hm]
        · simp [hm, Ne.symm ((huniq m).not.mpr hm)]
      simp_rw [hterm] at h0
      by_cases hm₀ : m₀ ∈ h.support
      · simpa [hm₀] using h0
      · exact MvPolynomial.notMem_support_iff.mp hm₀
    rw [MvPolynomial.le_orderAt_iff]; intro m hm; rw [MvPolynomial.taylor_zero]
    rcases fin4_degree_lt_two hm with rfl | ⟨i, rfl⟩
    · exact hcoeff_eq_zero (d := 0) (fun m ↦ (narasimhan_weight_unique m).1)
    · fin_cases i
      · exact hcoeff_eq_zero (d := 32) (fun m ↦ (narasimhan_weight_unique m).2.1)
      · exact hcoeff_eq_zero (d := 7) (fun m ↦ (narasimhan_weight_unique m).2.2.1)
      · exact hcoeff_eq_zero (d := 19) (fun m ↦ (narasimhan_weight_unique m).2.2.2.1)
      · exact hcoeff_eq_zero (d := 15) (fun m ↦ (narasimhan_weight_unique m).2.2.2.2)
  · refine ⟨?_,
      _root_.AlgebraicGeometry.EmbeddedDesingularization.sharpness_five_obstructions.2.2.2.2.2 p⟩
    have hp_pos : 0 < p := hp.out.pos
    have hnot_lt : ¬ (∑ i : Fin 1, (![p] : Fin 1 → ℕ) i < p) := by simp
    have hcenter : canonicalMonomialCenter (![p] : Fin 1 → ℕ) p = {0} := by
      rcases canonicalMonomialCenter_nonempty (a := (![p] : Fin 1 → ℕ)) (b := p) hp_pos hnot_lt
        with ⟨j, hj⟩
      ext i; fin_cases i; fin_cases j; simpa using hj
    have hmc := isMinimalCritical_canonicalMonomialCenter (a := (![p] : Fin 1 → ℕ)) (b := p) hnot_lt
    have hJ : IsMinimalCriticalSubset p ![p] (canonicalMonomialCenter (![p] : Fin 1 → ℕ) p) :=
      ⟨hmc.1, hmc.2⟩
    rw [canonicalBinomialQOTree_of_ge (ZMod p) hp_pos 1 (Nat.le_of_not_lt hnot_lt) hJ]
    simpa only [hcenter] using QOResolutionTree.MemLeaf.zChart hJ _

end ShearedContactAndCharP

/-- **Drop-one sharpness obstruction (non-smooth blowup center on `𝔸²_ℚ`)**: blowing up the
smooth plane `𝔸²_ℚ` along the non-smooth (non-reduced) fat-point center
`squareAxesIdeal ℚ = (X₀², X₁²)` produces a singular (`¬ IsRegular`), non-smooth blowup scheme.
Thus smoothness of the blowup centers in `IsSmoothBlowupTower` cannot be dropped. -/
theorem nonSmoothCenter_blowup_regularity_obstruction :
    ¬ IsRegular (Proj (reesAlgebra.grade (TauCeti.AlgebraicGeometry.squareAxesIdeal ℚ))) ∧
    ¬ Smooth
      (TauCeti.AlgebraicGeometry.blowupToSpecBase ℚ
        (TauCeti.AlgebraicGeometry.squareAxesIdeal ℚ)) :=
  TauCeti.AlgebraicGeometry.not_isRegular_and_not_smooth_blowup_squareAxesIdeal ℚ

/-- **Drop-one sharpness obstruction (zero ideal sheaf on `𝔸¹_ℚ`)**: dropping the dense
support-complement hypothesis `Dense (I.support.compl : Set X)` makes principalization
impossible: the zero ideal sheaf `⊥` on `𝔸¹_ℚ` admits no principalization. -/
theorem zeroIdeal_principalization_obstruction :
    ¬ ∃ (Y : Scheme.{0}) (π : Y ⟶ Spec (.of (Polynomial ℚ))),
      IsPrincipalization (⊥ : (Spec (.of (Polynomial ℚ))).IdealSheafData) π := by
  rintro ⟨Y, π, hprinc⟩
  exact AlgebraicGeometry.not_isPrincipalization_bot (X := Spec (.of (Polynomial ℚ))) π hprinc

end GroundExamplesAndObstructions

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded
