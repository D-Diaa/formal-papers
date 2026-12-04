/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import PaperLib.AlgebraicGeometry.Stack.Groupoid
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Affine
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Fpqc-Local Module and Vector-Bundle Properties on Quasi-Coherent Sheaves

Let `qcohPseudofunctor : SchPseudofunctor.{u}` be the contravariant pseudofunctor sending each
scheme `S` to `QuasicoherentSheaf S` and each morphism `f : T ⟶ S` to
`QuasicoherentSheaf.pullback f`.

This module establishes the fpqc-locality and covering-family descent criteria for the foundational
finiteness and vector-bundle properties on `qcohPseudofunctor` and `Scheme.Modules`,
unconditionally under standard Lean axioms:
1. **Topology monotonicity of `Pseudofunctor.ObjectProperty.IsLocal`**: if `J₁ ≤ J₂` and `P` is
   `J₂`-local, then `P` is `J₁`-local
   (`PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal.of_le`).
2. **Fpqc-local object properties on `qcohPseudofunctor`**: finite type
   (`PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteType`), finite presentation
   (`PaperLib.AlgebraicGeometry.Modules.Descent.isFinitePresentation`), finite local freeness
   (`PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFree`), constant rank `r : ℕ`
   (`PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank r`), and invertibility
   (`PaperLib.AlgebraicGeometry.Modules.Descent.isInvertible`) are local for `Scheme.fpqcTopology`
   and every coarser Grothendieck topology `J ≤ Scheme.fpqcTopology` (including fppf, pro-étale,
   étale, and Zariski).
3. **Covering-family `iff` characterizations and separation witnesses**: explicit `iff` criteria
   along arbitrary fpqc covering families `{f_i : X_i ⟶ S}` on `Scheme.Modules` and
   `FiniteLocallyFreeSheaf`, together with nontrivial separation witnesses on `Spec ℤ`
   (`PaperLib.AlgebraicGeometry.Modules.Descent.exists_quasicoherent_property_separations`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteType`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.isFinitePresentation`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFree`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.isInvertible`:
  fpqc-local fiberwise object properties on `qcohPseudofunctor`.

## Main results

* `PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal.of_le`:
  monotonicity of `IsLocal` under refinement of Grothendieck topologies.
* `PaperLib.AlgebraicGeometry.Modules.Descent.instIsLocalIsFiniteTypeFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsLocalIsFinitePresentationFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsLocalIsFiniteLocallyFreeFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsLocalIsFiniteLocallyFreeOfRankFpqcTopology`,
  `PaperLib.AlgebraicGeometry.Modules.Descent.instIsLocalIsInvertibleFpqcTopology`:
  fpqc-locality instances on `qcohPseudofunctor` and monotonicity to coarser topologies.
* `PaperLib.AlgebraicGeometry.Scheme.Modules.isFiniteType_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isFinitePresentation_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_rank_eq_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isInvertible_iff_of_fpqc`,
  `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff_of_fpqc`:
  covering-family fpqc descent criteria on `Scheme.Modules` and `FiniteLocallyFreeSheaf`.
* `PaperLib.AlgebraicGeometry.Modules.Descent.exists_quasicoherent_property_separations`:
  nontriviality and strict separation witnesses on `Spec ℤ`.

## References

* [U. Görtz and T. Wedhorn, *Algebraic geometry I: schemes*][gortz_wedhorn20] (2020), Springer,
  doi:10.1007/978-3-658-30733-2.
* [Q. Liu, *Algebraic geometry and arithmetic curves*][liu02] (2002), Oxford University Press,
  doi:10.1093/oso/9780198502845.001.0001.

## Tags

quasi-coherent sheaf, fpqc descent, finite type, finite presentation, locally free, vector bundle
-/

public section

open CategoryTheory Bicategory Limits Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe v u

namespace PaperLib

section
open _root_.CategoryTheory _root_.CategoryTheory.Bicategory
open PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty (IsLocal)
open scoped PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty

/-- Monotonicity of `Pseudofunctor.ObjectProperty.IsLocal` under refinement of Grothendieck
topologies: if `J₁ ≤ J₂` and `P` is `J₂`-local, then `P` is `J₁`-local. -/
theorem CategoryTheory.Pseudofunctor.ObjectProperty.IsLocal.of_le
    {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    {P : F.ObjectProperty} {J₁ J₂ : GrothendieckTopology C} (hJ : J₁ ≤ J₂) [IsLocal P J₂] :
    IsLocal P J₁ where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve R hR hM := IsLocal.of_covering_sieve (J := J₂) R (hJ _ hR) hM

end

end PaperLib

namespace PaperLib.AlgebraicGeometry.Modules.Descent

open TauCeti.AlgebraicGeometry.Descent
open PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty (IsLocal)

noncomputable section

private lemma exists_mem_sieve_point_of_fpqc {S : Scheme.{u}} {R : Sieve S}
    (hR : R ∈ Scheme.fpqcTopology S) (x : S) :
    ∃ (T : Scheme.{u}) (g : T ⟶ S), R g ∧ ∃ y : T, g y = x := by
  have hR' : R ∈ Scheme.fpqcPrecoverage.toGrothendieck S := hR
  rw [← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck] at hR'
  obtain ⟨R₀, hR₀, hle⟩ := hR'
  obtain ⟨𝒰, -, rfl⟩ :=
    (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover (P := @Flat)).mp hR₀
  obtain ⟨hsurj, -⟩ := (Scheme.presieve₀_mem_precoverage_iff 𝒰.toPreZeroHypercover).mp 𝒰.mem₀
  obtain ⟨i, y, rfl⟩ := hsurj x
  exact ⟨𝒰.X i, 𝒰.f i, hle _ _ ⟨i⟩, y, rfl⟩

private lemma finitePresentation_of_faithfullyFlat_tensorProduct
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {M : Type u} [AddCommGroup M] [Module A M]
    (hBM : Module.FinitePresentation B (TensorProduct A B M)) :
    Module.FinitePresentation A M := by
  open TensorProduct in
  have : Module.Finite B (B ⊗[A] M) := inferInstance
  have : Module.Finite A M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin' A M
  have hfgB : (LinearMap.ker (AlgebraTensorModule.lTensor B B l)).FG :=
    Module.FinitePresentation.fg_ker (AlgebraTensorModule.lTensor B B l)
      (LinearMap.lTensor_surjective B hl)
  have : Module.Finite B (LinearMap.ker (AlgebraTensorModule.lTensor B B l)) :=
    Module.Finite.iff_fg.mpr hfgB
  have : Module.Finite B (B ⊗[A] LinearMap.ker l) :=
    Module.Finite.equiv (LinearMap.tensorKerEquiv B B l).symm
  have : Module.Finite A (LinearMap.ker l) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
  exact Module.finitePresentation_of_surjective l hl (Module.Finite.iff_fg.mp inferInstance)

private def restrictOpensRangeIsoPullback {S : Scheme.{u}} (𝒰 : S.OpenCover.{u})
    (M : S.Modules) (i : 𝒰.I₀) :
    M.restrict (𝒰.f i).opensRange.ι ≅
      (Scheme.Modules.pullback (𝒰.f i).isoOpensRange.inv).obj
        ((Scheme.Modules.pullback (𝒰.f i)).obj M) :=
  (Scheme.Modules.restrictFunctorIsoPullback (𝒰.f i).opensRange.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_inv_comp (𝒰.f i)).symm).app M ≪≫
    ((Scheme.Modules.pullbackComp (𝒰.f i).isoOpensRange.inv (𝒰.f i)).app M).symm

private lemma qcohObjectProperty_isLocal_fpqc_of_openCover_of_specMap
    (P : qcohPseudofunctor.{u}.ObjectProperty)
    [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    (hopen : ∀ {S : Scheme.{u}} (𝒰 : S.OpenCover.{u}) (E : QuasicoherentSheaf S),
      (∀ i, P.prop (.mk (op (𝒰.X i)))
        ((qcohPseudofunctor.map (𝒰.f i).op.toLoc).toFunctor.obj E)) →
        P.prop (.mk (op S)) E)
    (hspec : ∀ {A B : CommRingCat.{u}} (θ : A ⟶ B), θ.hom.FaithfullyFlat →
      ∀ (M₀ : ModuleCat.{u} A),
        P.prop (.mk (op (Spec B)))
          ((tildeEquiv (R := B)).functor.obj ((ModuleCat.extendScalars θ.hom).obj M₀)) →
        P.prop (.mk (op (Spec A))) ((tildeEquiv (R := A)).functor.obj M₀)) :
    IsLocal P Scheme.fpqcTopology where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve {S E} R hR hE := by
    have : IsZariskiLocalAtSource @Flat.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    have : MorphismProperty.RespectsLeft (@Flat.{u}) @IsOpenImmersion :=
      IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
    -- Step 1: Reduce to an affine open `Spec A ⟶ S` and refine `R.pullback u` to a finite
    -- jointly surjective flat family of affines, yielding a faithfully flat `θ : A ⟶ Γ(W, ⊤)`.
    refine hopen S.affineCover E fun i ↦ ?_
    let A : CommRingCat.{u} := S.affineOpenCover.X i
    let u : Spec A ⟶ S := S.affineOpenCover.f i
    have hRu : R.pullback u ∈ Scheme.fpqcPrecoverage.toGrothendieck (Spec A) :=
      Scheme.fpqcTopology.pullback_stable u hR
    rw [← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck] at hRu
    obtain ⟨R₀, hR₀, hle⟩ := hRu
    obtain ⟨𝒰, hqc, rfl⟩ :=
      (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover (P := @Flat)).mp hR₀
    have : QuasiCompactCover 𝒰.toPreZeroHypercover := hqc
    have : QuasiCompactCover 𝒰.qculift.toPreZeroHypercover :=
      .of_hom (PreZeroHypercover.sumInr _ _)
    have hqle : 𝒰.qculift.presieve₀ ≤ 𝒰.presieve₀ := by
      rintro T g ⟨j⟩
      cases j with
      | inl s => exact ⟨_⟩
      | inr k => exact ⟨_⟩
    obtain ⟨𝒱, f_ref, hfin, -⟩ := QuasiCompactCover.exists_hom 𝒰.qculift
    have : Finite 𝒱.I₀ := hfin
    have : Finite 𝒱.cover.I₀ := hfin
    have : ∀ j, IsAffine (𝒱.cover.X j) := fun _ ↦ inferInstanceAs (IsAffine (Spec _))
    let W : Scheme.{u} := ∐ 𝒱.cover.X
    let σ : W ⟶ Spec A := Sigma.desc 𝒱.cover.f
    have : IsAffine W := by dsimp [W]; infer_instance
    let π : Spec Γ(W, ⊤) ⟶ Spec A := W.isoSpec.inv ≫ σ
    obtain ⟨θ, hθ⟩ := Spec.map_surjective π
    have hflat_σ : Flat σ := IsZariskiLocalAtSource.sigmaDesc 𝒱.cover.map_prop
    have hflat_π : Flat (Spec.map θ) := by
      simpa only [hθ, π] using IsZariskiLocalAtSource.comp hflat_σ _
    have hsurj_σ : Surjective σ := ⟨fun s ↦ by
      obtain ⟨y, hy⟩ := 𝒱.covers s
      refine ⟨Sigma.ι 𝒱.cover.X (𝒱.idx s) y, ?_⟩
      exact (Scheme.Hom.comp_apply (Sigma.ι 𝒱.cover.X (𝒱.idx s)) σ y).symm.trans
        ((congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _))
          (Sigma.ι_comp_desc 𝒱.cover.f (𝒱.idx s))) y).trans hy)⟩
    have hsurj_π : Surjective (Spec.map θ) := by
      rw [hθ]; exact inferInstance
    have hff : θ.hom.FaithfullyFlat := (flat_and_surjective_SpecMap_iff θ).mp ⟨hflat_π, hsurj_π⟩
    -- Step 2: Assemble `P` on `W` from the open cover `{𝒱.cover.X j ⟶ W}` and transfer to
    -- `Spec Γ(W, ⊤)`.
    let E_A : QuasicoherentSheaf (Spec A) := (qcohPseudofunctor.map u.op.toLoc).toFunctor.obj E
    have hW : P.prop (.mk (op W)) ((qcohPseudofunctor.map σ.op.toLoc).toFunctor.obj E_A) := by
      refine hopen (sigmaOpenCover 𝒱.cover.X) _ fun j ↦ ?_
      have hmem : (Sieve.pullback u R).arrows (𝒰.qculift.f (f_ref.s₀ j)) :=
        hle _ _ (hqle _ _ (Presieve.ofArrows.mk (f_ref.s₀ j)))
      have hjR : R (𝒱.cover.f j ≫ u) := by
        rw [← f_ref.w₀ j]
        exact (Sieve.pullback u R).downward_closed hmem (f_ref.h₀ j)
      have hj := hE (𝒱.cover.f j ≫ u) hjR
      have hfac : (sigmaOpenCover 𝒱.cover.X).f j ≫ σ = 𝒱.cover.f j :=
        Sigma.ι_comp_desc 𝒱.cover.f j
      let isoJ : ((qcohPseudofunctor.map ((sigmaOpenCover 𝒱.cover.X).f j).op.toLoc).toFunctor.obj
          ((qcohPseudofunctor.map σ.op.toLoc).toFunctor.obj E_A)) ≅
          (qcohPseudofunctor.map (𝒱.cover.f j ≫ u).op.toLoc).toFunctor.obj E :=
        (Cat.Hom.toNatIso (qcohPseudofunctor.mapComp'
          σ.op.toLoc ((sigmaOpenCover 𝒱.cover.X).f j).op.toLoc
          (𝒱.cover.f j).op.toLoc (by rw [← hfac]; rfl))).symm.app E_A ≪≫
        (Cat.Hom.toNatIso (qcohPseudofunctor.mapComp' u.op.toLoc (𝒱.cover.f j).op.toLoc
          (𝒱.cover.f j ≫ u).op.toLoc rfl)).symm.app E
      exact (P.prop (.mk (op _))).prop_of_iso isoJ.symm hj
    have hSpecB : P.prop (.mk (op (Spec Γ(W, ⊤))))
        ((QuasicoherentSheaf.pullback (Spec.map θ)).obj E_A) := by
      have hp := P.map_obj hW W.isoSpec.inv.op.toLoc
      let isoB : ((qcohPseudofunctor.map W.isoSpec.inv.op.toLoc).toFunctor.obj
          ((qcohPseudofunctor.map σ.op.toLoc).toFunctor.obj E_A)) ≅
          (qcohPseudofunctor.map (Spec.map θ).op.toLoc).toFunctor.obj E_A :=
        (Cat.Hom.toNatIso (qcohPseudofunctor.mapComp'
          σ.op.toLoc W.isoSpec.inv.op.toLoc (Spec.map θ).op.toLoc
          (by rw [hθ]; rfl))).symm.app E_A
      have hp' := (P.prop (.mk (op _))).prop_of_iso isoB hp
      rwa [qcohPseudofunctor_map_toFunctor] at hp'
    -- Step 3: Descend along `Spec θ : Spec Γ(W, ⊤) ⟶ Spec A` via `tildeEquiv` and `hspec`.
    let M₀ : ModuleCat.{u} A := (tildeEquiv (R := A)).inverse.obj E_A
    let isoM₀ : (tildeEquiv (R := A)).functor.obj M₀ ≅ E_A :=
      (tildeEquiv (R := A)).counitIso.app E_A
    let isoExt : (tildeEquiv (R := Γ(W, ⊤))).functor.obj ((ModuleCat.extendScalars θ.hom).obj M₀) ≅
        (QuasicoherentSheaf.pullback (Spec.map θ)).obj E_A :=
      ((QuasicoherentSheaf.tildeEquivFunctorCompPullbackIso θ).app M₀).symm ≪≫
        (QuasicoherentSheaf.pullback (Spec.map θ)).mapIso isoM₀
    exact (P.prop (.mk (op (Spec A)))).prop_of_iso isoM₀
      (hspec θ hff M₀ ((P.prop (.mk (op _))).prop_of_iso isoExt.symm hSpecB))

/-- Being of finite type (`M.IsFiniteType`), as an object property on `qcohPseudofunctor`. -/
@[expose] def isFiniteType : qcohPseudofunctor.{u}.ObjectProperty where
  prop _ E := E.obj.IsFiniteType

/-- Explicit object-property formula for `Descent.isFiniteType`. -/
lemma isFiniteType_def :
    isFiniteType.{u} = ⟨fun _ E ↦ E.obj.IsFiniteType⟩ := rfl

/-- Fiberwise characterization of `Descent.isFiniteType`. -/
@[simp, grind =]
lemma isFiniteType_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (E : QuasicoherentSheaf T.as.unop) :
    isFiniteType.prop T E ↔ E.obj.IsFiniteType := Iff.rfl

/-- `Descent.isFiniteType` is stable under module pullback along arbitrary scheme morphisms. -/
instance instIsClosedUnderMapObjIsFiniteType : isFiniteType.{u}.IsClosedUnderMapObj where
  map_obj {_ _} E hE f := by
    have : E.obj.IsFiniteType := hE
    exact Scheme.Modules.isFiniteType_pullback f.as.unop E.obj

/-- `Descent.isFiniteType` is closed under fiberwise isomorphisms of quasi-coherent sheaves. -/
instance instIsClosedUnderIsomorphismsIsFiniteType :
    isFiniteType.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    { of_iso {E _} e hE := by
        have : ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.obj
            E).IsFiniteType := hE
        exact SheafOfModules.IsFiniteType.of_iso (R := T.as.unop.ringCatSheaf)
          ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) }

/-- **Fpqc Locality of Finite Type.** Being of finite type is an fpqc-local object property on
`qcohPseudofunctor`. -/
instance instIsLocalIsFiniteTypeFpqcTopology :
    IsLocal isFiniteType.{u} Scheme.fpqcTopology :=
  qcohObjectProperty_isLocal_fpqc_of_openCover_of_specMap isFiniteType
    (fun {S} 𝒰 E hE ↦
      let M : S.Modules := E.obj
      TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict M
        (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange fun i ↦ by
          have : ((Scheme.Modules.pullback (𝒰.f i)).obj M).IsFiniteType := hE i
          have : ((Scheme.Modules.pullback (𝒰.f i).isoOpensRange.inv).obj
              ((Scheme.Modules.pullback (𝒰.f i)).obj M)).IsFiniteType :=
            Scheme.Modules.isFiniteType_pullback _ _
          exact SheafOfModules.IsFiniteType.of_iso
            (R := (𝒰.f i).opensRange.toScheme.ringCatSheaf)
            (restrictOpensRangeIsoPullback 𝒰 M i).symm)
    (fun {A B} θ hff M₀ hB ↦ by
      let _ : Algebra A B := θ.hom.toAlgebra
      have : Module.FaithfullyFlat A B := hff
      have hB' : Module.Finite B ((ModuleCat.extendScalars θ.hom).obj M₀) :=
        (ModuleCat.isFiniteType_tilde_iff ((ModuleCat.extendScalars θ.hom).obj M₀)).mp hB
      have : Module.Finite B (TensorProduct A B M₀) :=
        @Module.Finite.equiv _ _ _ _ _ _ _ _ hB'
          (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M₀).toLinearEquiv
      have : Module.Finite A M₀ := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B
      exact (ModuleCat.isFiniteType_tilde_iff M₀).mpr inferInstance)

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology`, `Descent.isFiniteType` is
`J`-local. -/
theorem isFiniteType_isLocal_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : IsLocal isFiniteType.{u} J :=
  IsLocal.of_le hJ

/-- `Descent.isFiniteType` is local for `Scheme.fppfTopology`. -/
instance instIsLocalIsFiniteTypeFppfTopology : IsLocal isFiniteType.{u} Scheme.fppfTopology :=
  isFiniteType_isLocal_of_le Scheme.fppfTopology_le_fpqcTopology

/-- `Descent.isFiniteType` is local for `Scheme.proetaleTopology`. -/
instance instIsLocalIsFiniteTypeProetaleTopology :
    IsLocal isFiniteType.{u} Scheme.proetaleTopology :=
  isFiniteType_isLocal_of_le Scheme.proetaleTopology_le_fpqcTopology

/-- `Descent.isFiniteType` is local for `Scheme.etaleTopology`. -/
instance instIsLocalIsFiniteTypeEtaleTopology : IsLocal isFiniteType.{u} Scheme.etaleTopology :=
  isFiniteType_isLocal_of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- `Descent.isFiniteType` is local for `Scheme.zariskiTopology`. -/
instance instIsLocalIsFiniteTypeZariskiTopology :
    IsLocal isFiniteType.{u} Scheme.zariskiTopology :=
  isFiniteType_isLocal_of_le Scheme.zariskiTopology_le_fpqcTopology

/-- Being of finite presentation (`M.IsFinitePresentation`), as an object property on
`qcohPseudofunctor`. -/
@[expose] def isFinitePresentation : qcohPseudofunctor.{u}.ObjectProperty where
  prop _ E := E.obj.IsFinitePresentation

/-- Explicit object-property formula for `Descent.isFinitePresentation`. -/
lemma isFinitePresentation_def :
    isFinitePresentation.{u} = ⟨fun _ E ↦ E.obj.IsFinitePresentation⟩ := rfl

/-- Fiberwise characterization of `Descent.isFinitePresentation`. -/
@[simp, grind =]
lemma isFinitePresentation_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    isFinitePresentation.prop T E ↔ E.obj.IsFinitePresentation := Iff.rfl

/-- `Descent.isFinitePresentation` is stable under module pullback along arbitrary scheme
morphisms. -/
instance instIsClosedUnderMapObjIsFinitePresentation :
    isFinitePresentation.{u}.IsClosedUnderMapObj where
  map_obj {_ _} E hE f := by
    have : E.obj.IsFinitePresentation := hE
    exact Scheme.Modules.isFinitePresentation_pullback f.as.unop E.obj

/-- `Descent.isFinitePresentation` is closed under fiberwise isomorphisms of quasi-coherent
sheaves. -/
instance instIsClosedUnderIsomorphismsIsFinitePresentation :
    isFinitePresentation.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    { of_iso {_ _} e hE :=
        (_root_.SheafOfModules.isFinitePresentation T.as.unop.ringCatSheaf).prop_of_iso
          ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) hE }

/-- **Fpqc Locality of Finite Presentation.** Being of finite presentation is an fpqc-local object
property on `qcohPseudofunctor`. -/
instance instIsLocalIsFinitePresentationFpqcTopology :
    IsLocal isFinitePresentation.{u} Scheme.fpqcTopology :=
  qcohObjectProperty_isLocal_fpqc_of_openCover_of_specMap isFinitePresentation
    (fun {S} 𝒰 E hE ↦
      let M : S.Modules := E.obj
      Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict M
        (fun i ↦ (𝒰.f i).opensRange) 𝒰.iSup_opensRange fun i ↦ by
          have : ((Scheme.Modules.pullback (𝒰.f i)).obj M).IsFinitePresentation := hE i
          have hpull : ((Scheme.Modules.pullback (𝒰.f i).isoOpensRange.inv).obj
              ((Scheme.Modules.pullback (𝒰.f i)).obj M)).IsFinitePresentation :=
            Scheme.Modules.isFinitePresentation_pullback _ _
          exact (_root_.SheafOfModules.isFinitePresentation
            (𝒰.f i).opensRange.toScheme.ringCatSheaf).prop_of_iso
            (restrictOpensRangeIsoPullback 𝒰 M i).symm hpull)
    (fun {A B} θ hff M₀ hB ↦ by
      let _ : Algebra A B := θ.hom.toAlgebra
      have : Module.FaithfullyFlat A B := hff
      have hB' : Module.FinitePresentation B ((ModuleCat.extendScalars θ.hom).obj M₀) :=
        (ModuleCat.isFinitePresentation_tilde_iff ((ModuleCat.extendScalars θ.hom).obj M₀)).mp hB
      have hB'' : Module.FinitePresentation B (TensorProduct A B M₀) :=
        @Module.FinitePresentation.of_equiv _ _ _ _ _ _ _ _
          (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M₀).toLinearEquiv hB'
      exact (ModuleCat.isFinitePresentation_tilde_iff M₀).mpr
        (finitePresentation_of_faithfullyFlat_tensorProduct hB''))

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology`, `Descent.isFinitePresentation` is
`J`-local. -/
theorem isFinitePresentation_isLocal_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : IsLocal isFinitePresentation.{u} J :=
  IsLocal.of_le hJ

/-- `Descent.isFinitePresentation` is local for `Scheme.fppfTopology`. -/
instance instIsLocalIsFinitePresentationFppfTopology :
    IsLocal isFinitePresentation.{u} Scheme.fppfTopology :=
  isFinitePresentation_isLocal_of_le Scheme.fppfTopology_le_fpqcTopology

/-- `Descent.isFinitePresentation` is local for `Scheme.proetaleTopology`. -/
instance instIsLocalIsFinitePresentationProetaleTopology :
    IsLocal isFinitePresentation.{u} Scheme.proetaleTopology :=
  isFinitePresentation_isLocal_of_le Scheme.proetaleTopology_le_fpqcTopology

/-- `Descent.isFinitePresentation` is local for `Scheme.etaleTopology`. -/
instance instIsLocalIsFinitePresentationEtaleTopology :
    IsLocal isFinitePresentation.{u} Scheme.etaleTopology :=
  isFinitePresentation_isLocal_of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- `Descent.isFinitePresentation` is local for `Scheme.zariskiTopology`. -/
instance instIsLocalIsFinitePresentationZariskiTopology :
    IsLocal isFinitePresentation.{u} Scheme.zariskiTopology :=
  isFinitePresentation_isLocal_of_le Scheme.zariskiTopology_le_fpqcTopology

/-- Being finite locally free (`Scheme.Modules.isFiniteLocallyFree`), as an object property on
`qcohPseudofunctor`. -/
@[expose] def isFiniteLocallyFree : qcohPseudofunctor.{u}.ObjectProperty where
  prop T E := Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj

/-- Explicit object-property formula for `Descent.isFiniteLocallyFree`. -/
lemma isFiniteLocallyFree_def :
    isFiniteLocallyFree.{u} = ⟨fun T E ↦ Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj⟩ := rfl

/-- Fiberwise characterization of `Descent.isFiniteLocallyFree`. -/
@[simp, grind =]
lemma isFiniteLocallyFree_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    isFiniteLocallyFree.prop T E ↔ Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj := Iff.rfl

/-- `Descent.isFiniteLocallyFree` is stable under module pullback along arbitrary scheme
morphisms. -/
instance instIsClosedUnderMapObjIsFiniteLocallyFree :
    isFiniteLocallyFree.{u}.IsClosedUnderMapObj where
  map_obj {T _} E hE f := by
    let M : T.as.unop.Modules := E.obj
    have : M.IsLocallyFree := hE.1
    have : M.IsFinitePresentation := hE.2
    exact ⟨Scheme.Modules.isLocallyFree_pullback f.as.unop M,
      Scheme.Modules.isFinitePresentation_pullback f.as.unop M⟩

/-- `Descent.isFiniteLocallyFree` is closed under fiberwise isomorphisms of quasi-coherent
sheaves. -/
instance instIsClosedUnderIsomorphismsIsFiniteLocallyFree :
    isFiniteLocallyFree.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    { of_iso {_ _} e hE :=
        (Scheme.Modules.isFiniteLocallyFree T.as.unop).prop_of_iso
          ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) hE }

/-- **Fpqc Locality of Finite Local Freeness.** Being finite locally free is an fpqc-local object
property on `qcohPseudofunctor`. -/
instance instIsLocalIsFiniteLocallyFreeFpqcTopology :
    IsLocal isFiniteLocallyFree.{u} Scheme.fpqcTopology :=
  qcohObjectProperty_isLocal_fpqc_of_openCover_of_specMap isFiniteLocallyFree
    (fun 𝒰 E hE ↦ (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 E.obj).mpr hE)
    (fun {A B} θ hff M₀ hB ↦ by
      open TensorProduct in
      let _ : Algebra A B := θ.hom.toAlgebra
      have : Module.FaithfullyFlat A B := hff
      obtain ⟨hfinB, hprojB⟩ := (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff
        ((ModuleCat.extendScalars θ.hom).obj M₀)).mp hB
      let eB := (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B) M₀).toLinearEquiv
      have : Module.Finite B (B ⊗[A] M₀) := @Module.Finite.equiv _ _ _ _ _ _ _ _ hfinB eB
      have : Module.Projective B ((ModuleCat.extendScalars (algebraMap A B)).obj M₀) := hprojB
      have hprojB' : Module.Projective B (B ⊗[A] M₀) := Module.Projective.of_equiv' eB
      have hfpB : Module.FinitePresentation B (B ⊗[A] M₀) :=
        Module.finitePresentation_of_projective B (B ⊗[A] M₀)
      have : Module.FinitePresentation A M₀ :=
        finitePresentation_of_faithfullyFlat_tensorProduct hfpB
      have : Module.Flat B (B ⊗[A] M₀) := Module.Flat.of_projective
      have : Module.Flat A M₀ := Module.Flat.of_flat_tensorProduct (R := A) (M := M₀) B
      have : Module.Projective A M₀ := Module.Flat.projective_of_finitePresentation
      have : Module.Finite A M₀ := inferInstance
      exact (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff M₀).mpr
        ⟨inferInstance, inferInstance⟩)

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology`, `Descent.isFiniteLocallyFree` is
`J`-local. -/
theorem isFiniteLocallyFree_isLocal_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : IsLocal isFiniteLocallyFree.{u} J :=
  IsLocal.of_le hJ

/-- `Descent.isFiniteLocallyFree` is local for `Scheme.fppfTopology`. -/
instance instIsLocalIsFiniteLocallyFreeFppfTopology :
    IsLocal isFiniteLocallyFree.{u} Scheme.fppfTopology :=
  isFiniteLocallyFree_isLocal_of_le Scheme.fppfTopology_le_fpqcTopology

/-- `Descent.isFiniteLocallyFree` is local for `Scheme.proetaleTopology`. -/
instance instIsLocalIsFiniteLocallyFreeProetaleTopology :
    IsLocal isFiniteLocallyFree.{u} Scheme.proetaleTopology :=
  isFiniteLocallyFree_isLocal_of_le Scheme.proetaleTopology_le_fpqcTopology

/-- `Descent.isFiniteLocallyFree` is local for `Scheme.etaleTopology`. -/
instance instIsLocalIsFiniteLocallyFreeEtaleTopology :
    IsLocal isFiniteLocallyFree.{u} Scheme.etaleTopology :=
  isFiniteLocallyFree_isLocal_of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- `Descent.isFiniteLocallyFree` is local for `Scheme.zariskiTopology`. -/
instance instIsLocalIsFiniteLocallyFreeZariskiTopology :
    IsLocal isFiniteLocallyFree.{u} Scheme.zariskiTopology :=
  isFiniteLocallyFree_isLocal_of_le Scheme.zariskiTopology_le_fpqcTopology

/-- Being finite locally free of constant rank `r : ℕ`, as an object property on
`qcohPseudofunctor`. -/
@[expose] def isFiniteLocallyFreeOfRank (r : ℕ) : qcohPseudofunctor.{u}.ObjectProperty where
  prop T E := ∃ h : Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj,
    FiniteLocallyFreeSheaf.isConstantRank T.as.unop r ⟨E.obj, h⟩

/-- Explicit object-property formula for `Descent.isFiniteLocallyFreeOfRank`. -/
lemma isFiniteLocallyFreeOfRank_def (r : ℕ) :
    isFiniteLocallyFreeOfRank.{u} r =
      ⟨fun T E ↦ ∃ h : Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj,
        FiniteLocallyFreeSheaf.isConstantRank T.as.unop r ⟨E.obj, h⟩⟩ := rfl

/-- Fiberwise characterization of `Descent.isFiniteLocallyFreeOfRank`. -/
@[grind =]
lemma isFiniteLocallyFreeOfRank_prop_iff (r : ℕ) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    (isFiniteLocallyFreeOfRank r).prop T E ↔
      ∃ h : Scheme.Modules.isFiniteLocallyFree T.as.unop E.obj,
        ∀ x : T.as.unop, FiniteLocallyFreeSheaf.rank ⟨E.obj, h⟩ x = r := by
  change (∃ h, FiniteLocallyFreeSheaf.isConstantRank T.as.unop r ⟨E.obj, h⟩) ↔ _
  simp only [FiniteLocallyFreeSheaf.isConstantRank_iff]

/-- `Descent.isFiniteLocallyFreeOfRank r` is stable under module pullback along arbitrary scheme
morphisms. -/
instance instIsClosedUnderMapObjIsFiniteLocallyFreeOfRank (r : ℕ) :
    (isFiniteLocallyFreeOfRank.{u} r).IsClosedUnderMapObj where
  map_obj {T₁ T₂} E hE f := by
    rw [isFiniteLocallyFreeOfRank_prop_iff r T₁ E] at hE
    rw [isFiniteLocallyFreeOfRank_prop_iff r T₂ ((qcohPseudofunctor.map f).toFunctor.obj E)]
    obtain ⟨hflf, hrank⟩ := hE
    let E' : FiniteLocallyFreeSheaf _ := ⟨E.obj, hflf⟩
    have hprop : Scheme.Modules.isFiniteLocallyFree T₂.as.unop
        ((Scheme.Modules.pullback f.as.unop).obj E.obj) := by
      rw [← FiniteLocallyFreeSheaf.pullback_obj_obj f.as.unop E']
      exact ((FiniteLocallyFreeSheaf.pullback f.as.unop).obj E').property
    refine ⟨hprop, fun x ↦ ?_⟩
    have heq : ((FiniteLocallyFreeSheaf.pullback f.as.unop).obj E').rank =
        FiniteLocallyFreeSheaf.rank (X := T₂.as.unop) ⟨_, hprop⟩ :=
      FiniteLocallyFreeSheaf.rank_eq_of_iso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.as.unop E'))
    exact (congrArg (fun q : LocallyConstant T₂.as.unop ℕ ↦ q x) heq).symm.trans
      ((FiniteLocallyFreeSheaf.rank_pullback_apply f.as.unop E' x).trans (hrank (f.as.unop x)))

/-- `Descent.isFiniteLocallyFreeOfRank r` is closed under fiberwise isomorphisms of quasi-coherent
sheaves. -/
instance instIsClosedUnderIsomorphismsIsFiniteLocallyFreeOfRank (r : ℕ) :
    (isFiniteLocallyFreeOfRank.{u} r).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    { of_iso {E F} e := fun ⟨hE, hrank⟩ ↦ by
        have hF : Scheme.Modules.isFiniteLocallyFree T.as.unop F.obj :=
          (Scheme.Modules.isFiniteLocallyFree T.as.unop).prop_of_iso
            ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) hE
        exact ⟨hF, (FiniteLocallyFreeSheaf.isConstantRank T.as.unop r).prop_of_iso
          (CategoryTheory.ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T.as.unop)
            ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) :
            (⟨E.obj, hE⟩ : FiniteLocallyFreeSheaf T.as.unop) ≅ ⟨F.obj, hF⟩) hrank⟩ }

/-- **Fpqc Locality of Fixed Rank.** For every `r : ℕ`, being finite locally free of constant rank
`r` is an fpqc-local object property on `qcohPseudofunctor`. -/
instance instIsLocalIsFiniteLocallyFreeOfRankFpqcTopology (r : ℕ) :
    IsLocal (isFiniteLocallyFreeOfRank.{u} r) Scheme.fpqcTopology where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve {S E} R hR hE := by
    have hflf : Scheme.Modules.isFiniteLocallyFree S E.obj :=
      IsLocal.of_covering_sieve (P := isFiniteLocallyFree)
        (J := Scheme.fpqcTopology) R hR fun T g hg ↦ (hE g hg).1
    rw [isFiniteLocallyFreeOfRank_prop_iff r (.mk (op S)) E]
    refine ⟨hflf, fun x ↦ ?_⟩
    obtain ⟨T, g, hg, y, rfl⟩ := exists_mem_sieve_point_of_fpqc hR x
    obtain ⟨hg_flf, hg_rank⟩ := (isFiniteLocallyFreeOfRank_prop_iff r (.mk (op T)) _).mp (hE g hg)
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply g ⟨E.obj, hflf⟩ y]
    have heq : ((FiniteLocallyFreeSheaf.pullback g).obj ⟨E.obj, hflf⟩).rank =
        FiniteLocallyFreeSheaf.rank (X := T) ⟨(Scheme.Modules.pullback g).obj E.obj, hg_flf⟩ :=
      FiniteLocallyFreeSheaf.rank_eq_of_iso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g ⟨E.obj, hflf⟩))
    exact congrArg (fun q : LocallyConstant T ℕ ↦ q y) heq |>.trans (hg_rank y)

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology` and `r : ℕ`,
`Descent.isFiniteLocallyFreeOfRank r` is `J`-local. -/
theorem isFiniteLocallyFreeOfRank_isLocal_of_le (r : ℕ) {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : IsLocal (isFiniteLocallyFreeOfRank.{u} r) J :=
  IsLocal.of_le hJ

/-- `Descent.isFiniteLocallyFreeOfRank r` is local for `Scheme.fppfTopology`. -/
instance instIsLocalIsFiniteLocallyFreeOfRankFppfTopology (r : ℕ) :
    IsLocal (isFiniteLocallyFreeOfRank.{u} r) Scheme.fppfTopology :=
  isFiniteLocallyFreeOfRank_isLocal_of_le r Scheme.fppfTopology_le_fpqcTopology

/-- `Descent.isFiniteLocallyFreeOfRank r` is local for `Scheme.proetaleTopology`. -/
instance instIsLocalIsFiniteLocallyFreeOfRankProetaleTopology (r : ℕ) :
    IsLocal (isFiniteLocallyFreeOfRank.{u} r) Scheme.proetaleTopology :=
  isFiniteLocallyFreeOfRank_isLocal_of_le r Scheme.proetaleTopology_le_fpqcTopology

/-- `Descent.isFiniteLocallyFreeOfRank r` is local for `Scheme.etaleTopology`. -/
instance instIsLocalIsFiniteLocallyFreeOfRankEtaleTopology (r : ℕ) :
    IsLocal (isFiniteLocallyFreeOfRank.{u} r) Scheme.etaleTopology :=
  isFiniteLocallyFreeOfRank_isLocal_of_le r
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- `Descent.isFiniteLocallyFreeOfRank r` is local for `Scheme.zariskiTopology`. -/
instance instIsLocalIsFiniteLocallyFreeOfRankZariskiTopology (r : ℕ) :
    IsLocal (isFiniteLocallyFreeOfRank.{u} r) Scheme.zariskiTopology :=
  isFiniteLocallyFreeOfRank_isLocal_of_le r Scheme.zariskiTopology_le_fpqcTopology

/-- Being an invertible sheaf (`TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible`), as an
object property on `qcohPseudofunctor`. -/
@[expose] def isInvertible : qcohPseudofunctor.{u}.ObjectProperty where
  prop T E := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.as.unop E.obj

/-- Explicit object-property formula for `Descent.isInvertible`. -/
lemma isInvertible_def :
    isInvertible.{u} =
      ⟨fun T E ↦ TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.as.unop E.obj⟩ := rfl

/-- Fiberwise characterization of `Descent.isInvertible`. -/
@[simp, grind =]
lemma isInvertible_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (E : QuasicoherentSheaf T.as.unop) :
    isInvertible.prop T E ↔
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.as.unop E.obj := Iff.rfl

/-- A quasi-coherent `𝒪_T`-module is invertible if and only if it is finite locally free of
constant rank `1`. -/
theorem isInvertible_prop_iff_isFiniteLocallyFreeOfRank_one
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (E : QuasicoherentSheaf T.as.unop) :
    isInvertible.prop T E ↔ (isFiniteLocallyFreeOfRank 1).prop T E := by
  rw [isInvertible_prop_iff, isFiniteLocallyFreeOfRank_prop_iff]
  exact ⟨fun h ↦ ⟨((InvertibleSheaf.toFiniteLocallyFree T.as.unop).obj ⟨E.obj, h⟩).property,
      InvertibleSheaf.rank_toFiniteLocallyFree_apply ⟨E.obj, h⟩⟩,
    fun ⟨h, hrank⟩ ↦
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨E.obj, h⟩).mpr hrank⟩

/-- `Descent.isInvertible` is stable under module pullback along arbitrary scheme morphisms. -/
instance instIsClosedUnderMapObjIsInvertible : isInvertible.{u}.IsClosedUnderMapObj where
  map_obj {_ _} E hE f := by
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ E.obj := hE
    exact TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback f.as.unop E.obj

/-- `Descent.isInvertible` is closed under fiberwise isomorphisms of quasi-coherent sheaves. -/
instance instIsClosedUnderIsomorphismsIsInvertible :
    isInvertible.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    { of_iso {_ _} e hE :=
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T.as.unop).prop_of_iso
          ((_root_.SheafOfModules.isQuasicoherent T.as.unop.ringCatSheaf).ι.mapIso e) hE }

/-- **Fpqc Locality of Invertibility.** Being an invertible sheaf is an fpqc-local object property
on `qcohPseudofunctor`. -/
instance instIsLocalIsInvertibleFpqcTopology :
    IsLocal isInvertible.{u} Scheme.fpqcTopology where
  toIsClosedUnderMapObj := inferInstance
  toIsClosedUnderIsomorphisms := inferInstance
  of_covering_sieve {S E} R hR hE :=
    (isInvertible_prop_iff_isFiniteLocallyFreeOfRank_one (.mk (op S)) E).mpr <|
      IsLocal.of_covering_sieve
        (P := isFiniteLocallyFreeOfRank 1) (J := Scheme.fpqcTopology) R hR fun T g hg ↦
          (isInvertible_prop_iff_isFiniteLocallyFreeOfRank_one (.mk (op T)) _).mp (hE g hg)

/-- For every Grothendieck topology `J ≤ Scheme.fpqcTopology`, `Descent.isInvertible` is
`J`-local. -/
theorem isInvertible_isLocal_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : IsLocal isInvertible.{u} J :=
  IsLocal.of_le hJ

/-- `Descent.isInvertible` is local for `Scheme.fppfTopology`. -/
instance instIsLocalIsInvertibleFppfTopology : IsLocal isInvertible.{u} Scheme.fppfTopology :=
  isInvertible_isLocal_of_le Scheme.fppfTopology_le_fpqcTopology

/-- `Descent.isInvertible` is local for `Scheme.proetaleTopology`. -/
instance instIsLocalIsInvertibleProetaleTopology :
    IsLocal isInvertible.{u} Scheme.proetaleTopology :=
  isInvertible_isLocal_of_le Scheme.proetaleTopology_le_fpqcTopology

/-- `Descent.isInvertible` is local for `Scheme.etaleTopology`. -/
instance instIsLocalIsInvertibleEtaleTopology : IsLocal isInvertible.{u} Scheme.etaleTopology :=
  isInvertible_isLocal_of_le
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

/-- `Descent.isInvertible` is local for `Scheme.zariskiTopology`. -/
instance instIsLocalIsInvertibleZariskiTopology :
    IsLocal isInvertible.{u} Scheme.zariskiTopology :=
  isInvertible_isLocal_of_le Scheme.zariskiTopology_le_fpqcTopology

end

end PaperLib.AlgebraicGeometry.Modules.Descent

section SchemeModules

open AlgebraicGeometry.Scheme.Modules hiding pullback
open PaperLib.CategoryTheory.Pseudofunctor.ObjectProperty (IsLocal)

namespace PaperLib.AlgebraicGeometry.Scheme.Modules

noncomputable section

/-- **Fpqc Descent of Finite Type along Covering Families.** A quasi-coherent `𝒪_S`-module `M` is of
finite type if and only if every pullback `(Scheme.Modules.pullback (f i)).obj M` along an fpqc
covering family `f : ∀ i, X i ⟶ S` is of finite type. -/
theorem isFiniteType_iff_of_fpqc {S : Scheme.{u}} (M : S.Modules) [M.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    M.IsFiniteType ↔ ∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsFiniteType :=
  ⟨fun _ i ↦ isFiniteType_pullback (f i) M, fun h ↦
    IsLocal.of_covering_ofArrows
      PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteType
      Scheme.fpqcTopology f hf (M := (⟨M, ‹_›⟩ : QuasicoherentSheaf S)) h⟩

/-- **Fpqc Descent of Finite Presentation along Covering Families.** A quasi-coherent `𝒪_S`-module
`M` is finitely presented if and only if every pullback `(Scheme.Modules.pullback (f i)).obj M`
along an fpqc covering family `f : ∀ i, X i ⟶ S` is finitely presented. -/
theorem isFinitePresentation_iff_of_fpqc {S : Scheme.{u}} (M : S.Modules) [M.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    M.IsFinitePresentation ↔ ∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsFinitePresentation :=
  ⟨fun _ i ↦ isFinitePresentation_pullback (f i) M, fun h ↦
    IsLocal.of_covering_ofArrows
      PaperLib.AlgebraicGeometry.Modules.Descent.isFinitePresentation
      Scheme.fpqcTopology f hf (M := (⟨M, ‹_›⟩ : QuasicoherentSheaf S)) h⟩

/-- **Fpqc Descent of Finite Local Freeness along Covering Families.** A quasi-coherent `𝒪_S`-module
`M` is finite locally free if and only if every pullback `(Scheme.Modules.pullback (f i)).obj M`
along an fpqc covering family `f : ∀ i, X i ⟶ S` is finite locally free. -/
theorem isFiniteLocallyFree_iff_of_fpqc {S : Scheme.{u}} (M : S.Modules) [M.IsQuasicoherent]
    {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    isFiniteLocallyFree S M ↔
      ∀ i, isFiniteLocallyFree (X i) ((Scheme.Modules.pullback (f i)).obj M) :=
  ⟨fun ⟨_, _⟩ i ↦ ⟨isLocallyFree_pullback (f i) M, isFinitePresentation_pullback (f i) M⟩, fun h ↦
    IsLocal.of_covering_ofArrows
      PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFree
      Scheme.fpqcTopology f hf (M := (⟨M, ‹_›⟩ : QuasicoherentSheaf S)) h⟩

/-- **Fpqc Descent of Fixed Rank along Covering Families.** For `r : ℕ`, a quasi-coherent
`𝒪_S`-module `M` is finite locally free of constant rank `r` if and only if every pullback
`(Scheme.Modules.pullback (f i)).obj M` along an fpqc covering family `f : ∀ i, X i ⟶ S` is finite
locally free of constant rank `r`. -/
theorem isFiniteLocallyFree_rank_eq_iff_of_fpqc {S : Scheme.{u}} (M : S.Modules)
    [M.IsQuasicoherent] (r : ℕ) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    (∃ h : isFiniteLocallyFree S M, ∀ x : S, FiniteLocallyFreeSheaf.rank ⟨M, h⟩ x = r) ↔
      ∀ i, ∃ hi : isFiniteLocallyFree (X i) ((Scheme.Modules.pullback (f i)).obj M),
        ∀ y : X i,
          FiniteLocallyFreeSheaf.rank (X := X i) ⟨(Scheme.Modules.pullback (f i)).obj M, hi⟩ y =
            r := by
  let E : TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.obj (.mk (op S)) :=
    (⟨M, ‹_›⟩ : QuasicoherentSheaf S)
  rw [← PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank_prop_iff
    r (.mk (op S)) E]
  refine ⟨fun hM i ↦ ?_, fun h ↦
    IsLocal.of_covering_ofArrows
      (PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank r)
      Scheme.fpqcTopology f hf (M := E) fun i ↦
        (PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank_prop_iff
          r (.mk (op (X i))) _).mpr (h i)⟩
  exact (PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank_prop_iff
      r (.mk (op (X i))) _).mp
    ((PaperLib.AlgebraicGeometry.Modules.Descent.isFiniteLocallyFreeOfRank r).map_obj
      hM (f i).op.toLoc)

/-- **Fpqc Descent of Invertibility along Covering Families.** A quasi-coherent `𝒪_S`-module `M` is
an invertible sheaf if and only if every pullback `(Scheme.Modules.pullback (f i)).obj M` along an
fpqc covering family `f : ∀ i, X i ⟶ S` is an invertible sheaf. -/
theorem isInvertible_iff_of_fpqc {S : Scheme.{u}} (M : S.Modules)
    [M.IsQuasicoherent] {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    SheafOfModules.isInvertible S M ↔
      ∀ i, SheafOfModules.isInvertible (X i) ((Scheme.Modules.pullback (f i)).obj M) :=
  ⟨fun _ i ↦ SheafOfModules.isInvertible_pullback (f i) M, fun h ↦
    IsLocal.of_covering_ofArrows
      PaperLib.AlgebraicGeometry.Modules.Descent.isInvertible
      Scheme.fpqcTopology f hf (M := (⟨M, ‹_›⟩ : QuasicoherentSheaf S)) h⟩

end

end PaperLib.AlgebraicGeometry.Scheme.Modules

end SchemeModules

section FiniteLocallyFree

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf

noncomputable section

/-- Constant rank `r` on `FiniteLocallyFreeSheaf S` is fpqc-local: `E` has constant rank `r` on `S`
if and only if every pullback `(FiniteLocallyFreeSheaf.pullback (f i)).obj E` along an fpqc covering
family `f : ∀ i, X i ⟶ S` has constant rank `r`. -/
theorem isConstantRank_iff_of_fpqc {S : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf S) (r : ℕ) {ι : Type v} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Sieve.ofArrows X f ∈ Scheme.fpqcTopology S) :
    FiniteLocallyFreeSheaf.isConstantRank S r E ↔
      ∀ i, FiniteLocallyFreeSheaf.isConstantRank (X i) r
        ((FiniteLocallyFreeSheaf.pullback (f i)).obj E) := by
  simp only [FiniteLocallyFreeSheaf.isConstantRank_iff]
  refine ⟨fun hE i y ↦ (FiniteLocallyFreeSheaf.rank_pullback_apply (f i) E y).trans (hE (f i y)),
    fun h ↦ ?_⟩
  have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent S).obj E).property
  obtain ⟨h', hrank⟩ :=
    (PaperLib.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_rank_eq_iff_of_fpqc
      E.obj r f hf).mpr fun i ↦ by
      have hprop : Scheme.Modules.isFiniteLocallyFree (X i)
          ((Scheme.Modules.pullback (f i)).obj E.obj) := by
        rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (f i) E]
        exact ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).property
      refine ⟨hprop, fun y ↦ ?_⟩
      have heq' : ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).rank =
          FiniteLocallyFreeSheaf.rank (X := X i)
            ⟨(Scheme.Modules.pullback (f i)).obj E.obj, hprop⟩ :=
        FiniteLocallyFreeSheaf.rank_eq_of_iso
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (f i) E))
      exact (congrArg (fun q : LocallyConstant (X i) ℕ ↦ q y) heq').symm.trans (h i y)
  intro x
  have heq : E.rank = FiniteLocallyFreeSheaf.rank (X := S) ⟨E.obj, h'⟩ :=
    FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl _)
  exact congrArg (fun q : LocallyConstant S ℕ ↦ q x) heq |>.trans (hrank x)

end

end PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf

end FiniteLocallyFree

namespace PaperLib.AlgebraicGeometry.Modules.Descent

noncomputable section

/-- **Nontrivial Separation Witnesses on `Spec ℤ`.** On the nonempty scheme `Spec ℤ`:
1. `ℤ~` is an invertible quasi-coherent sheaf;
2. `(ℤ × ℤ)~` is finite locally free of constant rank `2`, hence not invertible;
3. `(ℤ/2ℤ)~` is finitely presented, hence of finite type, yet not finite locally free;
4. `(ℕ →₀ ℤ)~` is quasi-coherent, yet not of finite type. -/
theorem exists_quasicoherent_property_separations :
    let S : Scheme.{0} := Spec (.of ℤ)
    let T : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op S)
    Nonempty S ∧
      (∃ E : QuasicoherentSheaf S, isInvertible.prop T E) ∧
      (∃ E : QuasicoherentSheaf S,
        (isFiniteLocallyFreeOfRank 2).prop T E ∧ ¬ isInvertible.prop T E) ∧
      (∃ E : QuasicoherentSheaf S,
        isFinitePresentation.prop T E ∧ ¬ isFiniteLocallyFree.prop T E) ∧
      (∃ E : QuasicoherentSheaf S, ¬ isFiniteType.prop T E) := by
  let S : Scheme.{0} := Spec (.of ℤ)
  let T : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op S)
  have hne : Nonempty S :=
    Nonempty.map (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) inferInstance
  let p₀ : S := Classical.choice hne
  refine ⟨⟨p₀⟩, ?_, ?_, ?_, ?_⟩
  -- Step 1: `𝒪_S` is invertible.
  · exact ⟨(FiniteLocallyFreeSheaf.toQuasicoherent S).obj
      ((InvertibleSheaf.toFiniteLocallyFree S).obj (InvertibleSheaf.trivial S)),
      (InvertibleSheaf.trivial S).property⟩
  -- Step 2: `(ℤ × ℤ)~` has constant rank `2`, hence is not invertible.
  · let E₂ := (FiniteLocallyFreeSheaf.toQuasicoherent S).obj (FiniteLocallyFreeSheaf.free S Bool)
    have h2 : (isFiniteLocallyFreeOfRank 2).prop T E₂ := by
      rw [isFiniteLocallyFreeOfRank_prop_iff]
      refine ⟨(FiniteLocallyFreeSheaf.free S Bool).property, fun x ↦ ?_⟩
      change (FiniteLocallyFreeSheaf.free S Bool).rank x = 2
      simp
    refine ⟨E₂, h2, fun h1 ↦ ?_⟩
    obtain ⟨h', hrank1⟩ := (isFiniteLocallyFreeOfRank_prop_iff 1 T E₂).mp
      ((isInvertible_prop_iff_isFiniteLocallyFreeOfRank_one T E₂).mp h1)
    have heq : (FiniteLocallyFreeSheaf.free S Bool).rank p₀ =
        FiniteLocallyFreeSheaf.rank (X := S) ⟨E₂.obj, h'⟩ p₀ :=
      congrArg (fun q : LocallyConstant S ℕ ↦ q p₀)
        (FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl _))
    have h2p : (FiniteLocallyFreeSheaf.free S Bool).rank p₀ = 2 := by simp
    have h1p := hrank1 p₀
    omega
  -- Step 3: `(ℤ/2ℤ)~` is finitely presented, yet not flat and hence not finite locally free.
  · let M₃ : ModuleCat.{0} (CommRingCat.of ℤ) := ModuleCat.of (CommRingCat.of ℤ) (ZMod 2)
    let E₃ : QuasicoherentSheaf S := (tildeEquiv (R := .of ℤ)).functor.obj M₃
    have hfp₃ : Module.FinitePresentation ℤ (ZMod 2) := by
      refine Module.finitePresentation_of_surjective
        (Algebra.linearMap ℤ (ZMod 2)) (ZMod.ringHom_surjective (Int.castRingHom (ZMod 2))) ?_
      exact Module.Finite.iff_fg.mp inferInstance
    have hfpE₃ : isFinitePresentation.prop T E₃ :=
      (ModuleCat.isFinitePresentation_tilde_iff M₃).mpr hfp₃
    refine ⟨E₃, hfpE₃, fun hflf ↦ ?_⟩
    obtain ⟨-, hproj⟩ := (isFiniteLocallyFree_tilde_iff M₃).mp hflf
    have : Module.Flat ℤ M₃ := Module.Flat.of_projective
    let dbl : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    have hdbl_inj : Function.Injective dbl := fun a b (hab : 2 * a = 2 * b) ↦
      mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M₃) dbl hdbl_inj
    have hzero : dbl.rTensor M₃ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
      have h2 : ((2 : ℤ) • (1 : ZMod 2)) = 0 := by decide
      calc dbl.rTensor M₃ ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2))
          = ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ZMod 2) := by simp [dbl]
        _ = (1 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 2)) := TensorProduct.smul_tmul (2 : ℤ) 1 1
        _ = 0 := by rw [h2, TensorProduct.tmul_zero]
    have h10 : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) : TensorProduct ℤ ℤ M₃) = 0 :=
      hinj (hzero.trans (map_zero _).symm)
    have h1 := congrArg (TensorProduct.lid ℤ (ZMod 2)) h10
    simp at h1
  -- Step 4: `(ℕ →₀ ℤ)~` is not of finite type.
  · let M₄ : ModuleCat.{0} (CommRingCat.of ℤ) := ModuleCat.of (CommRingCat.of ℤ) (ℕ →₀ ℤ)
    let E₄ : QuasicoherentSheaf S := (tildeEquiv (R := .of ℤ)).functor.obj M₄
    refine ⟨E₄, fun hft ↦ ?_⟩
    have hfin : Module.Finite ℤ M₄ :=
      (ModuleCat.isFiniteType_tilde_iff M₄).mp ((isFiniteType_prop_iff T E₄).mp hft)
    obtain ⟨s, hs⟩ := hfin.fg_top
    let N : ℕ := s.sup (fun f : ℕ →₀ ℤ ↦ f.support.sup id) + 1
    have hmem : (Finsupp.single N (1 : ℤ) : ℕ →₀ ℤ) ∈ Submodule.span ℤ (s : Set (ℕ →₀ ℤ)) := by
      rw [hs]; trivial
    let evalN : (ℕ →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply N
    have hzero_on_s : ∀ f ∈ (s : Set (ℕ →₀ ℤ)), evalN f = 0 := by
      intro f hf
      change f N = 0
      by_contra hne
      have hNsup : N ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hle₁ : N ≤ f.support.sup id := Finset.le_sup (f := id) hNsup
      have hle₂ : f.support.sup id ≤ s.sup (fun g : ℕ →₀ ℤ ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ ℤ ↦ g.support.sup id) hf
      omega
    have heval : evalN (Finsupp.single N (1 : ℤ)) = 0 :=
      Submodule.span_induction (p := fun x _ ↦ evalN x = 0) hzero_on_s (map_zero evalN)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun a _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
    simp [evalN] at heval

end

end PaperLib.AlgebraicGeometry.Modules.Descent
