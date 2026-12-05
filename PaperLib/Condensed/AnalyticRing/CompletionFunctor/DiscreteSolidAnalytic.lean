/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Condensed.AnalyticRing.CompletionFunctor.PreAnalyticCompletion
public import Mathlib.Condensed.Solid

import PaperLib.Condensed.Profinite.GleasonCover.GleasonTestSites
import PaperLib.Condensed.Solid.Stability.DiscreteSolid

/-!
# The Discrete Solid Pre-Analytic Ring

This module constructs the discrete solid pre-analytic ring structure
`discreteSolidPreAnalyticRing R` on the discrete condensed ring `discrete R` for any ring
`R : Type (u + 1)` and proves, under standard Lean axioms, that a condensed `discrete R`-module is
complete with respect to `discreteSolidPreAnalyticRing R` if and only if its underlying condensed
`R`-module is solid (`CondensedMod.IsSolid R`) across all profinite spaces
(`PaperLib.Condensed.AnalyticRing.isCompleteAnalyticMod_discreteSolid_iff`).

The proof dualizes profinite Čech–Nöbeling splitting maps
`LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ` along the pointwise right Kan extension
characterizing `R[Y]^■`, obtaining a split coequalizer of solidifications along a `Stonean`
presentation `S ↠ X` and `T ↠ S ×_X S`.

## Main definitions

* `PaperLib.Condensed.AnalyticRing.discreteSolidPreAnalyticRing`: the discrete solid pre-analytic
  ring structure `R_■` on the discrete condensed ring `discrete R`.
* `PaperLib.Condensed.AnalyticRing.trivialToDiscreteSolidPreAnalyticRingHom`: canonical comparison
  morphism of pre-analytic rings from `trivialPreAnalyticRing (discrete R)` to
  `discreteSolidPreAnalyticRing R`.

## Main results

* `PaperLib.Condensed.AnalyticRing.discreteSolidPreAnalyticRing_gen`,
  `PaperLib.Condensed.AnalyticRing.discreteSolidPreAnalyticRing_unit_eq`: defining generator
  functor and unit compatibility equations of `discreteSolidPreAnalyticRing R`.
* `PaperLib.Condensed.AnalyticRing.trivialToDiscreteSolidPreAnalyticRingHom_ringHom`,
  `PaperLib.Condensed.AnalyticRing.trivialToDiscreteSolidPreAnalyticRingHom_genHom_apply`:
  underlying condensed ring identity and sectionwise unit factorization of
  `trivialToDiscreteSolidPreAnalyticRingHom R`.
* `PaperLib.Condensed.AnalyticRing.isCompleteAnalyticMod_discreteSolid_iff`: completeness with
  respect to `discreteSolidPreAnalyticRing R` coincides with solidity (`CondensedMod.IsSolid R`).

## References

* D. Clausen and P. Scholze, *Lectures on Analytic Geometry* (2020), Lecture Notes, University of
  Bonn, Lecture VII, Proposition 7.5.
* P. Scholze, *Lectures on Condensed Mathematics* (2019), Lecture Notes, University of Bonn,
  Lectures V–VI (`[scholze2019condensed]`).
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015), in *De la
  géométrie algébrique aux formes automorphes (I)*, Soc. Math. France, pp. 99–201,
  ISBN 978-2-85629-805-3, Zbl 1351.19001, Section 4.
* [A. M. Gleason, *Projective topological spaces*][gleason1958] (1958), Illinois J. Math. 2,
  pp. 482–489, MR121775.

## Tags

condensed mathematics, analytic ring, solid module, discrete ring, Stonean
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open Condensed.ProfiniteAnalytic
open scoped Condensed.ProfiniteAnalytic

namespace PaperLib.Condensed.AnalyticRing

section DiscreteSolidBridge

private noncomputable def isoOfCoyonedaEquiv {C : Type*} [Category* C] {X Y : C}
    (e : ∀ Z : C, (X ⟶ Z) ≃ (Y ⟶ Z))
    (hnat : ∀ {Z W : C} (f : X ⟶ Z) (g : Z ⟶ W), e W (f ≫ g) = e Z f ≫ g) : X ≅ Y :=
  (Coyoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun Z ↦ (e Z).toIso)
      (fun {Z W} g ↦ by ext f; exact hnat f g))).unop.symm

private lemma isoOfCoyonedaEquiv_hom {C : Type*} [Category* C] {X Y : C}
    (e : ∀ Z : C, (X ⟶ Z) ≃ (Y ⟶ Z))
    (hnat : ∀ {Z W : C} (f : X ⟶ Z) (g : Z ⟶ W), e W (f ≫ g) = e Z f ≫ g) :
    (isoOfCoyonedaEquiv e hnat).hom = (e Y).symm (𝟙 Y) := by
  simp [isoOfCoyonedaEquiv, Functor.FullyFaithful.preimageIso_inv,
    Coyoneda.fullyFaithful_preimage]

private noncomputable instance instIsSolid_finCoprodProfiniteSolid
    (R : Type (u + 1)) [Ring R] {n : ℕ} (S : Fin n → Stonean.{u}) :
    CondensedMod.IsSolid R
      (∐ fun i : Fin n ↦
        (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj (S i))) := by
  let _ : HasFiniteBiproducts (CondensedMod.{u} R) := HasFiniteBiproducts.of_hasFiniteProducts
  let f : Fin n → CondensedMod.{u} R :=
    fun i ↦ (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj (S i))
  let _ : HasBiproduct f := inferInstance
  let e : (∐ f) ≅ (∏ᶜ f) := (biproduct.isoCoproduct f).symm ≪≫ biproduct.isoProduct f
  have _ : CondensedMod.IsSolid R (∏ᶜ f) := _root_.Condensed.SolidStability.isSolid_prod f
    (fun i ↦ _root_.Condensed.SolidStability.isSolid_profiniteSolid R
      (Stonean.toProfinite.obj (S i)))
  exact _root_.Condensed.SolidStability.isSolid_of_iso e.symm

private noncomputable instance instPreservesFiniteCoproducts_stoneanProfiniteSolid
    (R : Type (u + 1)) [Ring R] :
    PreservesFiniteCoproducts (Stonean.toProfinite ⋙ _root_.Condensed.profiniteSolid.{u} R) where
  preserves n :=
    ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
      let G := Stonean.toProfinite ⋙ _root_.Condensed.profiniteFree.{u} R
      have hFree (M : CondensedMod.{u} R) :=
        bijective_of_homEquiv_stonean (G := G) hc M
          (Stonean.toCompHaus.op ⋙ M.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} R))
          ((Presheaf.isSheaf_iff_isSheaf_forget (coherentTopology Stonean.{u}) _
            (CategoryTheory.forget (ModuleCat.{u + 1} R))).mp
            (Stonean.toCompHaus.op_comp_isSheaf
              (coherentTopology Stonean.{u}) (coherentTopology CompHaus.{u}) M))
          (fun S ↦ PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus M)
          (fun φ f ↦ PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R
            (Stonean.toCompHaus.map φ) M f)
      let f : Fin n → CondensedMod.{u} R :=
        fun i ↦ (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj (K.obj ⟨i⟩))
      let L := ∐ f
      let R_obj := (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj c.pt)
      have _ : CondensedMod.IsSolid R L :=
        instIsSolid_finCoprodProfiniteSolid R (fun i ↦ K.obj ⟨i⟩)
      have _ : CondensedMod.IsSolid R R_obj :=
        _root_.Condensed.SolidStability.isSolid_profiniteSolid R _
      let fwd : L ⟶ R_obj := Sigma.desc fun i ↦
        (_root_.Condensed.profiniteSolid.{u} R).map (Stonean.toProfinite.map (c.ι.app ⟨i⟩))
      let g_pre : G.obj c.pt ⟶ L :=
        ((hFree L).surjective fun i ↦
          (_root_.Condensed.profiniteSolidification R).app _ ≫ Sigma.ι f i).choose
      have hg_pre (i : Fin n) : G.map (c.ι.app ⟨i⟩) ≫ g_pre =
          (_root_.Condensed.profiniteSolidification R).app _ ≫ Sigma.ι f i :=
        congrFun ((hFree L).surjective fun k ↦
          (_root_.Condensed.profiniteSolidification R).app _ ≫ Sigma.ι f k).choose_spec i
      let bwd : R_obj ⟶ L :=
        _root_.Condensed.SolidStability.solidLift L (Stonean.toProfinite.obj c.pt) g_pre
      have hbwd_eq :
          (_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj c.pt) ≫ bwd =
            g_pre :=
        _root_.Condensed.SolidStability.solidification_comp_solidLift L
          (Stonean.toProfinite.obj c.pt) g_pre
      have hL_id : fwd ≫ bwd = 𝟙 L := by
        apply Limits.Sigma.hom_ext; intro i
        rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
        apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
        have hnat := (_root_.Condensed.profiniteSolidification R).naturality
          (Stonean.toProfinite.map (c.ι.app ⟨i⟩))
        change (_root_.Condensed.profiniteSolidification R).app
              (Stonean.toProfinite.obj (K.obj ⟨i⟩)) ≫
            ((_root_.Condensed.profiniteSolid R).map
              (Stonean.toProfinite.map (c.ι.app ⟨i⟩)) ≫ bwd) = _
        rw [← Category.assoc, ← hnat, Category.assoc]
        change G.map (c.ι.app ⟨i⟩) ≫
            ((_root_.Condensed.profiniteSolidification R).app
              (Stonean.toProfinite.obj c.pt) ≫ bwd) = _
        rw [hbwd_eq, hg_pre i]
      have hR_id : bwd ≫ fwd = 𝟙 R_obj := by
        apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
        rw [← Category.assoc, hbwd_eq, Category.comp_id]
        apply (hFree R_obj).injective; funext i
        change G.map (c.ι.app ⟨i⟩) ≫ (g_pre ≫ fwd) = G.map (c.ι.app ⟨i⟩) ≫
            (_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj c.pt)
        rw [← Category.assoc, hg_pre i, Category.assoc, Sigma.ι_comp_desc]
        exact ((_root_.Condensed.profiniteSolidification R).naturality
          (Stonean.toProfinite.map (c.ι.app ⟨i⟩))).symm
      let c_cofan : Cocone (K ⋙ Stonean.toProfinite ⋙ _root_.Condensed.profiniteSolid.{u} R) :=
        { pt := L
          ι :=
            { app := fun ⟨i⟩ ↦ Sigma.ι f i
              naturality := fun ⟨i⟩ ⟨j⟩ φ ↦ by
                cases Discrete.eq_of_hom φ
                simp only [Functor.comp_obj, Functor.const_obj_obj, Discrete.functor_map_id,
                  Category.id_comp, Category.comp_id] } }
      let hc_cofan : IsColimit c_cofan := IsColimit.mk
        (fun s ↦ Sigma.desc fun i ↦ s.ι.app ⟨i⟩) (fun _ ⟨_⟩ ↦ Sigma.ι_comp_desc _ _)
        (fun s m hm ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
          change Sigma.ι f i ≫ m = Sigma.ι f i ≫ Sigma.desc fun k ↦ s.ι.app ⟨k⟩
          rw [Sigma.ι_comp_desc]; exact hm ⟨i⟩)
      exact ⟨IsColimit.ofIsoColimit hc_cofan
        (Cocone.ext ⟨fwd, bwd, hL_id, hR_id⟩ fun ⟨i⟩ ↦ Sigma.ι_comp_desc _ i)⟩
    ⟩⟩

private noncomputable def freeStoneanDiscreteIso (R : Type (u + 1)) [Ring R] :
    Stonean.toProfinite ⋙ _root_.Condensed.profiniteFree.{u} R ⋙
        (discreteModEquivCondensedModObj.{u} R).functor ≅
      freeStoneanFunctor (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) := by
  -- Step 1: Build the natural Hom-set equivalence via the adjunction chain.
  let A := discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)
  let eqv := discreteModEquivCondensedModObj.{u} R
  let eHom (S : Stonean.{u}) (M : CondensedModObj.{u} A) :
      (eqv.functor.obj
          ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) ⟶ M) ≃
        ((freeStoneanFunctor A).obj S ⟶ M) :=
    (eqv.toAdjunction.homEquiv
        ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) M).trans <|
      (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus
        (eqv.inverse.obj M)).trans <|
      (discreteModEquivCondensedModObjInverseSectionEquiv R M ⟨S.compHaus⟩).trans
        (freeStoneanHomEquiv A S M).symm
  have hnat (S : Stonean.{u}) {M N : CondensedModObj.{u} A}
      (f : eqv.functor.obj
        ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) ⟶ M)
      (g : M ⟶ N) : eHom S N (f ≫ g) = eHom S M f ≫ g := by
    apply (freeStoneanHomEquiv A S N).injective
    change (freeStoneanHomEquiv A S N)
      ((freeStoneanHomEquiv A S N).symm
        (discreteModEquivCondensedModObjInverseSectionEquiv R N ⟨S.compHaus⟩
          (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus
            (eqv.inverse.obj N)
            (eqv.toAdjunction.homEquiv
              ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) N
              (f ≫ g))))) =
      (freeStoneanHomEquiv A S N) (eHom S M f ≫ g)
    rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply]
    change (discreteModEquivCondensedModObjInverseSectionEquiv R N ⟨S.compHaus⟩)
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus
          (eqv.inverse.obj N)
          (eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) N
            (f ≫ g))) =
      (g.val.app ⟨S.compHaus⟩).hom
        ((freeStoneanHomEquiv A S M)
          ((freeStoneanHomEquiv A S M).symm
            (discreteModEquivCondensedModObjInverseSectionEquiv R M ⟨S.compHaus⟩
              (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus
                (eqv.inverse.obj M) (eqv.toAdjunction.homEquiv
                  ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) M
                  f)))))
    rw [Equiv.apply_symm_apply, eqv.toAdjunction.homEquiv_naturality_right]
    exact (congrArg (discreteModEquivCondensedModObjInverseSectionEquiv R N ⟨S.compHaus⟩)
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_right
          R S.compHaus _ (eqv.inverse.map g))).trans
      (discreteModEquivCondensedModObj_inverse_hom_apply R g ⟨S.compHaus⟩ _)
  -- Step 2: Extract pointwise isomorphisms via Yoneda (`Coyoneda.fullyFaithful`).
  let hcomp (S : Stonean.{u}) := isoOfCoyonedaEquiv (eHom S) (hnat S)
  refine NatIso.ofComponents hcomp fun {S T} φ ↦ ?_
  have happ (U : Stonean.{u}) (M : CondensedModObj.{u} A)
      (v : (freeStoneanFunctor A).obj U ⟶ M) :
      discreteModEquivCondensedModObjInverseSectionEquiv R M ⟨U.compHaus⟩
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R U.compHaus
          (eqv.inverse.obj M)
          (eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj U)) M
            ((hcomp U).hom ≫ v))) = freeStoneanHomEquiv A U M v := by
    have h1 := hnat U (hcomp U).hom v
    have h2 : eHom U ((freeStoneanFunctor A).obj U) (hcomp U).hom =
        𝟙 ((freeStoneanFunctor A).obj U) := by
      rw [isoOfCoyonedaEquiv_hom]
      exact (eHom U ((freeStoneanFunctor A).obj U)).apply_symm_apply (𝟙 _)
    rw [h2, Category.id_comp] at h1
    exact (Equiv.symm_apply_eq (freeStoneanHomEquiv A U M)).mp h1
  -- Step 3: Verify naturality of `hcomp` on `φ : S ⟶ T`.
  have hL_eq : (discreteModEquivCondensedModObjInverseSectionEquiv R _ ⟨S.compHaus⟩)
      ((PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus _)
        (eqv.toAdjunction.homEquiv
          ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) _
          (eqv.functor.map
              ((_root_.Condensed.profiniteFree.{u} R).map (Stonean.toProfinite.map φ)) ≫
            (hcomp T).hom))) =
      freeStoneanHomEquiv A S ((freeStoneanFunctor A).obj T) ((freeStoneanFunctor A).map φ) := by
    have h1 : eqv.toAdjunction.homEquiv
        ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) _
        (eqv.functor.map
            ((_root_.Condensed.profiniteFree.{u} R).map (Stonean.toProfinite.map φ)) ≫
          (hcomp T).hom) =
        (_root_.Condensed.profiniteFree.{u} R).map (Stonean.toProfinite.map φ) ≫
          eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T)) _
            (hcomp T).hom :=
      eqv.toAdjunction.homEquiv_naturality_left
        ((_root_.Condensed.profiniteFree.{u} R).map (Stonean.toProfinite.map φ)) (hcomp T).hom
    have h1' : (_root_.Condensed.profiniteFree.{u} R).map (Stonean.toProfinite.map φ) ≫
          eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T)) _
            (hcomp T).hom =
        (_root_.Condensed.free R).map (compHausToCondensed.map (Stonean.toCompHaus.map φ)) ≫
          eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T)) _
            (hcomp T).hom := rfl
    rw [h1, h1']
    have hleft := PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R
      (Stonean.toCompHaus.map φ) (eqv.inverse.obj ((freeStoneanFunctor A).obj T))
      (eqv.toAdjunction.homEquiv
        ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T))
        ((freeStoneanFunctor A).obj T) (hcomp T).hom)
    change discreteModEquivCondensedModObjInverseSectionEquiv R
        ((freeStoneanFunctor A).obj T) ⟨S.compHaus⟩
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus
          (eqv.inverse.obj ((freeStoneanFunctor A).obj T))
          ((_root_.Condensed.free R).map (compHausToCondensed.map (Stonean.toCompHaus.map φ)) ≫
            eqv.toAdjunction.homEquiv
              ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T))
              ((freeStoneanFunctor A).obj T) (hcomp T).hom)) = _
    rw [hleft, discreteModEquivCondensedModObj_inverse_map_apply]
    have hidT : (discreteModEquivCondensedModObjInverseSectionEquiv R _ ⟨T.compHaus⟩)
        ((PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R T.compHaus _)
          (eqv.toAdjunction.homEquiv
            ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj T)) _
            ((hcomp T).hom ≫ 𝟙 ((freeStoneanFunctor A).obj T)))) =
        freeStoneanHomEquiv A T ((freeStoneanFunctor A).obj T) (𝟙 _) :=
      happ T _ (𝟙 _)
    rw [Category.comp_id ((hcomp T).hom)] at hidT
    change (((condensedModToSheafAddCommGrp A).obj ((freeStoneanFunctor A).obj T)).obj.map
        (Stonean.toCompHaus.map φ).op).hom _ = _
    rw [hidT]
    exact (freeStoneanHomEquiv_comp_left A φ ((freeStoneanFunctor A).obj T) (𝟙 _)).symm.trans
      (congrArg (freeStoneanHomEquiv A S _) (Category.comp_id _))
  have hR_eq : (discreteModEquivCondensedModObjInverseSectionEquiv R _ ⟨S.compHaus⟩)
      ((PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus _)
        (eqv.toAdjunction.homEquiv
          ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)) _
          ((hcomp S).hom ≫ (freeStoneanFunctor A).map φ))) =
      freeStoneanHomEquiv A S ((freeStoneanFunctor A).obj T) ((freeStoneanFunctor A).map φ) :=
    happ S _ ((freeStoneanFunctor A).map φ)
  apply (eqv.toAdjunction.homEquiv
    ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S))
    ((freeStoneanFunctor A).obj T)).injective
  apply (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R S.compHaus _).injective
  apply (discreteModEquivCondensedModObjInverseSectionEquiv R _ ⟨S.compHaus⟩).injective
  exact hL_eq.trans hR_eq.symm

/-- The discrete solid pre-analytic ring structure `R_■` on the discrete condensed ring
`discreteToCondensedRingFunctor.obj (RingCat.of R)` associated to any ring `R : Type (u + 1)`,
sending `S : Stonean.{u}` to the solidification `R[S]^■` transported across the equivalence
`discreteModEquivCondensedModObj R`. -/
noncomputable def discreteSolidPreAnalyticRing (R : Type (u + 1)) [Ring R] :
    PreAnalyticRing.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) where
  gen := Stonean.toProfinite ⋙ _root_.Condensed.profiniteSolid.{u} R ⋙
    (discreteModEquivCondensedModObj.{u} R).functor
  preservesFiniteCoproducts :=
    let _ := instPreservesFiniteCoproducts_stoneanProfiniteSolid R
    let _ : PreservesFiniteCoproducts (discreteModEquivCondensedModObj.{u} R).functor :=
      ⟨fun _ ↦ PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩
    Limits.comp_preservesFiniteCoproducts
      (Stonean.toProfinite ⋙ _root_.Condensed.profiniteSolid.{u} R)
      (discreteModEquivCondensedModObj.{u} R).functor
  unit := (freeStoneanDiscreteIso R).inv ≫
    Functor.whiskerLeft Stonean.toProfinite
      (Functor.whiskerRight (_root_.Condensed.profiniteSolidification R)
        (discreteModEquivCondensedModObj.{u} R).functor)

/-- The underlying generator functor of `discreteSolidPreAnalyticRing R`. -/
@[simp]
lemma discreteSolidPreAnalyticRing_gen (R : Type (u + 1)) [Ring R] :
    (discreteSolidPreAnalyticRing R).gen =
      Stonean.toProfinite ⋙ _root_.Condensed.profiniteSolid.{u} R ⋙
        (discreteModEquivCondensedModObj.{u} R).functor := by
  simp only [discreteSolidPreAnalyticRing]

/-- Compatibility of `(discreteSolidPreAnalyticRing R).unit` at each `S : Stonean.{u}`: it
factors via `(freeStoneanFunctor (discrete R)).obj S ≅ eqv.functor.obj (R[S])` followed by
`eqv.functor.map ((Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S))`. -/
lemma discreteSolidPreAnalyticRing_unit_eq (R : Type (u + 1)) [Ring R] (S : Stonean.{u}) :
    ∃ (e : (freeStoneanFunctor (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))).obj S ≅
        (discreteModEquivCondensedModObj.{u} R).functor.obj
          ((_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S))),
      (discreteSolidPreAnalyticRing R).unit.app S =
        e.hom ≫
          (discreteModEquivCondensedModObj.{u} R).functor.map
            ((_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S)) ≫
          eqToHom (congrArg (fun G : Stonean.{u} ⥤
              CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) ↦
                G.obj S)
            (discreteSolidPreAnalyticRing_gen R).symm) :=
  ⟨((freeStoneanDiscreteIso R).app S).symm, by
    simp only [discreteSolidPreAnalyticRing, Functor.comp_obj, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.app_inv,
      eqToHom_naturality, eqToHom_refl, Category.id_comp]⟩

/-- Canonical comparison morphism of pre-analytic rings from `trivialPreAnalyticRing (discrete R)`
to `discreteSolidPreAnalyticRing R`, induced by `discreteSolidPreAnalyticRing.unit`. -/
noncomputable def trivialToDiscreteSolidPreAnalyticRingHom
    (R : Type (u + 1)) [Ring R] :
    PreAnalyticRingHom
      (trivialPreAnalyticRing (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)))
      (discreteSolidPreAnalyticRing R) :=
  let A := discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)
  let e : (trivialPreAnalyticRing A).gen ⟶ freeStoneanFunctor A :=
    eqToHom (trivialPreAnalyticRing_gen A)
  let ι : (discreteSolidPreAnalyticRing R).gen ⟶
      (discreteSolidPreAnalyticRing R).gen ⋙ condensedRestrictScalars (𝟙 A) :=
    { app := fun S ↦
        { val :=
            { app := fun X ↦ ModuleCat.ofHom
                (X := ((discreteSolidPreAnalyticRing R).gen.obj S).val.obj X)
                (Y := (((discreteSolidPreAnalyticRing R).gen ⋙
                  condensedRestrictScalars (𝟙 A)).obj S).val.obj X)
                { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              naturality := fun _ ↦ by apply ModuleCat.hom_ext; ext x; rfl } }
      naturality := fun {S T} φ ↦ by ext X x; rfl }
  { ringHom := 𝟙 A
    genHom := e ≫ (discreteSolidPreAnalyticRing R).unit ≫ ι
    unit_comm := fun S ↦ by
      let T := (condensedRestrictScalars (𝟙 A)).obj ((discreteSolidPreAnalyticRing R).gen.obj S)
      change (trivialPreAnalyticRing A).unit.app S ≫
          e.app S ≫ (discreteSolidPreAnalyticRing R).unit.app S ≫ ι.app S =
        (freeStoneanHomEquiv A S T).symm
          ((condensedRestrictScalarsSectionEquiv (𝟙 A)
              ((discreteSolidPreAnalyticRing R).gen.obj S) ⟨S.compHaus⟩).symm
            (freeStoneanHomEquiv A S ((discreteSolidPreAnalyticRing R).gen.obj S)
              ((discreteSolidPreAnalyticRing R).unit.app S)))
      have hunit : (trivialPreAnalyticRing A).unit.app S ≫ e.app S =
          𝟙 ((freeStoneanFunctor A).obj S) := by
        rw [trivialPreAnalyticRing_unit]
        simp only [trivialPreAnalyticRing_gen, eqToHom_naturality, Category.comp_id, eqToHom_app,
          eqToHom_trans, eqToHom_refl, e]
      rw [← Category.assoc, ← Category.assoc, hunit, Category.id_comp]
      apply (freeStoneanHomEquiv A S T).injective
      rw [freeStoneanHomEquiv_comp_right, Equiv.apply_symm_apply]
      exact (condensedRestrictScalarsSectionEquiv_symm_apply (𝟙 A)
        ((discreteSolidPreAnalyticRing R).gen.obj S) ⟨S.compHaus⟩ _).symm }

/-- The underlying condensed ring homomorphism of `trivialToDiscreteSolidPreAnalyticRingHom R`
is the identity on `discrete R`. -/
@[simp]
lemma trivialToDiscreteSolidPreAnalyticRingHom_ringHom (R : Type (u + 1)) [Ring R] :
    (trivialToDiscreteSolidPreAnalyticRingHom R).ringHom =
      𝟙 (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)) := by
  simp only [trivialToDiscreteSolidPreAnalyticRingHom]

/-- On sections over `X : CompHaus.{u}ᵒᵖ`, `(trivialToDiscreteSolidPreAnalyticRingHom R).genHom`
acts via `(discreteSolidPreAnalyticRing R).unit` after identifying `(trivialPreAnalyticRing _).gen`
with `freeStoneanFunctor _`. -/
lemma trivialToDiscreteSolidPreAnalyticRingHom_genHom_apply (R : Type (u + 1)) [Ring R]
    (S : Stonean.{u}) (X : CompHaus.{u}ᵒᵖ)
    (x : ((trivialPreAnalyticRing
      (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))).gen.obj S).val.obj X) :
    condensedRestrictScalarsSectionEquiv
        (trivialToDiscreteSolidPreAnalyticRingHom R).ringHom
        ((discreteSolidPreAnalyticRing R).gen.obj S) X
        ((((trivialToDiscreteSolidPreAnalyticRingHom R).genHom.app S).val.app X).hom x) =
      (((discreteSolidPreAnalyticRing R).unit.app S).val.app X).hom
        (((eqToHom (trivialPreAnalyticRing_gen
          (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R)))).app S).val.app X |>.hom x) := by
  rw [condensedRestrictScalarsSectionEquiv_apply]
  simp only [trivialToDiscreteSolidPreAnalyticRingHom]
  rfl

private lemma isSolid_finFree (R : Type (u + 1)) [Ring R] (F : FintypeCat.{u}) :
    CondensedMod.IsSolid R ((_root_.Condensed.finFree.{u} R).obj F) := by
  have _ : CondensedMod.IsSolid R
      ((_root_.Condensed.SolidStability.discreteFinFree.{u} R).obj F) :=
    _root_.Condensed.SolidStability.isSolid_discrete_bridge R _
  exact _root_.Condensed.SolidStability.isSolid_of_iso
    ((_root_.Condensed.SolidStability.finFreeIsoDiscrete.{u} R).app F).symm

private abbrev ptFin : FintypeCat.{u} := FintypeCat.of PUnit.{u + 1}

private abbrev ptProf : Profinite.{u} := FintypeCat.toProfinite.obj ptFin.{u}

private noncomputable def ptHomProfinite {X : Profinite.{u}} (x : X) : ptProf.{u} ⟶ X :=
  CompHausLike.ofHom _ ⟨fun _ ↦ x, continuous_const⟩

private noncomputable def ptHomFin {F : FintypeCat.{u}} (s : F) : ptFin.{u} ⟶ F :=
  FintypeCat.homMk (fun _ ↦ s)

private lemma profiniteFree_to_finFree_ext {R : Type (u + 1)} [Ring R]
    {Z : Profinite.{u}} {F : FintypeCat.{u}}
    {g₁ g₂ : (_root_.Condensed.profiniteFree.{u} R).obj Z ⟶ (_root_.Condensed.finFree.{u} R).obj F}
    (h : ∀ z : Z, (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫ g₁ =
      (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫ g₂) : g₁ = g₂ := by
  let e := (_root_.Condensed.SolidStability.finFreeIsoDiscrete.{u} R).hom.app F
  refine (cancel_mono e).mp ?_
  let D := (_root_.Condensed.SolidStability.discreteFinFree.{u} R).obj F
  let Zc := profiniteToCompHaus.obj Z
  let pc := profiniteToCompHaus.obj ptProf.{u}
  apply (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Zc D).injective
  apply LocallyConstant.ext; intro z
  let ptc : pc ⟶ Zc := profiniteToCompHaus.map (ptHomProfinite z)
  have hL := PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R
    ptc D (g₁ ≫ e)
  have hR := PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R
    ptc D (g₂ ≫ e)
  have hk : ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫ (g₁ ≫ e)) =
      ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫ (g₂ ≫ e)) := by
    rw [← Category.assoc, ← Category.assoc, h z]
  exact congrArg (fun f : LocallyConstant pc (ULift.{u + 1} F →₀ R) ↦ f PUnit.unit)
    (hL.symm.trans ((congrArg _ hk).trans hR))

private noncomputable def scaleFreeToPoint (R : Type (u + 1)) [Ring R] (Z : Profinite.{u})
    (f : LocallyConstant Z ℤ) :
    (_root_.Condensed.profiniteFree.{u} R).obj Z ⟶
      (_root_.Condensed.finFree.{u} R).obj ptFin.{u} :=
  let Zc := profiniteToCompHaus.obj Z
  let pc := profiniteToCompHaus.obj ptProf.{u}
  let D := (_root_.Condensed.SolidStability.discreteFinFree.{u} R).obj ptFin.{u}
  let φ₀ : LocallyConstant pc (ULift.{u + 1} ptFin.{u} →₀ R) :=
    PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D
      ((_root_.Condensed.SolidStability.finFreeIsoDiscrete.{u} R).hom.app ptFin.{u})
  let v₀ : ULift.{u + 1} ptFin.{u} →₀ R := φ₀ PUnit.unit
  (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Zc D).symm
    ⟨fun z : Zc ↦ (f z) • v₀, f.isLocallyConstant.comp fun n ↦ n • v₀⟩ ≫
    (_root_.Condensed.SolidStability.finFreeIsoDiscrete.{u} R).inv.app ptFin.{u}

private lemma ptHomProfinite_comp_scaleFreeToPoint (R : Type (u + 1)) [Ring R]
    (Z : Profinite.{u}) (f : LocallyConstant Z ℤ) (z : Z) :
    (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫ scaleFreeToPoint R Z f =
      (f z) • 𝟙 ((_root_.Condensed.finFree.{u} R).obj ptFin.{u}) := by
  let e := (_root_.Condensed.SolidStability.finFreeIsoDiscrete.{u} R).app ptFin.{u}
  let Zc := profiniteToCompHaus.obj Z
  let pc := profiniteToCompHaus.obj ptProf.{u}
  let ptc : pc ⟶ Zc := profiniteToCompHaus.map (ptHomProfinite z)
  let D := (_root_.Condensed.SolidStability.discreteFinFree.{u} R).obj ptFin.{u}
  apply (cancel_mono e.hom).mp
  apply (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D).injective
  let φ₀ : LocallyConstant pc (ULift.{u + 1} ptFin.{u} →₀ R) :=
    PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D e.hom
  let g0 : (_root_.Condensed.free.{u} R).obj Zc.toCondensed ⟶ D :=
    (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Zc D).symm
      ⟨fun w : Zc ↦ (f w) • φ₀ PUnit.unit, f.isLocallyConstant.comp fun n ↦ n • φ₀ PUnit.unit⟩
  have hL := PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R ptc D g0
  let pf : (_root_.Condensed.free.{u} R).obj pc.toCondensed ⟶
      (_root_.Condensed.free.{u} R).obj Zc.toCondensed :=
    (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z)
  let sc : (_root_.Condensed.free.{u} R).obj Zc.toCondensed ⟶
      (_root_.Condensed.finFree.{u} R).obj ptFin.{u} :=
    scaleFreeToPoint R Z f
  have hAssoc : (pf ≫ sc) ≫ e.hom =
      (_root_.Condensed.free.{u} R).map (compHausToCondensed.map ptc) ≫ g0 := by
    have h1 : (g0 ≫ e.inv) ≫ e.hom = g0 := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have h2 : sc = g0 ≫ e.inv := rfl
    have hpf : pf = (_root_.Condensed.free.{u} R).map (compHausToCondensed.map ptc) := rfl
    rw [hpf, h2, Category.assoc, h1]
  let e_hom : (_root_.Condensed.free.{u} R).obj pc.toCondensed ⟶ D := e.hom
  let r₀ : (_root_.Condensed.free.{u} R).obj pc.toCondensed ⟶
      (_root_.Condensed.free.{u} R).obj pc.toCondensed :=
    (f z) • 𝟙 ((_root_.Condensed.free.{u} R).obj pc.toCondensed)
  have hRhs : r₀ ≫ e_hom = (f z) • e_hom := by
    change ((f z) • 𝟙 ((_root_.Condensed.free.{u} R).obj pc.toCondensed)) ≫ e_hom = (f z) • e_hom
    rw [Preadditive.zsmul_comp, Category.id_comp]
  change PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D
      ((pf ≫ sc) ≫ e.hom) =
    PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D (r₀ ≫ e_hom)
  rw [hAssoc, hL, hRhs]
  have hadd : PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D
        ((f z) • e_hom) =
      (f z) • PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R pc D e_hom := by
    rw [← PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionAddEquiv_apply, map_zsmul,
      PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionAddEquiv_apply]
  have hg0 : PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Zc D g0 =
      ⟨fun w : Zc ↦ (f w) • φ₀ PUnit.unit,
        f.isLocallyConstant.comp fun n ↦ n • φ₀ PUnit.unit⟩ :=
    (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Zc D).apply_symm_apply _
  rw [hadd, hg0]
  apply LocallyConstant.ext; rintro ⟨⟩; rfl

private noncomputable def finFiberInd {Y : Profinite.{u}} {F : FintypeCat.{u}}
    (φ : Y ⟶ FintypeCat.toProfinite.obj F) (s : F) : LocallyConstant Y ℤ :=
  let _ := Classical.propDecidable
  let _ : TopologicalSpace F := ⊥
  let _ : DiscreteTopology F := ⟨rfl⟩
  ⟨fun y ↦ if φ y = s then 1 else 0,
    (IsLocallyConstant.of_discrete (fun t : F ↦ if t = s then (1 : ℤ) else 0)).comp_continuous
      φ.hom.hom.continuous⟩

private lemma finFiberInd_apply {Y : Profinite.{u}} {F : FintypeCat.{u}}
    (φ : Y ⟶ FintypeCat.toProfinite.obj F) (s : F) (y : Y) :
    let _ := Classical.propDecidable
    finFiberInd φ s y = if φ y = s then 1 else 0 := by
  classical
  change (let _ := Classical.propDecidable; if φ y = s then (1 : ℤ) else 0) = _
  congr 1

private lemma finFiberInd_sum_preimage {Y : Profinite.{u}} {F₁ F₂ : FintypeCat.{u}}
    [Fintype F₁]
    (φ₁ : Y ⟶ FintypeCat.toProfinite.obj F₁) (φ₂ : Y ⟶ FintypeCat.toProfinite.obj F₂)
    (g : F₁ ⟶ F₂) (hg : φ₁ ≫ FintypeCat.toProfinite.map g = φ₂) (t : F₂) :
    let _ := Classical.propDecidable
    finFiberInd φ₂ t =
      ∑ s ∈ Finset.univ.filter (fun s : F₁ ↦ g s = t), finFiberInd φ₁ s := by
  classical
  ext y
  rw [← LocallyConstant.evalₗ_apply ℤ y (∑ _ ∈ _, _), map_sum]
  simp only [LocallyConstant.evalₗ_apply, finFiberInd_apply]
  let y₁ : F₁ := φ₁ y
  have hφ : (φ₂ y : F₂) = g y₁ :=
    (congrArg (fun (k : Y ⟶ FintypeCat.toProfinite.obj F₂) ↦ k y) hg).symm
  change (if (φ₂ y : F₂) = t then (1 : ℤ) else 0) =
    ∑ s ∈ Finset.univ.filter (fun s : F₁ ↦ g s = t), if y₁ = s then (1 : ℤ) else 0
  by_cases h : g y₁ = t
  · rw [show (if (φ₂ y : F₂) = t then (1 : ℤ) else 0) = 1 from by
      rw [hφ]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    symm
    have hmem : y₁ ∈ Finset.univ.filter (fun s : F₁ ↦ g s = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact (Finset.sum_eq_single_of_mem y₁ hmem
      (fun s _ hs ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hs)).trans
      (ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc)
  · rw [show (if (φ₂ y : F₂) = t then (1 : ℤ) else 0) = 0 from by
      rw [hφ]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    symm; refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hneq : y₁ ≠ s := fun hc ↦ h ((congrArg g hc).trans (Finset.mem_filter.mp hs).2)
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hneq

private lemma finFiberInd_decomp_eval {Y Z : Profinite.{u}} {F : FintypeCat.{u}}
    (u : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ)
    (φ : Y ⟶ FintypeCat.toProfinite.obj F) (s : F)
    {FZ : FintypeCat.{u}} [Fintype FZ]
    (ψ : Z ⟶ FintypeCat.toProfinite.obj FZ) (c : FZ → ℤ)
    (hc : ∀ z : Z, u (finFiberInd φ s) z = c (ψ z)) :
    u (finFiberInd φ s) = ∑ v : FZ, c v • finFiberInd ψ v := by
  classical
  ext z
  rw [← LocallyConstant.evalₗ_apply ℤ z (∑ _ : FZ, _), map_sum]
  simp only [LocallyConstant.evalₗ_apply, LocallyConstant.coe_smul, Pi.smul_apply,
    smul_eq_mul, finFiberInd_apply]
  let ψz : FZ := ψ z
  change u (finFiberInd φ s) z = ∑ v : FZ, c v * if ψz = v then (1 : ℤ) else 0
  rw [Finset.sum_eq_single ψz]
  · have h1 : (if ψz = ψz then (1 : ℤ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [h1, mul_one, hc z]
  · intro v _ hv
    have h0 : (if ψz = v then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hv
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def dualizeConeLeg (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (u : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ)
    {F : FintypeCat.{u}} (φ : Y ⟶ FintypeCat.toProfinite.obj F) :
    (_root_.Condensed.profiniteSolid.{u} R).obj Z ⟶ (_root_.Condensed.finFree.{u} R).obj F :=
  have _ := isSolid_finFree R F
  let _ : Fintype F := Fintype.ofFinite F
  _root_.Condensed.SolidStability.solidLift ((_root_.Condensed.finFree.{u} R).obj F) Z <|
    ∑ s : F, scaleFreeToPoint R Z (u (finFiberInd φ s)) ≫
      (_root_.Condensed.finFree.{u} R).map (ptHomFin s)

private lemma pt_comp_solidification_comp_dualizeConeLeg (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (u : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ)
    {F : FintypeCat.{u}} (φ : Y ⟶ FintypeCat.toProfinite.obj F) (z : Z) :
    (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
        (_root_.Condensed.profiniteSolidification R).app Z ≫ dualizeConeLeg R u φ =
      let _ : Fintype F := Fintype.ofFinite F
      ∑ s : F, (u (finFiberInd φ s) z) • (_root_.Condensed.finFree.{u} R).map (ptHomFin s) := by
  have _ := isSolid_finFree R F
  let _ : Fintype F := Fintype.ofFinite F
  dsimp only [dualizeConeLeg]
  rw [_root_.Condensed.SolidStability.solidification_comp_solidLift, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Category.assoc, ptHomProfinite_comp_scaleFreeToPoint, Preadditive.zsmul_comp,
    Category.id_comp ((_root_.Condensed.finFree.{u} R).map (ptHomFin s))]

private lemma pt_solidification_map_finFree (R : Type (u + 1)) [Ring R]
    {Z : Profinite.{u}} {F : FintypeCat.{u}}
    (ψ : Z ⟶ FintypeCat.toProfinite.obj F) (z : Z) :
    (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
        (_root_.Condensed.profiniteSolidification R).app Z ≫
          (_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app F =
      (_root_.Condensed.finFree.{u} R).map (ptHomFin (ψ z : F)) := by
  let Fobj := (_root_.Condensed.finFree.{u} R).obj F
  have hnat := (_root_.Condensed.profiniteSolidification R).naturality ψ
  change (_root_.Condensed.profiniteFree.{u} R).map ψ ≫
      (_root_.Condensed.profiniteSolidification R).app (FintypeCat.toProfinite.obj F) =
    (_root_.Condensed.profiniteSolidification R).app Z ≫
      (_root_.Condensed.profiniteSolid.{u} R).map ψ at hnat
  have hfac : (_root_.Condensed.profiniteSolidification R).app (FintypeCat.toProfinite.obj F) ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app F = 𝟙 Fobj :=
    congrArg (fun η ↦ η.app F)
      (Functor.liftOfIsRightKanExtension_fac (_root_.Condensed.profiniteSolid R)
        (_root_.Condensed.profiniteSolidCounit R) (_root_.Condensed.profiniteFree R) (𝟙 _))
  have hpt : ptHomProfinite z ≫ ψ = FintypeCat.toProfinite.map (ptHomFin (ψ z : F)) := by
    ext ⟨⟩; rfl
  have hmapcomp : (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
      (_root_.Condensed.profiniteFree.{u} R).map ψ =
      (_root_.Condensed.profiniteFree.{u} R).map
        (FintypeCat.toProfinite.map (ptHomFin (ψ z : F))) := by
    rw [← (_root_.Condensed.profiniteFree.{u} R).map_comp, hpt]
  calc
    (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
        (_root_.Condensed.profiniteSolidification R).app Z ≫
          (_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app F
        = ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
            ((_root_.Condensed.profiniteSolidification R).app Z ≫
              (_root_.Condensed.profiniteSolid.{u} R).map ψ)) ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app F := by simp only [Category.assoc]
    _ = ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
            (_root_.Condensed.profiniteFree.{u} R).map ψ) ≫
          (_root_.Condensed.profiniteSolidification R).app (FintypeCat.toProfinite.obj F) ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app F := by
          rw [← hnat]; simp only [Category.assoc]
    _ = (_root_.Condensed.profiniteFree.{u} R).map
          (FintypeCat.toProfinite.map (ptHomFin (ψ z : F))) ≫ 𝟙 Fobj := by
          rw [hmapcomp, hfac]
    _ = (_root_.Condensed.finFree.{u} R).map (ptHomFin (ψ z : F)) := by
          change (_root_.Condensed.finFree.{u} R).map (ptHomFin (ψ z : F)) ≫ 𝟙 Fobj = _
          rw [Category.comp_id]

private noncomputable def dualizeSolidMap (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (u : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ) :
    (_root_.Condensed.profiniteSolid.{u} R).obj Z ⟶
      (_root_.Condensed.profiniteSolid.{u} R).obj Y :=
  (_root_.Condensed.profiniteSolidIsPointwiseRightKanExtension R Y).lift
    { pt := (_root_.Condensed.profiniteSolid.{u} R).obj Z
      π :=
        { app := fun j ↦ dualizeConeLeg R u j.hom
          naturality := fun {j₁ j₂} g ↦ by
            classical
            dsimp; rw [Category.id_comp]
            have _ := isSolid_finFree R j₂.right
            let _ : Fintype j₁.right := Fintype.ofFinite _
            let _ : Fintype j₂.right := Fintype.ofFinite _
            apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
            apply profiniteFree_to_finFree_ext; intro z
            have h1 := pt_comp_solidification_comp_dualizeConeLeg R u j₂.hom z
            have h2 := pt_comp_solidification_comp_dualizeConeLeg R u j₁.hom z
            dsimp only at h1 h2
            change (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
                (_root_.Condensed.profiniteSolidification R).app Z ≫ dualizeConeLeg R u j₂.hom =
              (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
                (_root_.Condensed.profiniteSolidification R).app Z ≫
                  (dualizeConeLeg R u j₁.hom ≫ (_root_.Condensed.finFree.{u} R).map g.right)
            rw [h1]
            have hR : (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
                (_root_.Condensed.profiniteSolidification R).app Z ≫
                  (dualizeConeLeg R u j₁.hom ≫ (_root_.Condensed.finFree.{u} R).map g.right) =
                (∑ s : j₁.right, (u (finFiberInd j₁.hom s) z) •
                    (_root_.Condensed.finFree.{u} R).map (ptHomFin s)) ≫
                  (_root_.Condensed.finFree.{u} R).map g.right := by
              have hL := congrArg (· ≫ (_root_.Condensed.finFree.{u} R).map g.right) h2
              simpa only [Category.assoc] using hL
            rw [hR, Preadditive.sum_comp]
            have hEq (t : j₂.right) :
                finFiberInd j₂.hom t =
                  ∑ s ∈ Finset.univ.filter (fun s : j₁.right ↦ g.right s = t),
                    finFiberInd j₁.hom s :=
              finFiberInd_sum_preimage j₁.hom j₂.hom g.right g.w t
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : j₁.right ↦ g.right s)
              (fun _ _ ↦ Finset.mem_univ _)]
            symm; refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hEq t, map_sum, ← LocallyConstant.evalₗ_apply ℤ z (∑ _ ∈ _, _), map_sum,
              Finset.sum_smul]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [LocallyConstant.evalₗ_apply, Preadditive.zsmul_comp,
              ← (_root_.Condensed.finFree.{u} R).map_comp,
              show ptHomFin s ≫ g.right = ptHomFin t from by
                ext ⟨⟩; exact (Finset.mem_filter.mp hs).2] } }

private lemma dualizeSolidMap_fac (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (u : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ)
    (j : StructuredArrow Y FintypeCat.toProfinite) :
    dualizeSolidMap R u ≫ (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
        (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right =
      dualizeConeLeg R u j.hom :=
  (_root_.Condensed.profiniteSolidIsPointwiseRightKanExtension R Y).fac _ j

private lemma dualizeSolidMap_comap (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (f : Z ⟶ Y) :
    dualizeSolidMap R (profiniteLocallyConstantComap f) =
      (_root_.Condensed.profiniteSolid.{u} R).map f := by
  classical
  apply (_root_.Condensed.profiniteSolidIsPointwiseRightKanExtension R Y).hom_ext; intro j
  let _ : Fintype j.right := Fintype.ofFinite _
  change dualizeSolidMap R _ ≫ (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right =
    (_root_.Condensed.profiniteSolid.{u} R).map f ≫
      (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right
  rw [dualizeSolidMap_fac]
  have _ := isSolid_finFree R j.right
  apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
  apply profiniteFree_to_finFree_ext; intro z
  rw [pt_comp_solidification_comp_dualizeConeLeg]
  let jf : j.right := j.hom (f z)
  have hR : (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
      (_root_.Condensed.profiniteSolidification R).app Z ≫
        (_root_.Condensed.profiniteSolid.{u} R).map f ≫
          (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right =
      (_root_.Condensed.finFree.{u} R).map (ptHomFin jf) := by
    rw [← Category.assoc ((_root_.Condensed.profiniteSolid.{u} R).map f),
      ← (_root_.Condensed.profiniteSolid.{u} R).map_comp]
    exact pt_solidification_map_finFree R (f ≫ j.hom) z
  rw [hR, Finset.sum_eq_single jf]
  · have h1 : profiniteLocallyConstantComap f (finFiberInd j.hom jf) z = 1 :=
      (finFiberInd_apply j.hom jf (f z)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    rw [h1, one_zsmul]
  · intro s _ hs
    have h0 : profiniteLocallyConstantComap f (finFiberInd j.hom s) z = 0 :=
      (finFiberInd_apply j.hom s (f z)).trans (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hs)
    rw [h0, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dualizeSolidMap_id (R : Type (u + 1)) [Ring R] (Y : Profinite.{u}) :
    dualizeSolidMap R (LinearMap.id : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Y ℤ) =
      𝟙 ((_root_.Condensed.profiniteSolid.{u} R).obj Y) := by
  have h := dualizeSolidMap_comap R (𝟙 Y)
  rwa [(_root_.Condensed.profiniteSolid.{u} R).map_id] at h

private lemma dualizeSolidMap_sub (R : Type (u + 1)) [Ring R]
    {Y Z : Profinite.{u}} (u₁ u₂ : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ) :
    dualizeSolidMap R (u₁ - u₂) = dualizeSolidMap R u₁ - dualizeSolidMap R u₂ := by
  apply (_root_.Condensed.profiniteSolidIsPointwiseRightKanExtension R Y).hom_ext; intro j
  let _ : Fintype j.right := Fintype.ofFinite _
  change dualizeSolidMap R (u₁ - u₂) ≫ (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right =
    (dualizeSolidMap R u₁ - dualizeSolidMap R u₂) ≫
      (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right
  rw [Preadditive.sub_comp, dualizeSolidMap_fac, dualizeSolidMap_fac, dualizeSolidMap_fac]
  have _ := isSolid_finFree R j.right
  apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
  apply profiniteFree_to_finFree_ext; intro z
  rw [Preadditive.comp_sub, Preadditive.comp_sub, pt_comp_solidification_comp_dualizeConeLeg,
    pt_comp_solidification_comp_dualizeConeLeg, pt_comp_solidification_comp_dualizeConeLeg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (u₁ (finFiberInd j.hom s) z - u₂ (finFiberInd j.hom s) z) • _ = _
  rw [sub_zsmul, sub_eq_add_neg]

private lemma dualizeSolidMap_comp (R : Type (u + 1)) [Ring R]
    {Y Z W : Profinite.{u}} (u₁ : LocallyConstant Y ℤ →ₗ[ℤ] LocallyConstant Z ℤ)
    (u₂ : LocallyConstant Z ℤ →ₗ[ℤ] LocallyConstant W ℤ) :
    dualizeSolidMap R (u₂.comp u₁) = dualizeSolidMap R u₂ ≫ dualizeSolidMap R u₁ := by
  classical
  apply (_root_.Condensed.profiniteSolidIsPointwiseRightKanExtension R Y).hom_ext; intro j
  change dualizeSolidMap R (u₂.comp u₁) ≫ (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right =
    (dualizeSolidMap R u₂ ≫ dualizeSolidMap R u₁) ≫
      (_root_.Condensed.profiniteSolid.{u} R).map j.hom ≫
      (_root_.Condensed.profiniteSolidCounit.{u} R).app j.right
  rw [dualizeSolidMap_fac, Category.assoc, dualizeSolidMap_fac]
  -- Step 1: Factor `dualizeConeLeg R u₁ j.hom` through a finite discrete quotient `FZ` of `Z`.
  let F := j.right
  let _ : Fintype F := Fintype.ofFinite F
  let ψ_lc : LocallyConstant Z (F → ℤ) :=
    ⟨fun z s ↦ u₁ (finFiberInd j.hom s) z, by
      rw [IsLocallyConstant.iff_isOpen_fiber]; intro v
      have hEq : (fun z s ↦ u₁ (finFiberInd j.hom s) z) ⁻¹' {v} =
          ⋂ s : F, (u₁ (finFiberInd j.hom s)) ⁻¹' {v s} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
        exact ⟨fun h s ↦ congrFun h s, fun h ↦ funext h⟩
      rw [hEq]
      exact isOpen_iInter_of_finite fun s ↦
        (u₁ (finFiberInd j.hom s)).isLocallyConstant.isOpen_fiber _⟩
  let FZ : FintypeCat.{u} := FintypeCat.of ψ_lc.discreteQuotient
  let _ : Fintype FZ := Fintype.ofFinite _
  let ψ : Z ⟶ FintypeCat.toProfinite.obj FZ := Z.asLimitCone.π.app ψ_lc.discreteQuotient
  have _ := isSolid_finFree R F
  let liftLC (s : F) : LocallyConstant (FintypeCat.toProfinite.obj FZ) ℤ :=
    ⟨fun v : FintypeCat.toProfinite.obj FZ ↦ ψ_lc.lift v s, by
      have _ : DiscreteTopology (FintypeCat.toProfinite.obj FZ) := ⟨rfl⟩
      exact IsLocallyConstant.of_discrete _⟩
  let L : (_root_.Condensed.finFree.{u} R).obj FZ ⟶ (_root_.Condensed.finFree.{u} R).obj F :=
    ∑ s : F, scaleFreeToPoint R (FintypeCat.toProfinite.obj FZ) (liftLC s) ≫
      (_root_.Condensed.finFree.{u} R).map (ptHomFin s)
  have hL_pt (v : FZ) :
      (_root_.Condensed.finFree.{u} R).map (ptHomFin v) ≫ L =
        ∑ s : F, (ψ_lc.lift v s) • (_root_.Condensed.finFree.{u} R).map (ptHomFin s) := by
    dsimp only [L]; rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let vP : FintypeCat.toProfinite.obj FZ := v
    change ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite vP) ≫
      scaleFreeToPoint R (FintypeCat.toProfinite.obj FZ) (liftLC s)) ≫
      (_root_.Condensed.finFree.{u} R).map (ptHomFin s) = _
    rw [ptHomProfinite_comp_scaleFreeToPoint R (FintypeCat.toProfinite.obj FZ) (liftLC s) vP,
      Preadditive.zsmul_comp, Category.id_comp ((_root_.Condensed.finFree.{u} R).map (ptHomFin s))]
    rfl
  have hfac_u1 : dualizeConeLeg R u₁ j.hom =
      (_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
        (_root_.Condensed.profiniteSolidCounit.{u} R).app FZ ≫ L := by
    apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
    apply profiniteFree_to_finFree_ext; intro z
    rw [pt_comp_solidification_comp_dualizeConeLeg]
    have hR : (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
        (_root_.Condensed.profiniteSolidification R).app Z ≫
          ((_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
            (_root_.Condensed.profiniteSolidCounit.{u} R).app FZ ≫ L) =
        (_root_.Condensed.finFree.{u} R).map (ptHomFin (ψ z : FZ)) ≫ L := by
      have hsub := pt_solidification_map_finFree R ψ z
      calc
        (_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
            (_root_.Condensed.profiniteSolidification R).app Z ≫
              ((_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
                (_root_.Condensed.profiniteSolidCounit.{u} R).app FZ ≫ L)
            = ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite z) ≫
                (_root_.Condensed.profiniteSolidification R).app Z ≫
                  (_root_.Condensed.profiniteSolid.{u} R).map ψ ≫
                    (_root_.Condensed.profiniteSolidCounit.{u} R).app FZ) ≫ L := by
              simp only [Category.assoc]
        _ = (_root_.Condensed.finFree.{u} R).map (ptHomFin (ψ z : FZ)) ≫ L := by rw [hsub]
    rw [hR, hL_pt (ψ z : FZ)]; rfl
  -- Step 2: Compare both sides on `W`-points using `dualizeSolidMap_fac` at `ψ` and
  -- decompose `u₁ (finFiberInd j.hom s)` along the fibers of `ψ`.
  rw [hfac_u1, ← Category.assoc, ← Category.assoc]
  have hfac2 := dualizeSolidMap_fac R u₂ (StructuredArrow.mk ψ)
  dsimp only [StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self] at hfac2
  rw [Category.assoc (dualizeSolidMap R u₂), hfac2]
  apply _root_.Condensed.SolidStability.solidExt_of_solidification_eq
  apply profiniteFree_to_finFree_ext; intro w
  rw [pt_comp_solidification_comp_dualizeConeLeg, ← Category.assoc, ← Category.assoc,
    Category.assoc ((_root_.Condensed.profiniteFree.{u} R).map (ptHomProfinite w)),
    pt_comp_solidification_comp_dualizeConeLeg, Preadditive.sum_comp]
  have hLHS :
      (∑ v : FZ,
        ((u₂ (finFiberInd ψ v) w) • (_root_.Condensed.finFree.{u} R).map (ptHomFin v)) ≫ L) =
      ∑ s : F, (∑ v : FZ, u₂ (finFiberInd ψ v) w * ψ_lc.lift v s) •
        (_root_.Condensed.finFree.{u} R).map (ptHomFin s) := by
    trans ∑ v : FZ, ∑ s : F, (u₂ (finFiberInd ψ v) w * ψ_lc.lift v s) •
        (_root_.Condensed.finFree.{u} R).map (ptHomFin s)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Preadditive.zsmul_comp, hL_pt v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      exact (mul_zsmul ((_root_.Condensed.finFree.{u} R).map (ptHomFin s))
        (u₂ (finFiberInd ψ v) w) (ψ_lc.lift v s)).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_smul (s := Finset.univ)
        (f := fun v : FZ ↦ u₂ (finFiberInd ψ v) w * ψ_lc.lift v s)
        (x := (_root_.Condensed.finFree.{u} R).map (ptHomFin s))).symm
  rw [hLHS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdecomp : u₁ (finFiberInd j.hom s) = ∑ v : FZ, (ψ_lc.lift v s) • finFiberInd ψ v :=
    finFiberInd_decomp_eval u₁ j.hom s ψ (fun v ↦ ψ_lc.lift v s) fun _ ↦ rfl
  congr 1
  change u₂ (u₁ (finFiberInd j.hom s)) w = _
  rw [hdecomp, map_sum, ← LocallyConstant.evalₗ_apply ℤ w (∑ _ : FZ, _), map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LocallyConstant.evalₗ_apply, map_zsmul]
  change ψ_lc.lift v s * u₂ (finFiberInd ψ v) w = _
  ring

private lemma isCompleteAnalyticMod_discreteSolid_iff_stonean (R : Type (u + 1)) [Ring R]
    (M : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))) :
    IsCompleteAnalyticMod (discreteSolidPreAnalyticRing R) M ↔
      ∀ S : Stonean.{u}, Function.Bijective (fun f :
        (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj S) ⟶
          (discreteModEquivCondensedModObj.{u} R).inverse.obj M ↦
            (_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S) ≫ f) := by
  let eqv := discreteModEquivCondensedModObj.{u} R
  let M₀ := eqv.inverse.obj M
  rw [isCompleteAnalyticMod_iff]
  refine forall_congr' fun S ↦ ?_
  let FS := (_root_.Condensed.profiniteFree.{u} R).obj (Stonean.toProfinite.obj S)
  let SS := (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj S)
  let isoS := (freeStoneanDiscreteIso R).app S
  let eL : (eqv.functor.obj SS ⟶ M) ≃ (SS ⟶ M₀) := eqv.toAdjunction.homEquiv SS M
  let eR : ((freeStoneanFunctor (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))).obj S ⟶
        M) ≃
      (FS ⟶ M₀) :=
    { toFun := fun g ↦ eqv.toAdjunction.homEquiv FS M (isoS.hom ≫ g)
      invFun := fun g ↦ isoS.inv ≫ (eqv.toAdjunction.homEquiv FS M).symm g
      left_inv := fun g ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply, ← Category.assoc, isoS.inv_hom_id, Category.id_comp]
      right_inv := fun g ↦ by
        dsimp only; rw [← Category.assoc]
        exact (congrArg (fun k ↦ eqv.toAdjunction.homEquiv FS M
          (k ≫ (eqv.toAdjunction.homEquiv FS M).symm g)) isoS.hom_inv_id).trans
          ((congrArg (eqv.toAdjunction.homEquiv FS M) (Category.id_comp _)).trans
            (Equiv.apply_symm_apply _ g)) }
  let mapG : (SS ⟶ M₀) → (FS ⟶ M₀) :=
    fun g ↦ (_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S) ≫ g
  have hsq : (fun f : (discreteSolidPreAnalyticRing R).gen.obj S ⟶ M ↦
        (discreteSolidPreAnalyticRing R).unit.app S ≫ f) = eR.symm ∘ mapG ∘ eL := by
    funext f
    have h1 := eqv.toAdjunction.homEquiv_naturality_left
      ((_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S)) f
    have h2 : eR ((discreteSolidPreAnalyticRing R).unit.app S ≫ f) = mapG (eL f) := by
      have hid : isoS.hom ≫ (freeStoneanDiscreteIso R).inv.app S = 𝟙 _ :=
        (freeStoneanDiscreteIso R).hom_inv_id_app S
      have hcomp : isoS.hom ≫ (discreteSolidPreAnalyticRing R).unit.app S =
          eqv.functor.map ((_root_.Condensed.profiniteSolidification R).app
            (Stonean.toProfinite.obj S)) := by
        change isoS.hom ≫ ((freeStoneanDiscreteIso R).inv.app S ≫ eqv.functor.map
          ((_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S))) = _
        rw [← Category.assoc, hid, Category.id_comp]
      change eqv.toAdjunction.homEquiv FS M
        (isoS.hom ≫ (discreteSolidPreAnalyticRing R).unit.app S ≫ f) = _
      rw [← Category.assoc isoS.hom, hcomp]
      exact h1
    exact ((Equiv.symm_apply_eq eR).mpr h2.symm).symm
  rw [hsq]
  exact ⟨fun h ↦ by
    have h1 := (eR.bijective.comp h).comp eL.symm.bijective
    have hEq : (eR ∘ (eR.symm ∘ mapG ∘ eL) ∘ eL.symm) = mapG := by
      funext g; dsimp only [Function.comp]
      rw [eR.apply_symm_apply, eL.apply_symm_apply]
    change Function.Bijective mapG
    rwa [← hEq], fun h ↦ eR.symm.bijective.comp (h.comp eL.bijective)⟩

private lemma isSolid_of_stonean_bijective (R : Type (u + 1)) [Ring R] (M₀ : CondensedMod.{u} R)
    (hS : ∀ S : Stonean.{u}, Function.Bijective (fun f :
      (_root_.Condensed.profiniteSolid.{u} R).obj (Stonean.toProfinite.obj S) ⟶ M₀ ↦
        (_root_.Condensed.profiniteSolidification R).app (Stonean.toProfinite.obj S) ≫ f)) :
    CondensedMod.IsSolid R M₀ := by
  rw [_root_.Condensed.SolidStability.isSolid_iff_bijective]
  intro X
  -- Step 1: Present `X` by a `Stonean` cover `S ↠ X` and `S ×_X S` by a `Stonean` cover `T`.
  obtain ⟨S, π, _⟩ :=
    _root_.Condensed.StoneanProfinite.stoneanToProfiniteEffectivePresentation X
  have hπ_surj : Function.Surjective π := (Profinite.epi_iff_surjective π).mp inferInstance
  let PSub : Type u :=
    { p : Stonean.toProfinite.obj S × Stonean.toProfinite.obj S // π p.1 = π p.2 }
  let _ : CompactSpace PSub := isCompact_iff_compactSpace.mp
    (isClosed_eq (π.hom.hom.continuous.comp continuous_fst)
      (π.hom.hom.continuous.comp continuous_snd)).isCompact
  let P : Profinite.{u} := Profinite.of PSub
  obtain ⟨T, ρ, _⟩ :=
    _root_.Condensed.StoneanProfinite.stoneanToProfiniteEffectivePresentation P
  have hρ_surj : Function.Surjective ρ := (Profinite.epi_iff_surjective ρ).mp inferInstance
  have hρcont : Continuous (fun t : T ↦ (ρ t).val) :=
    continuous_subtype_val.comp (ρ.hom.hom.continuous : Continuous (fun t : T ↦ (ρ t : PSub)))
  let p₁ : Stonean.toProfinite.obj T ⟶ Stonean.toProfinite.obj S :=
    CompHausLike.ofHom _ ⟨fun t ↦ (ρ t).val.1, continuous_fst.comp hρcont⟩
  let p₂ : Stonean.toProfinite.obj T ⟶ Stonean.toProfinite.obj S :=
    CompHausLike.ofHom _ ⟨fun t ↦ (ρ t).val.2, continuous_snd.comp hρcont⟩
  have hp : p₁ ≫ π = p₂ ≫ π := by ext t; exact (ρ t).property
  have hT : ∀ s₁ s₂ : Stonean.toProfinite.obj S, π s₁ = π s₂ → ∃ t, p₁ t = s₁ ∧ p₂ t = s₂ :=
    fun s₁ s₂ hEq ↦ by
      obtain ⟨t, ht⟩ := hρ_surj (⟨(s₁, s₂), hEq⟩ : PSub)
      exact ⟨t, congrArg (fun q : PSub ↦ q.val.1) ht, congrArg (fun q : PSub ↦ q.val.2) ht⟩
  -- Step 2: Dualize the profinite Čech splitting `(r, t)` into a split coequalizer `(σ, τ)`
  -- for `R[T]^■ ⇉ R[S]^■ → R[X]^■`.
  obtain ⟨r, t, hr_id, ht_eq⟩ := profinite_cech_splitting π hπ_surj p₁ p₂ hp hT
  let σ := dualizeSolidMap R r
  let τ := dualizeSolidMap R t
  have hσπ : σ ≫ (_root_.Condensed.profiniteSolid.{u} R).map π = 𝟙 _ := by
    rw [← dualizeSolidMap_comap R π, ← dualizeSolidMap_comp, hr_id, dualizeSolidMap_id]
  have hτ_eq : τ ≫ ((_root_.Condensed.profiniteSolid.{u} R).map p₁ -
      (_root_.Condensed.profiniteSolid.{u} R).map p₂) =
      𝟙 _ - (_root_.Condensed.profiniteSolid.{u} R).map π ≫ σ := by
    rw [← dualizeSolidMap_comap R p₁, ← dualizeSolidMap_comap R p₂,
      ← dualizeSolidMap_comap R π, ← dualizeSolidMap_sub, ← dualizeSolidMap_comp, ht_eq,
      dualizeSolidMap_sub, dualizeSolidMap_id, dualizeSolidMap_comp]
  -- Step 3: Show `R[π] : R[S] ⟶ R[X]` is an epimorphism via coherent sheaf separation.
  have hπFree_epi : Epi ((_root_.Condensed.profiniteFree.{u} R).map π) := by
    refine ⟨fun {Z} f₁ f₂ hEq ↦ ?_⟩
    let Xc := profiniteToCompHaus.obj X
    let Sc := profiniteToCompHaus.obj (Stonean.toProfinite.obj S)
    let πc : Sc ⟶ Xc := profiniteToCompHaus.map π
    have hEq' : (_root_.Condensed.free R).map (compHausToCondensed.map πc) ≫ f₁ =
        (_root_.Condensed.free R).map (compHausToCondensed.map πc) ≫ f₂ := hEq
    apply (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Xc Z).injective
    have hsec : Z.obj.map (op πc)
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Xc Z f₁) =
        Z.obj.map (op πc)
          (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Xc Z f₂) := by
      rw [← PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R πc Z f₁,
        ← PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv_comp_left R πc Z f₂]
      exact congrArg
        (PaperLib.Condensed.AbExactness.freeCondensedModAdjunctionHomEquiv R Sc Z) hEq'
    have hfam : EffectiveEpiFamily (fun _ : Unit ↦ Sc) (fun _ ↦ πc) :=
      CompHaus.effectiveEpiFamily_of_jointly_surjective _ _ fun x ↦
        ⟨(), (hπ_surj x).choose, (hπ_surj x).choose_spec⟩
    have hmem : Sieve.ofArrows (fun _ : Unit ↦ Sc) (fun _ ↦ πc) ∈
        coherentTopology CompHaus.{u} Xc :=
      coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
        ⟨Unit, inferInstance, _, _, hfam, fun _ ↦ Sieve.ofArrows_mk _ _ ()⟩
    exact (Presheaf.IsSheaf.isSeparated (J := coherentTopology CompHaus.{u}) Z.property)
      Xc _ hmem _ _ fun Y g ⟨W, h, g₁, hg₁, hcomp⟩ ↦ by
        rcases hg₁ with ⟨u₀⟩; cases u₀
        rw [← hcomp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply]
        exact congrArg (Z.obj.map h.op) hsec
  -- Step 4: Descend uniqueness and existence of lifts from `S` and `T` to `X`.
  constructor
  · intro f₁ f₂ hf
    have hS_eq : (_root_.Condensed.profiniteSolid.{u} R).map π ≫ f₁ =
        (_root_.Condensed.profiniteSolid.{u} R).map π ≫ f₂ := (hS S).injective <| by
      rw [← Category.assoc, ← Category.assoc,
        ← (_root_.Condensed.profiniteSolidification R).naturality π,
        Category.assoc, Category.assoc]
      exact congrArg ((_root_.Condensed.profiniteFree.{u} R).map π ≫ ·) hf
    have hσ := congrArg (σ ≫ ·) hS_eq
    rwa [← Category.assoc, ← Category.assoc, hσπ, Category.id_comp, Category.id_comp] at hσ
  · intro g
    obtain ⟨fS, hfS⟩ := (hS S).surjective ((_root_.Condensed.profiniteFree.{u} R).map π ≫ g)
    dsimp only at hfS
    have hpdiff : ((_root_.Condensed.profiniteSolid.{u} R).map p₁ -
        (_root_.Condensed.profiniteSolid.{u} R).map p₂) ≫ fS = 0 := (hS T).injective <| by
      rw [Limits.comp_zero, Preadditive.sub_comp, Preadditive.comp_sub,
        ← Category.assoc, ← Category.assoc,
        ← (_root_.Condensed.profiniteSolidification R).naturality p₁,
        ← (_root_.Condensed.profiniteSolidification R).naturality p₂,
        Category.assoc, Category.assoc, hfS, ← Category.assoc, ← Category.assoc,
        ← (_root_.Condensed.profiniteFree.{u} R).map_comp,
        ← (_root_.Condensed.profiniteFree.{u} R).map_comp, hp, sub_self]
    have hfacS : (_root_.Condensed.profiniteSolid.{u} R).map π ≫ (σ ≫ fS) = fS := by
      have h0 : (𝟙 _ - (_root_.Condensed.profiniteSolid.{u} R).map π ≫ σ) ≫ fS = 0 := by
        rw [← hτ_eq, Category.assoc, hpdiff, Limits.comp_zero]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc] at h0
      exact (sub_eq_zero.mp h0).symm
    refine ⟨σ ≫ fS, (cancel_epi ((_root_.Condensed.profiniteFree.{u} R).map π)).mp ?_⟩
    rw [← Category.assoc, (_root_.Condensed.profiniteSolidification R).naturality π,
      Category.assoc, hfacS]
    exact hfS

/-- Completeness with respect to `discreteSolidPreAnalyticRing R` is equivalent to solidity
(`CondensedMod.IsSolid R`) across all profinite spaces via `discreteModEquivCondensedModObj R`. -/
theorem isCompleteAnalyticMod_discreteSolid_iff (R : Type (u + 1)) [Ring R]
    (M : CondensedModObj.{u} (discreteToCondensedRingFunctor.{u}.obj (RingCat.of R))) :
    IsCompleteAnalyticMod (discreteSolidPreAnalyticRing R) M ↔
      CondensedMod.IsSolid R ((discreteModEquivCondensedModObj.{u} R).inverse.obj M) := by
  rw [isCompleteAnalyticMod_discreteSolid_iff_stonean]
  refine ⟨isSolid_of_stonean_bijective R _, fun hX S ↦ ?_⟩
  exact ((_root_.Condensed.SolidStability.isSolid_iff_bijective _).mp hX)
    (Stonean.toProfinite.obj S)

end DiscreteSolidBridge

-- Non-degeneracy sanity check on `R = ULift.{1, 0} ℤ` and the discrete solid module `ℤ`.
example :
    let R := ULift.{1, 0} ℤ
    let P := discreteSolidPreAnalyticRing.{0} R
    ∃ M : CondensedModObj.{0} (discreteToCondensedRingFunctor.{0}.obj (RingCat.of R)),
      IsCompleteAnalyticMod P M ∧
        CondensedMod.IsSolid R ((discreteModEquivCondensedModObj.{0} R).inverse.obj M) ∧
        IsIso ((analyticCompletionUnit P).app M) ∧
        Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) := by
  let R := ULift.{1, 0} ℤ
  let eqv := discreteModEquivCondensedModObj.{0} R
  let M₀ : CondensedMod.{0} R :=
    (CondensedMod.LocallyConstant.functor R).obj (ModuleCat.of R R)
  let M := eqv.functor.obj M₀
  have hSolid : CondensedMod.IsSolid R (eqv.inverse.obj M) := by
    have _ : CondensedMod.IsSolid R M₀ :=
      _root_.Condensed.SolidStability.isSolid_discrete_bridge R (ModuleCat.of R R)
    exact @_root_.Condensed.SolidStability.isSolid_of_iso R _ M₀ (eqv.inverse.obj M)
      (eqv.unitIso.app M₀) _
  have hComp : IsCompleteAnalyticMod (discreteSolidPreAnalyticRing R) M :=
    (isCompleteAnalyticMod_discreteSolid_iff R M).mpr hSolid
  have hIso : IsIso ((analyticCompletionUnit (discreteSolidPreAnalyticRing R)).app M) :=
    (isCompleteAnalyticMod_iff_isIso_unit (discreteSolidPreAnalyticRing R) M).mp hComp
  have hNontriv : Nontrivial (M.val.obj ⟨CompHaus.of PUnit.{1}⟩) := by
    let f0 : M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩ → M.val.obj ⟨CompHaus.of PUnit.{1}⟩ := fun x ↦
      discreteModEquivCondensedModObjInverseSectionEquiv R M ⟨CompHaus.of PUnit.{1}⟩
        (((eqv.unitIso.app M₀).hom.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom x)
    have hf0_inj : Function.Injective f0 := fun x y hxy ↦ by
      have h1 := (discreteModEquivCondensedModObjInverseSectionEquiv R M _).injective hxy
      have h2 := congrArg ((eqv.unitIso.app M₀).inv.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom h1
      have hinv (z : M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩) :
          ((eqv.unitIso.app M₀).inv.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom
            (((eqv.unitIso.app M₀).hom.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom z) = z :=
        congrArg (fun (η : M₀ ⟶ M₀) ↦ (η.hom.app ⟨CompHaus.of PUnit.{1}⟩).hom z)
          (eqv.unitIso.hom_inv_id_app M₀)
      rwa [hinv x, hinv y] at h2
    have hNT0 : Nontrivial (M₀.obj.obj ⟨CompHaus.of PUnit.{1}⟩) :=
      ⟨⟨LocallyConstant.const _ (ULift.up (0 : ℤ)),
        LocallyConstant.const _ (ULift.up (1 : ℤ)),
        fun h ↦ zero_ne_one (congrArg (fun f : LocallyConstant (CompHaus.of PUnit.{1}) R ↦
          (f PUnit.unit).down) h)⟩⟩
    exact hf0_inj.nontrivial
  exact ⟨M, hComp, hSolid, hIso, hNontriv⟩

end PaperLib.Condensed.AnalyticRing
