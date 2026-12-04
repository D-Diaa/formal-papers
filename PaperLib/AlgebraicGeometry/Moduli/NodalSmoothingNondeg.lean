/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveAlgebraize
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import PaperLib.AlgebraicGeometry.ProjectiveSpace.TwistingSheaf
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingCohom
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import Mathlib.RingTheory.Flat.Stability

/-!
# Twisting Sheaf Base Change, Non-Degeneracy Transfer, and Generic Curve Invariants

This module establishes non-degeneracy transfer and cohomology invariance for flat projective
deformations over a discrete valuation ring `R`, specializing to algebraized nodal curve smoothings:

1. **DVR primitive scaling and non-degeneracy transfer**
   (`exists_unit_mul_of_isDiscreteValuationRing`, `injective_pullbackSections_twistingOne_dvr`,
   `injective_pullbackSections_twistingOne_genericFiber`): over a DVR `R` with residue/target
   field `k` and fraction field `K`, linear non-degeneracy on the special fiber of a chartwise-flat
   closed subscheme `Proj (R[Z]/J) ↪ ℙʳ_R` covered by a finite set `S` of standard charts transfers
   to the generic fiber `Proj (K[Z]/J_K) ↪ ℙʳ_K`.
2. **Cohomology and Euler-characteristic invariance under scheme isomorphisms**
   (`finrank_cohomology_trivial_eq_of_iso_over`, `eulerCharBelow_pullback_eq_of_iso_over`).
3. **Generic fiber curve invariants and non-degeneracy**
   (`genericFiber_prestable_curve_genus_nondeg`): for an algebraized projective curve deformation
   `𝒳 = Proj (formalHomogIdeal L)` over `R = k⟦t⟧` with smooth 1-dimensional generic fiber
   `𝒳_K = Proj J_K`, `π : 𝒳 ⟶ Spec R` is a `PrestableFamily` and `𝒳_K` is a smooth proper curve
   of genus `g` with DVR codimension-one stalks and a non-degenerate degree-`d` projective embedding
   `projClosedImmersion J_K`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial PowerSeries Module
open HomogeneousLocalization
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.Moduli

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti (specialFiber genericFiber)
open PaperLib.AlgebraicGeometry.ProjectiveSpace
open PaperLib.AlgebraicGeometry.BrillNoetherModuli
open TauCeti.AlgebraicGeometry.BrillNoetherModuli

universe u

section TwistingSheafAndGenericCurve

private lemma iSup_pair_eq_sup {α β : Type*} [DecidableEq α] [CompleteLattice β]
    (a b : α) (f : α → β) :
    (⨆ x ∈ ({a, b} : Finset α), f x) = f a ⊔ f b := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_sup_left
    · rw [Finset.mem_singleton.mp hx']
      exact le_sup_right
  · exact sup_le (le_iSup₂ (f := fun x _ => f x) a (Finset.mem_insert_self a {b}))
      (le_iSup₂ (f := fun x _ => f x) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))

private lemma tmul_one_injective_of_flat_fractionRing {R K B : Type u} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing B] [Algebra R B] [Module.Flat R B] :
    Function.Injective (fun b : B => (1 : K) ⊗ₜ[R] b) := by
  have hinj_alg : Function.Injective (Algebra.linearMap R K) :=
    IsFractionRing.injective R K
  have hinj_rt :
      Function.Injective (LinearMap.rTensor B (Algebra.linearMap R K)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hinj_alg
  have hcomp : (fun b : B => (1 : K) ⊗ₜ[R] b) =
      (LinearMap.rTensor B (Algebra.linearMap R K)) ∘
        (TensorProduct.lid R B).symm := by
    ext b
    simp
  rw [hcomp]
  exact hinj_rt.comp (TensorProduct.lid R B).symm.injective

private lemma projBaseChangeDehomogenizeEquiv_one_tmul {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (ch : Fin (r + 1)) (p : MvPolynomial (Fin r) R) :
    projBaseChangeDehomogenizeEquiv S J ch
        ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize ch)) p) =
      Ideal.Quotient.mk ((baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize ch))
        (MvPolynomial.map (algebraMap R S) p) := by
  change Ideal.quotientEquivAlgOfEq S (baseChangeHomogIdeal_dehomogenize S J ch).symm
      (mvPolyQuotBaseChangeEquiv S (J.toIdeal.map (TauCeti.dehomogenize ch))
        ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk _ p)) = _
  rw [mvPolyQuotBaseChangeEquiv_tmul, one_smul]
  rfl

private lemma map_dehomogenize_comp_eq {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}
    (φ : R →+* S) (ch : Fin (r + 1)) :
    (MvPolynomial.map φ).comp (TauCeti.dehomogenize ch).toRingHom =
      (TauCeti.dehomogenize ch).toRingHom.comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [MvPolynomial.algHom_C]
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.map_X, TauCeti.dehomogenize_X]
    by_cases h : j = ch
    · subst h
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, map_one]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, MvPolynomial.map_X]

private noncomputable def projBaseChangeMap'
    {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    Proj (baseChangeHomogIdeal S J).quotientGrading ⟶ Proj J.quotientGrading :=
  Proj.map (baseChangeQuotientGradedHom S J)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
      (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
      (isBaseChange_baseChangeQuotientGradedHom S J))

private lemma away_eqToHom_mk {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {x y : A} (hxy : x = y) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1)
    (m : ℕ) (a : A) (ha : a ∈ 𝒜 (m • 1)) :
    (eqToHom (congrArg (fun t => CommRingCat.of (Away 𝒜 t)) hxy) :
        CommRingCat.of (Away 𝒜 x) ⟶ CommRingCat.of (Away 𝒜 y))
      (Away.mk 𝒜 hx m a ha) = Away.mk 𝒜 hy m a ha := by
  subst hxy; rfl

private lemma proj_awayι_congr {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {x y : A} (hxy : x = y) (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 1) :
    Spec.map (eqToHom (congrArg (fun a => CommRingCat.of (Away 𝒜 a)) hxy)) ≫
      Proj.awayι 𝒜 x hx Nat.one_pos = Proj.awayι 𝒜 y hy Nat.one_pos := by
  subst hxy; simp

private lemma projBaseChangeMap_preimage_basicOpen
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (j : Fin (r + 1)) :
    projBaseChangeMap' S J ⁻¹ᵁ
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) =
      Proj.basicOpen (baseChangeHomogIdeal S J).quotientGrading
        (Ideal.Quotient.mk (baseChangeHomogIdeal S J).toIdeal (MvPolynomial.X j)) := by
  change Proj.map (baseChangeQuotientGradedHom S J) _ ⁻¹ᵁ
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) = _
  rw [Proj.map_preimage_basicOpen]
  simp only [baseChangeQuotientGradedHom_mk, MvPolynomial.map_X]

private lemma projBaseChangeMap_resLE_comp_chartIsoSpec
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (j : Fin (r + 1)) :
    (projBaseChangeMap' S J).resLE
        (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)))
        (Proj.basicOpen (baseChangeHomogIdeal S J).quotientGrading
          (Ideal.Quotient.mk (baseChangeHomogIdeal S J).toIdeal (MvPolynomial.X j)))
        (projBaseChangeMap_preimage_basicOpen J j).ge ≫
      (projChartIsoSpec J j).hom =
    (projChartIsoSpec (baseChangeHomogIdeal S J) j).hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        ((baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize j))
        (MvPolynomial.map (algebraMap R S))
        (by
          rw [baseChangeHomogIdeal_dehomogenize]
          exact Ideal.le_comap_map))) := by
  let J_S := baseChangeHomogIdeal S J
  let f := baseChangeQuotientGradedHom S J
  let s := Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)
  let s_S := Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.X j)
  have hs := J.mk_X_mem_quotientGrading j
  have hs_S := J_S.mk_X_mem_quotientGrading j
  have hfs_eq : f s = s_S := by
    change baseChangeQuotientGradedHom S J (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) = _
    rw [baseChangeQuotientGradedHom_mk, MvPolynomial.map_X]
  let eqA : CommRingCat.of (Away J_S.quotientGrading (f s)) ⟶
      CommRingCat.of (Away J_S.quotientGrading s_S) :=
    eqToHom (congrArg (fun x => CommRingCat.of (Away J_S.quotientGrading x)) hfs_eq)
  let map_f : Away J.quotientGrading s →+* Away J_S.quotientGrading s_S :=
    eqA.hom.comp (Away.map f s)
  have hring : ∀ z : Away J.quotientGrading s,
      (J_S.awayEquivDehomogenize j) (map_f z) =
        Ideal.quotientMap (J_S.toIdeal.map (TauCeti.dehomogenize j))
          (MvPolynomial.map (algebraMap R S))
          (by rw [baseChangeHomogIdeal_dehomogenize]; exact Ideal.le_comap_map)
          (J.awayEquivDehomogenize j z) := fun z => by
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective J.quotientGrading hs z
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hfa_eq : f (Ideal.Quotient.mk J.toIdeal p) =
        Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.map (algebraMap R S) p) := rfl
    have ha_S : Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.map (algebraMap R S) p) ∈
        J_S.quotientGrading (m • 1) := by
      simpa only [← hfa_eq] using Graded.map_mem f ha
    have hmap1 : Away.map f s (Away.mk J.quotientGrading hs m _ ha) =
        Away.mk J_S.quotientGrading (Graded.map_mem f hs) m
          (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.map (algebraMap R S) p)) ha_S := by
      rw [Away.map_mk f s hs m _ ha]
      rfl
    have hmap2 : map_f (Away.mk J.quotientGrading hs m _ ha) =
        Away.mk J_S.quotientGrading hs_S m
          (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.map (algebraMap R S) p)) ha_S := by
      change eqA (Away.map f s (Away.mk J.quotientGrading hs m _ ha)) = _
      rw [hmap1]
      exact away_eqToHom_mk hfs_eq (Graded.map_mem f hs) hs_S m _ ha_S
    rw [hmap2, J_S.awayEquivDehomogenize_mk j, J.awayEquivDehomogenize_mk j]
    change Ideal.Quotient.mk _ (TauCeti.dehomogenize j (MvPolynomial.map (algebraMap R S) p)) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) (TauCeti.dehomogenize j p))
    have hcomp := RingHom.congr_fun (map_dehomogenize_comp_eq (algebraMap R S) j) p
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at hcomp
    rw [hcomp]
  let away₀ : Spec (.of (Away J.quotientGrading s)) ⟶ Proj J.quotientGrading :=
    Proj.awayι J.quotientGrading s hs Nat.one_pos
  have haway : Proj.awayι J_S.quotientGrading s_S hs_S Nat.one_pos ≫ projBaseChangeMap' S J =
      Spec.map (CommRingCat.ofHom map_f) ≫ away₀ := by
    have hcomp := Proj.awayι_comp_map f
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange J.quotientGrading
        (baseChangeQuotientGradedHom S J) (baseChangeQuotientGradedHom_algebraMap S J)
        (isBaseChange_baseChangeQuotientGradedHom S J)) Nat.one_pos s hs
    have hcong := proj_awayι_congr hfs_eq (Graded.map_mem f hs) hs_S
    have hcomp2 := congrArg (Spec.map eqA ≫ ·) hcomp
    rw [← Category.assoc, hcong] at hcomp2
    change Proj.awayι J_S.quotientGrading s_S hs_S Nat.one_pos ≫ projBaseChangeMap' S J =
        _ at hcomp2
    have heq : Spec.map (CommRingCat.ofHom map_f) =
        Spec.map eqA ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext rfl)
    rw [heq, Category.assoc]
    exact hcomp2
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    ← cancel_mono (Proj.basicOpen J.quotientGrading s).ι, Category.assoc, Category.assoc,
    Scheme.Hom.resLE_comp_ι, ← Category.assoc, projChartIsoSpec_inv_ι, Category.assoc,
    haway, projChartIsoSpec_inv_ι, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ away₀) ?_
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hring))

private lemma open_hom_eq_toSpecΓ {X : Scheme.{u}} (U : X.Opens) (B : CommRingCat.{u})
    (f : (U : Scheme.{u}) ⟶ Spec B) :
    f = U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso B).inv ≫ f.appTop ≫ U.topIso.hom) := by
  let ψ : B ⟶ Γ(X, U) := (Scheme.ΓSpecIso B).inv ≫ f.appTop ≫ U.topIso.hom
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, U.toSpecΓ_appTop]
  rw [← cancel_epi (Scheme.ΓSpecIso B).inv, ← cancel_mono U.topIso.hom]
  have hrhs :
      (Scheme.ΓSpecIso B).inv ≫ ((Spec.map ψ).appTop ≫ (Scheme.ΓSpecIso Γ(X, U)).hom ≫
        U.topIso.inv) ≫ U.topIso.hom = ψ := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  simpa only [Category.assoc] using hrhs.symm

private lemma appLE_eq_of_resLE_comp_specMap
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hpre : g ⁻¹ᵁ U = V)
    {B B' : Type u} [CommRing B] [CommRing B'] (φ : B →+* B')
    (e : (U : Scheme.{u}) ⟶ Spec (.of B)) (e' : (V : Scheme.{u}) ⟶ Spec (.of B'))
    (hsq : g.resLE U V hpre.ge ≫ e = e' ≫ Spec.map (CommRingCat.ofHom φ)) (x : B) :
    g.appLE U V hpre.ge (((Scheme.ΓSpecIso (.of B)).inv ≫ e.appTop ≫ U.topIso.hom) x) =
      ((Scheme.ΓSpecIso (.of B')).inv ≫ e'.appTop ≫ V.topIso.hom) (φ x) := by
  have h := congrArg (fun f => (Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop ≫ V.topIso.hom) hsq
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
  have hresTop : (g.resLE U V hpre.ge).appTop =
      U.topIso.hom ≫ g.appLE U V hpre.ge ≫ V.topIso.inv :=
    Scheme.Hom.resLE_app_top g hpre.ge
  rw [hresTop] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  have hrhs :
      (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B')).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [← Category.assoc _ (Spec.map _).appTop, hrhs, Category.assoc] at h
  have hx := ConcreteCategory.congr_hom h x
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hx ⊢
  exact hx

private lemma app_eq_of_resLE_comp_specMap
    {X Y : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hpre : g ⁻¹ᵁ U = V)
    {B B' : Type u} [CommRing B] [CommRing B'] (φ : B →+* B')
    (e : (U : Scheme.{u}) ⟶ Spec (.of B)) (e' : (V : Scheme.{u}) ⟶ Spec (.of B'))
    (hsq : g.resLE U V hpre.ge ≫ e = e' ≫ Spec.map (CommRingCat.ofHom φ)) (x : B) :
    Y.presheaf.map (eqToHom hpre.symm).op
        (g.app U (((Scheme.ΓSpecIso (.of B)).inv ≫ e.appTop ≫ U.topIso.hom) x)) =
      ((Scheme.ΓSpecIso (.of B')).inv ≫ e'.appTop ≫ V.topIso.hom) (φ x) :=
  appLE_eq_of_resLE_comp_specMap g U V hpre φ e e' hsq x

private lemma projChartRingEquiv_eq_comp
    {A : Type u} [CommRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (j : Fin (r + 1))
    (x : MvPolynomial (Fin r) A ⧸ J.toIdeal.map (TauCeti.dehomogenize j)) :
    projChartRingEquiv J j x =
      ((Scheme.ΓSpecIso (.of _)).inv ≫ (projChartIsoSpec J j).hom.appTop ≫
        (Proj.basicOpen J.quotientGrading
          (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))).topIso.hom) x :=
  rfl

private lemma projBaseChangeMap_app_projChartRingEquiv
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (j : Fin (r + 1)) (p : MvPolynomial (Fin r) R) :
    (Proj (baseChangeHomogIdeal S J).quotientGrading).presheaf.map
        (eqToHom (projBaseChangeMap_preimage_basicOpen J j).symm).op
        ((projBaseChangeMap' S J).app
          (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)))
          (projChartRingEquiv J j (Ideal.Quotient.mk _ p))) =
      projChartRingEquiv (baseChangeHomogIdeal S J) j
        (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap R S) p)) := by
  rw [projChartRingEquiv_eq_comp J j, projChartRingEquiv_eq_comp (baseChangeHomogIdeal S J) j]
  exact app_eq_of_resLE_comp_specMap (projBaseChangeMap' S J) _ _
    (projBaseChangeMap_preimage_basicOpen J j) _ (projChartIsoSpec J j).hom
    (projChartIsoSpec (baseChangeHomogIdeal S J) j).hom
    (projBaseChangeMap_resLE_comp_chartIsoSpec J j) (Ideal.Quotient.mk _ p)

private lemma map_pullbackSectionsLE_top {X Y : Scheme.{u}} (f : Y ⟶ X)
    (K : InvertibleSheaf X) {U : X.Opens} {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ U) (w : Γ(K.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj K).obj.presheaf.map W.leTop.op
        (InvertibleSheaf.pullbackGlobalSection f K w) =
      f.pullbackSectionsLE K.obj U W hW (K.obj.presheaf.map U.leTop.op w) := by
  rw [InvertibleSheaf.pullbackGlobalSection_def,
    Scheme.Hom.pullbackSectionsLE_map f K.obj ⊤ W (le_top.trans f.preimage_top.ge) U.leTop hW w]
  change ((Scheme.Modules.pullback f).obj K.obj).presheaf.map W.leTop.op
      (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge w) = _
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  congr 2

private lemma sectionRatio_pullbackGlobalSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    (K : InvertibleSheaf X) (u v : Γ(K.obj, ⊤)) {U : X.Opens} {W : Y.Opens}
    (hU : U ≤ K.obj.nonvanishingLocus u) (hW : W ≤ f ⁻¹ᵁ U)
    (hW' : W ≤ ((InvertibleSheaf.pullback f).obj K).obj.nonvanishingLocus
      (InvertibleSheaf.pullbackGlobalSection f K u)) :
    ((InvertibleSheaf.pullback f).obj K).sectionRatio
        (InvertibleSheaf.pullbackGlobalSection f K u)
        (InvertibleSheaf.pullbackGlobalSection f K v) hW' =
      f.appLE U W hW (K.sectionRatio u v hU) := by
  refine (InvertibleSheaf.eq_sectionRatio_of_smul_eq ((InvertibleSheaf.pullback f).obj K) _ _ hW'
    ?_).symm
  rw [map_pullbackSectionsLE_top f K hW u, map_pullbackSectionsLE_top f K hW v]
  have hsmul : f.appLE U W hW (K.sectionRatio u v hU) •
      f.pullbackSectionsLE K.obj U W hW (K.obj.presheaf.map U.leTop.op u) =
      f.pullbackSectionsLE K.obj U W hW (K.obj.presheaf.map U.leTop.op v) := by
    rw [← (f.pullbackSectionsLE K.obj U W hW).map_smulₛₗ, InvertibleSheaf.sectionRatio_smul]
  exact hsmul

private lemma presheaf_map_eqToHom_comp_apply {X : Scheme.{u}} {U₁ U₂ U₃ : X.Opens}
    (h₁ : U₁ = U₂) (h₂ : U₂ = U₃) (x : Γ(X, U₃)) :
    X.presheaf.map (eqToHom h₁).op (X.presheaf.map (eqToHom h₂).op x) =
      X.presheaf.map (eqToHom (h₁.trans h₂)).op x := by
  subst h₁ h₂; simp

private lemma presheaf_map_homOfLE_eq_eqToHom {X : Scheme.{u}} {U₁ U₂ : X.Opens}
    (h : U₁ = U₂) (x : Γ(X, U₁)) :
    X.presheaf.map (homOfLE h.ge).op x = X.presheaf.map (eqToHom h.symm).op x := by
  subst h; simp

private lemma baseRingToStructurePresheaf_res {S : Type u} [CommRing S]
    {X : Scheme.{u}} [X.Over (Spec (.of S))] {U V : X.Opens} (h : V ≤ U) (c : S) :
    X.presheaf.map (homOfLE h).op ((X.baseRingToStructurePresheaf S).app (op U) c) =
      (X.baseRingToStructurePresheaf S).app (op V) c := by
  rw [← ConcreteCategory.comp_apply, ← (X.baseRingToStructurePresheaf S).naturality]
  rfl

private lemma baseRingToStructurePresheaf_eqToHom {S : Type u} [CommRing S]
    {X : Scheme.{u}} [X.Over (Spec (.of S))] {U V : X.Opens} (h : V = U) (c : S) :
    X.presheaf.map (eqToHom h).op ((X.baseRingToStructurePresheaf S).app (op U) c) =
      (X.baseRingToStructurePresheaf S).app (op V) c := by
  subst h; simp

private lemma baseRingToStructurePresheaf_of_resLE_comp_chartIsoSpec
    {A : Type u} [CommRing A] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (f : X ⟶ projectiveSpace A r) [f.IsOver (Spec (.of A))] (j : Fin (r + 1))
    (U : X.Opens) (hpre_f : f ⁻¹ᵁ projectiveSpaceBasicOpen A r j = U)
    {B : Type u} [CommRing B] (φ : MvPolynomial (Fin r) A →+* B)
    (e : (U : Scheme.{u}) ⟶ Spec (.of B))
    (hres : f.resLE (projectiveSpaceBasicOpen A r j) U hpre_f.ge ≫
      (projectiveSpaceChartIsoSpec A r j).hom = e ≫ Spec.map (CommRingCat.ofHom φ))
    (c : A) :
    (X.baseRingToStructurePresheaf A).app (op U) c =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ e.appTop ≫ U.topIso.hom) (φ (MvPolynomial.C c)) := by
  let Sf := (projectiveSpaceUniversalFamily A r).pullback f
  let V := projectiveSpaceBasicOpen A r j
  have hpre_s : Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) = U := by
    have h := Sf.lineBundle.toProjectiveSpace_preimage_basicOpen (R := A)
      Sf.sections Sf.isGeneratingSectionFamily j
    rw [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := A) (n := r) f,
      hpre_f] at h
    exact h.symm
  have hchart := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring f j (MvPolynomial.C c)
  have hC := InvertibleSheaf.projectiveSpaceChartHom_C (R := A) Sf.lineBundle Sf.sections j c
  rw [hC] at hchart
  have h2 := congrArg (X.presheaf.map (eqToHom hpre_s.symm).op) hchart
  rw [baseRingToStructurePresheaf_eqToHom hpre_s.symm c, presheaf_map_eqToHom_comp_apply] at h2
  rw [h2]
  have happ := app_eq_of_resLE_comp_specMap f V U hpre_f φ
    (projectiveSpaceChartIsoSpec A r j).hom e hres (MvPolynomial.C c)
  have hcomp :
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
          (projectiveSpaceChartIsoSpec A r j).hom.appTop ≫ V.topIso.hom) (MvPolynomial.C c) =
        projSpaceChartRingEquiv A r j (MvPolynomial.C c) := rfl
  rwa [hcomp] at happ

private lemma sectionRatio_of_resLE_comp_chartIsoSpec
    {A : Type u} [CommRing A] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (f : X ⟶ projectiveSpace A r) [f.IsOver (Spec (.of A))] (j : Fin (r + 1))
    (U : X.Opens)
    (hpre_s :
      let Sf := (projectiveSpaceUniversalFamily A r).pullback f
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j) = U)
    (hpre_f : f ⁻¹ᵁ projectiveSpaceBasicOpen A r j = U)
    {B : Type u} [CommRing B] (φ : MvPolynomial (Fin r) A →+* B)
    (e : (U : Scheme.{u}) ⟶ Spec (.of B))
    (hres : f.resLE (projectiveSpaceBasicOpen A r j) U hpre_f.ge ≫
      (projectiveSpaceChartIsoSpec A r j).hom = e ≫ Spec.map (CommRingCat.ofHom φ))
    (l : Fin r) :
    let Sf := (projectiveSpaceUniversalFamily A r).pullback f
    Sf.lineBundle.sectionRatio (Sf.sections j) (Sf.sections (j.succAbove l)) hpre_s.ge =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ e.appTop ≫ U.topIso.hom) (φ (MvPolynomial.X l)) := by
  intro Sf
  let V := projectiveSpaceBasicOpen A r j
  have hchart := projectiveSpaceChartHom_eq_app_projSpaceChartRingEquiv_ring f j (MvPolynomial.X l)
  rw [InvertibleSheaf.projectiveSpaceChartHom_X] at hchart
  have h2 := congrArg (X.presheaf.map (eqToHom hpre_s.symm).op) hchart
  rw [← presheaf_map_homOfLE_eq_eqToHom hpre_s, InvertibleSheaf.sectionRatio_res,
    presheaf_map_eqToHom_comp_apply] at h2
  rw [h2]
  have happ := app_eq_of_resLE_comp_specMap f V U hpre_f φ
    (projectiveSpaceChartIsoSpec A r j).hom e hres (MvPolynomial.X l)
  have hcomp :
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) A))).inv ≫
          (projectiveSpaceChartIsoSpec A r j).hom.appTop ≫ V.topIso.hom) (MvPolynomial.X l) =
        projSpaceChartRingEquiv A r j (MvPolynomial.X l) := rfl
  rwa [hcomp] at happ

private lemma homOfLE_toSpecΓ {X : Scheme.{u}} {U₁ U₂ : X.Opens} (h : U₁ = U₂) :
    X.homOfLE h.ge ≫ U₁.toSpecΓ =
      U₂.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE h.ge).op) := by
  subst h; simp

private lemma chart_eq_of_toProjectiveSpace_comp
    {S : Type u} [CommRing S] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of S))]
    (L' : InvertibleSheaf X) (s' : Fin (r + 1) → Γ(L'.obj, ⊤))
    (hs' : L'.IsGeneratingSectionFamily s')
    (f₂ : X ⟶ projectiveSpace S r) [f₂.IsOver (Spec (.of S))] (j : Fin (r + 1))
    (U_S : X.Opens) (hpre_S : L'.obj.nonvanishingLocus (s' j) = U_S)
    (hpre₂ : f₂ ⁻¹ᵁ projectiveSpaceBasicOpen S r j = U_S)
    {B : Type u} [CommRing B] (φ : MvPolynomial (Fin r) S →+* B)
    (e_S : (U_S : Scheme.{u}) ⟶ Spec (.of B))
    (hres₂ : f₂.resLE (projectiveSpaceBasicOpen S r j) U_S hpre₂.ge ≫
      (projectiveSpaceChartIsoSpec S r j).hom = e_S ≫ Spec.map (CommRingCat.ofHom φ))
    (hX : ∀ l : Fin r,
      L'.sectionRatio (s' j) (s' (j.succAbove l)) hpre_S.ge =
        ((Scheme.ΓSpecIso (.of B)).inv ≫ e_S.appTop ≫ U_S.topIso.hom) (φ (MvPolynomial.X l))) :
    U_S.ι ≫ L'.toProjectiveSpace S s' hs' = U_S.ι ≫ f₂ := by
  let V_S := projectiveSpaceBasicOpen S r j
  let f₁ := L'.toProjectiveSpace S s' hs'
  have hpre₁ : f₁ ⁻¹ᵁ V_S = L'.obj.nonvanishingLocus (s' j) :=
    L'.toProjectiveSpace_preimage_basicOpen s' hs' j
  have hres₁ : U_S.ι ≫ f₁ =
      X.homOfLE hpre_S.ge ≫ f₁.resLE V_S (L'.obj.nonvanishingLocus (s' j)) hpre₁.ge ≫ V_S.ι := by
    rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hres₂' : U_S.ι ≫ f₂ = f₂.resLE V_S U_S hpre₂.ge ≫ V_S.ι := by
    rw [Scheme.Hom.resLE_comp_ι]
  change U_S.ι ≫ f₁ = U_S.ι ≫ f₂
  rw [hres₁, hres₂', ← Category.assoc]
  refine congrArg (· ≫ V_S.ι) ?_
  dsimp only [f₁, V_S]
  rw [← cancel_mono (projectiveSpaceChartIsoSpec S r j).hom, Category.assoc,
    L'.resLE_toProjectiveSpace_comp_chartIsoSpec (R := S) s' hs' j, hres₂,
    open_hom_eq_toSpecΓ U_S (.of B) e_S, Category.assoc, ← Spec.map_comp,
    ← Category.assoc, homOfLE_toSpecΓ hpre_S, Category.assoc, ← Spec.map_comp]
  refine congrArg (fun ψ => U_S.toSpecΓ ≫ Spec.map ψ) (CommRingCat.hom_ext ?_)
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      InvertibleSheaf.projectiveSpaceChartHom_C, baseRingToStructurePresheaf_res]
    exact baseRingToStructurePresheaf_of_resLE_comp_chartIsoSpec f₂ j U_S hpre₂ φ e_S hres₂ c
  · intro l
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      InvertibleSheaf.projectiveSpaceChartHom_X, InvertibleSheaf.sectionRatio_res]
    exact hX l

private def projTwistingOnePullbackBaseChangeIso
    {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R)) :
    (Scheme.Modules.pullback (projBaseChangeMap' S J)).obj
        (((InvertibleSheaf.pullback (projClosedImmersion J)).obj
          (projectiveSpaceTwistingOne R r)).obj) ≅
      ((InvertibleSheaf.pullback (projClosedImmersion (baseChangeHomogIdeal S J))).obj
        (projectiveSpaceTwistingOne S r)).obj := by
  let J_S := baseChangeHomogIdeal S J
  let g_S := projBaseChangeMap' S J
  let Sf_J := (projectiveSpaceUniversalFamily R r).pullback (projClosedImmersion J)
  let L_J := Sf_J.lineBundle
  let L' : InvertibleSheaf (Proj J_S.quotientGrading) := (InvertibleSheaf.pullback g_S).obj L_J
  let s' : Fin (r + 1) → Γ(L'.obj, ⊤) := fun j =>
    InvertibleSheaf.pullbackGlobalSection g_S L_J (Sf_J.sections j)
  have hs' : L'.IsGeneratingSectionFamily s' := Sf_J.isGeneratingSectionFamily.pullback g_S
  have hpre_J : ∀ j : Fin (r + 1),
      L_J.obj.nonvanishingLocus (Sf_J.sections j) =
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) := by
    intro j
    have h1 := L_J.toProjectiveSpace_preimage_basicOpen (R := R)
      Sf_J.sections Sf_J.isGeneratingSectionFamily j
    rw [InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := R) (n := r)
        (projClosedImmersion J), projClosedImmersion_preimage_basicOpen J j] at h1
    exact h1.symm
  have hpre_S : ∀ j : Fin (r + 1),
      L'.obj.nonvanishingLocus (s' j) =
        Proj.basicOpen J_S.quotientGrading (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.X j)) := by
    intro j
    dsimp only [s', L']
    rw [InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection, hpre_J j,
      projBaseChangeMap_preimage_basicOpen J j]
  have htoP : L'.toProjectiveSpace S s' hs' = projClosedImmersion J_S := by
    let cov := (Proj J_S.quotientGrading).openCoverOfIsOpenCover
      (fun j : Fin (r + 1) =>
        Proj.basicOpen J_S.quotientGrading (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.X j)))
      (IsOpenCover.mk J_S.iSup_basicOpen_eq_top)
    apply cov.hom_ext
    intro (j : Fin (r + 1))
    change (Proj.basicOpen J_S.quotientGrading
        (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.X j))).ι ≫
        L'.toProjectiveSpace S s' hs' =
      (Proj.basicOpen J_S.quotientGrading
        (Ideal.Quotient.mk J_S.toIdeal (MvPolynomial.X j))).ι ≫ projClosedImmersion J_S
    refine chart_eq_of_toProjectiveSpace_comp L' s' hs' (projClosedImmersion J_S) j _
      (hpre_S j) (projClosedImmersion_preimage_basicOpen J_S j)
      (Ideal.Quotient.mk (J_S.toIdeal.map (TauCeti.dehomogenize j)))
      (projChartIsoSpec J_S j).hom (projClosedImmersion_resLE_comp_chartIsoSpec J_S j)
      fun l => ?_
    rw [sectionRatio_pullbackGlobalSection g_S L_J (Sf_J.sections j)
      (Sf_J.sections (j.succAbove l)) (hpre_J j).ge
      (projBaseChangeMap_preimage_basicOpen J j).ge (hpre_S j).ge]
    rw [sectionRatio_of_resLE_comp_chartIsoSpec (projClosedImmersion J) j _ (hpre_J j)
      (projClosedImmersion_preimage_basicOpen J j)
      (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)))
      (projChartIsoSpec J j).hom (projClosedImmersion_resLE_comp_chartIsoSpec J j) l]
    have happ := appLE_eq_of_resLE_comp_specMap (projBaseChangeMap' S J) _ _
      (projBaseChangeMap_preimage_basicOpen J j)
      (Ideal.quotientMap ((baseChangeHomogIdeal S J).toIdeal.map (TauCeti.dehomogenize j))
        (MvPolynomial.map (algebraMap R S))
        (by rw [baseChangeHomogIdeal_dehomogenize]; exact Ideal.le_comap_map))
      (projChartIsoSpec J j).hom (projChartIsoSpec (baseChangeHomogIdeal S J) j).hom
      (projBaseChangeMap_resLE_comp_chartIsoSpec J j)
      (Ideal.Quotient.mk (J.toIdeal.map (TauCeti.dehomogenize j)) (MvPolynomial.X l))
    simpa only [Ideal.quotientMap_mk, MvPolynomial.map_X] using happ
  let φ := L'.pullbackTwistingIsoOfToProjectiveSpace S s' hs'
  have hL'_eq : (Scheme.Modules.pullback g_S).obj
      (((InvertibleSheaf.pullback (projClosedImmersion J)).obj
        (projectiveSpaceTwistingOne R r)).obj) = L'.obj := rfl
  let ψ : ((InvertibleSheaf.pullback (L'.toProjectiveSpace S s' hs')).obj
      (projectiveSpaceTwistingOne S r)).obj ≅ L'.obj :=
    { hom := φ.hom.hom
      inv := φ.inv.hom
      hom_inv_id := congrArg (fun f => f.hom) φ.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom) φ.inv_hom_id }
  refine eqToIso hL'_eq ≪≫ ψ.symm ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj (L'.toProjectiveSpace S s' hs')
      (projectiveSpaceTwistingOne S r)) ≪≫
    (Scheme.Modules.pullbackCongr htoP).app _ ≪≫
    (eqToIso (InvertibleSheaf.pullback_obj_obj (projClosedImmersion J_S)
      (projectiveSpaceTwistingOne S r))).symm

private lemma map_dehomogenize_linearComb {R S : Type u} [CommRing R] [CommRing S] {r : ℕ}
    (φ : R →+* S) (ch : Fin (r + 1)) (a : Fin (r + 1) → R) :
    MvPolynomial.map φ
        (TauCeti.dehomogenize ch (∑ j : Fin (r + 1), MvPolynomial.C (a j) * MvPolynomial.X j)) =
      TauCeti.dehomogenize ch
        (∑ j : Fin (r + 1), MvPolynomial.C (φ (a j)) * MvPolynomial.X j) := by
  have h := RingHom.congr_fun (map_dehomogenize_comp_eq φ ch)
    (∑ j : Fin (r + 1), MvPolynomial.C (a j) * MvPolynomial.X j)
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] using h

/-- Over any discrete valuation ring `R` with fraction field `K`, any nonzero finite family
`c : ι → K` scales by some `lamK : K` into an `R`-valued family `a : ι → R` having at least one
unit coordinate `a j₀`. -/
theorem exists_unit_mul_of_isDiscreteValuationRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {ι : Type*} [Finite ι] (c : ι → K) (hc_ne : c ≠ 0) :
    ∃ (a : ι → R) (lamK : K) (j₀ : ι),
      IsUnit (a j₀) ∧ ∀ j : ι, algebraMap R K (a j) = lamK * c j := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hex_den : ∀ j : ι, ∃ (p : R) (q : nonZeroDivisors R),
      c j = IsLocalization.mk' K p q := fun j =>
    let ⟨⟨p, q⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (c j)
    ⟨p, q, h.symm⟩
  choose p q hpq using hex_den
  let Q : nonZeroDivisors R := ∏ j : ι, q j
  have hQc : ∀ j : ι,
      ∃ a_j : R, algebraMap R K a_j = algebraMap R K (Q : R) * c j := by
    intro j
    have hdvd : (q j : R) ∣ (Q : R) := by
      change (q j : R) ∣ ((nonZeroDivisors R).subtype (∏ l : ι, q l))
      rw [map_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m * p j, ?_⟩
    have hmul : algebraMap R K (q j : R) * IsLocalization.mk' K (p j) (q j) =
        algebraMap R K (p j) :=
      IsLocalization.mk'_spec' K (p j) (q j)
    rw [hpq j, hm, map_mul, map_mul, mul_comm (algebraMap R K (q j : R)), mul_assoc, hmul]
  choose a₀ ha₀ using hQc
  have ha₀_ne : ∃ j, a₀ j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc_ne
    refine ⟨j, fun h0 => hj ?_⟩
    have hQ0 : algebraMap R K (Q : R) ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero Q.2
        (FaithfulSMul.algebraMap_injective R K (h.trans (map_zero _).symm))
    have hmul0 : algebraMap R K (Q : R) * c j = 0 := by rw [← ha₀ j, h0, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hQ0
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hex_pow : ∀ j, a₀ j ≠ 0 → ∃ (n : ℕ) (u : Rˣ), a₀ j = (u : R) * ϖ ^ n :=
    fun j hj => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hj hϖ_irr
  let val (j : ι) : ℕ :=
    if h : a₀ j ≠ 0 then (hex_pow j h).choose else 0
  have hval_spec : ∀ j (h : a₀ j ≠ 0), ∃ u : Rˣ, a₀ j = (u : R) * ϖ ^ val j :=
    fun j h => by
      dsimp only [val]
      split_ifs
      exact (hex_pow j h).choose_spec
  let S_nz : Finset ι := Finset.univ.filter fun j => a₀ j ≠ 0
  have hSnz_ne : S_nz.Nonempty := by
    obtain ⟨j, hj⟩ := ha₀_ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S_nz.exists_min_image val hSnz_ne
  let m : ℕ := val j₀
  have hdvd_m : ∀ j : ι, ϖ ^ m ∣ a₀ j := by
    intro j
    by_cases hj : a₀ j = 0
    · rw [hj]; exact dvd_zero _
    · obtain ⟨u, hu⟩ := hval_spec j hj
      have hle : m ≤ val j := hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      rw [hu, ← Nat.sub_add_cancel hle, pow_add]
      exact ⟨(u : R) * ϖ ^ (val j - m), by ring⟩
  choose a ha using hdvd_m
  have ha_unit : IsUnit (a j₀) := by
    have hj₀_ne : a₀ j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    obtain ⟨u, hu⟩ := hval_spec j₀ hj₀_ne
    have hϖm_ne : ϖ ^ m ≠ 0 := pow_ne_zero m hϖ_irr.ne_zero
    have heq : ϖ ^ m * a j₀ = ϖ ^ m * (u : R) := by
      rw [← ha j₀, hu, mul_comm]
    rw [mul_left_cancel₀ hϖm_ne heq]
    exact u.isUnit
  have hϖm_neK : algebraMap R K (ϖ ^ m) ≠ 0 := fun h =>
    pow_ne_zero m hϖ_irr.ne_zero
      (FaithfulSMul.algebraMap_injective R K (h.trans (map_zero _).symm))
  let lamK : K := algebraMap R K (Q : R) * (algebraMap R K (ϖ ^ m))⁻¹
  refine ⟨a, lamK, j₀, ha_unit, fun j => ?_⟩
  have h1 := ha₀ j
  rw [ha j, map_mul] at h1
  dsimp only [lamK]
  rw [mul_assoc, mul_left_comm, ← h1, ← mul_assoc, inv_mul_cancel₀ hϖm_neK, one_mul]

/-- Over a DVR `R` with field `k` over `R` and fraction field `K`, if `Proj (R[Z]/J)` is
chartwise `R`-flat on a finite standard-chart cover `S` and `Proj (k[Z]/J₀) ↪ ℙʳ_k` is linearly
non-degenerate, then `Proj (K[Z]/J_K) ↪ ℙʳ_K` is also linearly non-degenerate. -/
theorem injective_pullbackSections_twistingOne_dvr
    {R k K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] [Algebra R k] [Field K] [Algebra R K] [IsFractionRing R K]
    {r : ℕ} [NeZero r]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (S : Finset (Fin (r + 1)))
    (hflat : ∀ ch ∈ S,
      Module.Flat R
        (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize ch)))
    (hcov_K :
      let J_K := baseChangeHomogIdeal K J
      ⨆ ch ∈ S, Proj.basicOpen J_K.quotientGrading
        (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X ch)) = ⊤)
    (hcov₀ :
      let J₀ := baseChangeHomogIdeal k J
      ⨆ ch ∈ S, Proj.basicOpen J₀.quotientGrading
        (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X ch)) = ⊤)
    (hinj₀ :
      let J₀ := baseChangeHomogIdeal k J
      Function.Injective
        ((projClosedImmersion J₀).pullbackSectionsLE
          (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl)) :
    let J_K := baseChangeHomogIdeal K J
    Function.Injective
      ((projClosedImmersion J_K).pullbackSectionsLE
        (projectiveSpaceTwistingOne K r).obj ⊤ ⊤ le_rfl) := by
  intro J_K
  let J₀ := baseChangeHomogIdeal k J
  let _ : Module K Γ((projectiveSpaceTwistingOne K r).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule K (projectiveSpace K r) _
  let _ : Module k Γ((projectiveSpaceTwistingOne k r).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule k (projectiveSpace k r) _
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  obtain ⟨c, hc_eq, _⟩ := existsUnique_coords_projectiveSpaceTwistingOne s
  dsimp only at hc_eq
  subst hc_eq
  suffices hc0 : c = 0 by simp [hc0]
  by_contra hc_ne
  obtain ⟨a, lamK, j₀, ha_unit, ha_eq_lamc⟩ :=
    exists_unit_mul_of_isDiscreteValuationRing (R := R) (K := K) c hc_ne
  have hmem_K := (pullbackSectionsLE_linearComb_eq_zero_iff_of_cover J_K S hcov_K c).mp hs
  have hmem_R : ∀ ch ∈ S,
      TauCeti.dehomogenize ch (∑ j : Fin (r + 1), MvPolynomial.C (a j) * MvPolynomial.X j) ∈
        J.toIdeal.map (TauCeti.dehomogenize ch) := by
    intro ch hchS
    have hchK := hmem_K ch hchS
    let I_ch := J.toIdeal.map (TauCeti.dehomogenize ch)
    let I_Kch := J_K.toIdeal.map (TauCeti.dehomogenize ch)
    let B := MvPolynomial (Fin r) R ⧸ I_ch
    let B_K := MvPolynomial (Fin r) K ⧸ I_Kch
    have _ : Module.Flat R B := hflat ch hchS
    let eBK : (K ⊗[R] B) ≃ₐ[K] B_K := projBaseChangeDehomogenizeEquiv K J ch
    let pR : MvPolynomial (Fin r) R :=
      TauCeti.dehomogenize ch (∑ j : Fin (r + 1), MvPolynomial.C (a j) * MvPolynomial.X j)
    let pK : MvPolynomial (Fin r) K :=
      TauCeti.dehomogenize ch (∑ j : Fin (r + 1), MvPolynomial.C (c j) * MvPolynomial.X j)
    have hmap_pR : MvPolynomial.map (algebraMap R K) pR = MvPolynomial.C lamK * pK := by
      dsimp only [pR, pK]
      rw [map_dehomogenize_linearComb (algebraMap R K) ch a]
      have hlin : (∑ j : Fin (r + 1), MvPolynomial.C (algebraMap R K (a j)) * MvPolynomial.X j) =
          MvPolynomial.C lamK * (∑ j : Fin (r + 1), MvPolynomial.C (c j) * MvPolynomial.X j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha_eq_lamc j, map_mul, mul_assoc]
      rw [hlin, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
    have htmul0 : (1 : K) ⊗ₜ[R] Ideal.Quotient.mk I_ch pR = (0 : K ⊗[R] B) := by
      apply eBK.injective
      rw [map_zero]
      change projBaseChangeDehomogenizeEquiv K J ch (1 ⊗ₜ[R] Ideal.Quotient.mk I_ch pR) = 0
      rw [projBaseChangeDehomogenizeEquiv_one_tmul, hmap_pR, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ hchK
    have hmk0 : Ideal.Quotient.mk I_ch pR = 0 :=
      tmul_one_injective_of_flat_fractionRing (htmul0.trans (TensorProduct.tmul_zero _ _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  let a_k : Fin (r + 1) → k := fun j => algebraMap R k (a j)
  have hmem_k : ∀ ch ∈ S,
      TauCeti.dehomogenize ch (∑ j : Fin (r + 1), MvPolynomial.C (a_k j) * MvPolynomial.X j) ∈
        J₀.toIdeal.map (TauCeti.dehomogenize ch) := by
    intro ch hchS
    have hmap_ch : (J.toIdeal.map (TauCeti.dehomogenize ch)).map
        (MvPolynomial.map (algebraMap R k)) =
        J₀.toIdeal.map (TauCeti.dehomogenize ch) :=
      (baseChangeHomogIdeal_dehomogenize k J ch).symm
    rw [← hmap_ch, ← map_dehomogenize_linearComb (algebraMap R k) ch a]
    exact Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap R k)) (hmem_R ch hchS)
  let s_k : Γ((projectiveSpaceTwistingOne k r).obj, ⊤) :=
    ∑ j : Fin (r + 1), a_k j • projectiveSpaceCoordSection k r j
  have hs0_proj : (projClosedImmersion J₀).pullbackSectionsLE
      (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl s_k = 0 :=
    (pullbackSectionsLE_linearComb_eq_zero_iff_of_cover J₀ S hcov₀ a_k).mpr hmem_k
  have hsk_zero : s_k = 0 := hinj₀ (hs0_proj.trans (map_zero _).symm)
  obtain ⟨_, _, hc_uniq⟩ := existsUnique_coords_projectiveSpaceTwistingOne s_k
  have hak_eq_0 : a_k = 0 :=
    (hc_uniq a_k rfl).trans (hc_uniq 0 (by dsimp only; rw [hsk_zero]; simp)).symm
  exact (ha_unit.map (algebraMap R k)).ne_zero (congrFun hak_eq_0 j₀)

/-- **Non-degeneracy transfers to the generic fiber** `Proj (baseChangeHomogIdeal K J) ↪ ℙʳ_K`. -/
theorem injective_pullbackSections_twistingOne_genericFiber
    {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (hinj₀ : Function.Injective
      (i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl))
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    let R := PowerSeries k
    let K := FractionRing R
    let J_K := baseChangeHomogIdeal K (formalHomogIdeal L)
    Function.Injective
      ((projClosedImmersion J_K).pullbackSectionsLE
        (projectiveSpaceTwistingOne K r).obj ⊤ ⊤ le_rfl) := by
  have hcov_K := (formalCurveAlgebraization i hcov L).2.2.2.2.2.2.2.2
  have hker_eq := specialFiber_projClosedImmersion_ker_eq i hcov L
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k (formalHomogIdeal L)
  let lift_hom : Proj J₀.quotientGrading ⟶ X :=
    IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
  have _ : IsIso lift_hom := IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
  let e_proj : Proj J₀.quotientGrading ≅ X := asIso lift_hom
  have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
    IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
  have hcov_S :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ⨆ a ∈ ({0, 1} : Finset (Fin (r + 1))),
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a) = ⊤ := by
    dsimp only
    rw [iSup_pair_eq_sup]
    exact hcov
  have hcov_K_S :
      let J_K := baseChangeHomogIdeal (FractionRing (PowerSeries k)) (formalHomogIdeal L)
      ⨆ a ∈ ({0, 1} : Finset (Fin (r + 1))), Proj.basicOpen J_K.quotientGrading
        (Ideal.Quotient.mk J_K.toIdeal (MvPolynomial.X a)) = ⊤ := by
    dsimp only
    rw [iSup_pair_eq_sup]
    exact hcov_K
  exact injective_pullbackSections_twistingOne_dvr (R := PowerSeries k) (k := k)
    (K := FractionRing (PowerSeries k)) (formalHomogIdeal L) {0, 1}
    (fun ch _ => moduleFlat_dehomogenize_formalHomogIdeal L ch) hcov_K_S
    (iSup_basicOpen_of_iso_projClosedImmersion i J₀ e_proj he_proj_i {0, 1} hcov_S)
    (injective_pullbackSectionsLE_of_iso_comp e_proj i (projClosedImmersion J₀) he_proj_i _ hinj₀)

private lemma genericFiber_nonempty_of_specialFiber
    {R k K : Type u} [CommRing R] [Field k] [Algebra R k]
    [Field K] [Algebra R K] [IsFractionRing R K] {r : ℕ}
    {X : Scheme.{u}} [Nonempty X]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (S : Finset (Fin (r + 1)))
    (hflat_ch : ∀ ch ∈ S,
      Module.Flat R (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize ch)))
    (e_proj : Proj (baseChangeHomogIdeal k J).quotientGrading ≅ X)
    (hcov₀ :
      let J₀ := baseChangeHomogIdeal k J
      ⨆ ch ∈ S, Proj.basicOpen J₀.quotientGrading
        (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X ch)) = ⊤) :
    Nonempty (Proj (baseChangeHomogIdeal K J).quotientGrading) := by
  let J₀ := baseChangeHomogIdeal k J
  let J_K := baseChangeHomogIdeal K J
  let 𝒳₀ := Proj J₀.quotientGrading
  let 𝒳_K := Proj J_K.quotientGrading
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let x₀' : 𝒳₀ := e_proj.inv x₀
  have hcov₀_mem : x₀' ∈ ⨆ ch ∈ S,
      Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X ch)) := by
    rw [hcov₀]; trivial
  simp only [Opens.mem_iSup] at hcov₀_mem
  obtain ⟨ch, hchS, hxch⟩ := hcov₀_mem
  let B_ch := MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize ch)
  let B₀_ch := MvPolynomial (Fin r) k ⧸ J₀.toIdeal.map (TauCeti.dehomogenize ch)
  let B_Kch := MvPolynomial (Fin r) K ⧸ J_K.toIdeal.map (TauCeti.dehomogenize ch)
  let p₀ : PrimeSpectrum B₀_ch := (projChartIsoSpec J₀ ch).hom ⟨x₀', hxch⟩
  have _ : Nontrivial B₀_ch := nontrivial_of_ne 1 0 fun h =>
    p₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h ▸ p₀.asIdeal.zero_mem) isUnit_one)
  have hmap_ch : (J.toIdeal.map (TauCeti.dehomogenize ch)).map
      (MvPolynomial.map (algebraMap R k)) ≤ J₀.toIdeal.map (TauCeti.dehomogenize ch) :=
    le_of_eq (baseChangeHomogIdeal_dehomogenize k J ch).symm
  let φ₀ : B_ch →+* B₀_ch :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
      (MvPolynomial.map (algebraMap R k))) fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_ch (Ideal.mem_map_of_mem _ hp))
  have _ : Nontrivial B_ch := RingHom.domain_nontrivial φ₀
  have _ : Module.Flat R B_ch := hflat_ch ch hchS
  have _ : Nontrivial (K ⊗[R] B_ch) :=
    ⟨⟨(1 : K) ⊗ₜ[R] (1 : B_ch), (1 : K) ⊗ₜ[R] (0 : B_ch),
      fun h => one_ne_zero (tmul_one_injective_of_flat_fractionRing h)⟩⟩
  let eBK : (K ⊗[R] B_ch) ≃ₐ[K] B_Kch := projBaseChangeDehomogenizeEquiv K J ch
  have _ : Nontrivial B_Kch := RingHom.domain_nontrivial eBK.symm.toRingHom
  obtain ⟨P, hP⟩ := Ideal.exists_maximal B_Kch
  let pK : Spec (.of B_Kch) := ⟨P, hP.isPrime⟩
  exact ⟨((projChartIsoSpec J_K ch).inv pK).1⟩

/-- An isomorphism `e : Y ≅ X` over `Spec k` with `X` proper over `Spec k` induces equal
cohomology dimensions `finrank k Hⁿ(Y, 𝒪_Y) = finrank k Hⁿ(X, 𝒪_X)`. -/
lemma finrank_cohomology_trivial_eq_of_iso_over {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (e : Y ≅ X)
    (he : e.hom ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of k))) (n : ℕ) :
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj n) =
      Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj n) := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have hpb_e : IsPullback e.hom (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
      IsPullback.of_horiz_isIso (fst := e.hom) (snd := Y ↘ Spec (.of k))
        (f := X ↘ Spec (.of k)) (g := 𝟙 (Spec (.of k)))
        ⟨by rw [Category.comp_id]; exact he⟩
  exact finrank_cohomology_trivial_eq_of_isPullback hpb_e n

/-- An isomorphism `e : Y ≅ X` over `Spec k` with `X` proper over `Spec k` preserves the truncated
Euler characteristic `eulerCharBelow` under pullback of any quasicoherent `𝒪_X`-module. -/
lemma eulerCharBelow_pullback_eq_of_iso_over {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (e : Y ≅ X)
    (he : e.hom ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of k)))
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pullback e.hom).obj M) n =
      Scheme.Modules.eulerCharBelow k X M n := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have hpb_e : IsPullback e.hom (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using
      IsPullback.of_horiz_isIso (fst := e.hom) (snd := Y ↘ Spec (.of k))
        (f := X ↘ Spec (.of k)) (g := 𝟙 (Spec (.of k)))
        ⟨by rw [Category.comp_id]; exact he⟩
  exact eulerCharBelow_pullback_eq_of_isPullback hpb_e M n

private lemma finrank_cohomology_zero_trivial_pos_of_nonempty {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (hY_ne : Nonempty Y)
    [Module.Finite K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0)] :
    0 < Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) := by
  let M_unit : Y.Modules := MonoidalCategory.tensorUnit Y.Modules
  have h1 := Scheme.Modules.finrank_cohomology_congr (X := Y) K
    (InvertibleSheaf.trivialObjIsoUnit Y) 0
  rw [h1, Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K M_unit]
  let _ : Module K Γ(M_unit, ⊤) := Scheme.Modules.globalSectionsBaseModule K Y M_unit
  obtain ⟨y⟩ := hY_ne
  have _ : Nontrivial Γ(M_unit, ⊤) :=
    RingHom.domain_nontrivial (Y.presheaf.germ ⊤ y trivial).hom
  have _ : Module.Finite K (Scheme.Modules.Cohomology M_unit 0) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (InvertibleSheaf.trivialObjIsoUnit Y) 0)
  have _ : Module.Finite K Γ(M_unit, ⊤) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv K Y M_unit)
  exact Module.finrank_pos

private lemma trivial_cohomology_invariants_of_pullbacks
    {k : Type u} [Field k] (g : ℕ)
    {𝒳 𝒳₀ 𝒳_K : Scheme.{u}}
    [𝒳.Over (Spec (.of (PowerSeries k)))]
    [𝒳₀.Over (Spec (.of k))]
    [𝒳_K.Over (Spec (.of (FractionRing (PowerSeries k))))]
    [IsProper (𝒳 ↘ Spec (.of (PowerSeries k)))]
    [Flat (𝒳 ↘ Spec (.of (PowerSeries k)))]
    {g₀ : 𝒳₀ ⟶ 𝒳}
    (H₀ : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      IsPullback g₀ (𝒳₀ ↘ Spec (.of k)) (𝒳 ↘ Spec (.of (PowerSeries k)))
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) k))))
    {g_K : 𝒳_K ⟶ 𝒳}
    (H_K : IsPullback g_K (𝒳_K ↘ Spec (.of (FractionRing (PowerSeries k))))
      (𝒳 ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))))
    {U V : 𝒳.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    [Module.Finite (PowerSeries k) (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳).obj 0)]
    [Module.Finite (PowerSeries k) (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳).obj 1)]
    [Module.Finite k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳₀).obj 0)]
    (hH0_𝒳₀ : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳₀).obj 0) = 1)
    (hχO_𝒳₀ : Scheme.Modules.eulerCharBelow k 𝒳₀ (InvertibleSheaf.trivial 𝒳₀).obj 2 = 1 - (g : ℤ))
    (h𝒳K_ne : Nonempty 𝒳_K) :
    let K := FractionRing (PowerSeries k)
    Scheme.Modules.eulerCharBelow K 𝒳_K (InvertibleSheaf.trivial 𝒳_K).obj 2 = 1 - (g : ℤ) ∧
      Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳_K).obj 0) = 1 := by
  intro K
  let R := PowerSeries k
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have hInter : IsAffineOpen (U ⊓ V) :=
    (isAffineHom_diagonal_iff (f := π)).mp inferInstance ⊤ (isAffineOpen_top _) U le_top V le_top
      hU hV
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace π
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated π
  let O_𝒳 := (InvertibleSheaf.trivial 𝒳).obj
  let eO₀ : (Scheme.Modules.pullback g₀).obj O_𝒳 ≅ (InvertibleSheaf.trivial 𝒳₀).obj :=
    (Scheme.Modules.pullback g₀).mapIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
      Scheme.Modules.pullbackObjUnitIso g₀ ≪≫ (InvertibleSheaf.trivialObjIsoUnit 𝒳₀).symm
  let eOK : (Scheme.Modules.pullback g_K).obj O_𝒳 ≅ (InvertibleSheaf.trivial 𝒳_K).obj :=
    (Scheme.Modules.pullback g_K).mapIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
      Scheme.Modules.pullbackObjUnitIso g_K ≪≫ (InvertibleSheaf.trivialObjIsoUnit 𝒳_K).symm
  have hO_flf : Scheme.Modules.isFiniteLocallyFree 𝒳 O_𝒳 :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj (InvertibleSheaf.trivial 𝒳)).property
  have _ : Module.Finite k
      (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj O_𝒳) 0) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eO₀ 0).symm
  have _ : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj O_𝒳).obj (op U)) :=
    flat_sections_of_isFiniteLocallyFree O_𝒳 hO_flf hU
  have _ : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj O_𝒳).obj (op V)) :=
    flat_sections_of_isFiniteLocallyFree O_𝒳 hO_flf hV
  have _ : Module.Flat R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj O_𝒳).obj (op (U ⊓ V))) :=
    flat_sections_of_isFiniteLocallyFree O_𝒳 hO_flf hInter
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  obtain ⟨hχO_eq, hH0_le⟩ :=
    dvr_twoAffine_eulerCharBelow_and_finrank_zero (powerSeriesQuotMaximalEquiv k)
      H₀ H_K O_𝒳 hU hV hInter hUV
  have hχO_𝒳K : Scheme.Modules.eulerCharBelow K 𝒳_K (InvertibleSheaf.trivial 𝒳_K).obj 2 =
      1 - (g : ℤ) := by
    rw [← Scheme.Modules.eulerCharBelow_congr K eOK 2, hχO_eq,
      Scheme.Modules.eulerCharBelow_congr k eO₀ 2, hχO_𝒳₀]
  have hH0_𝒳K_le :
      Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳_K).obj 0) ≤ 1 := by
    rw [← Scheme.Modules.finrank_cohomology_congr K eOK 0]
    refine hH0_le.trans_eq ?_
    rw [Scheme.Modules.finrank_cohomology_congr k eO₀ 0]
    exact hH0_𝒳₀
  have _ : Module.Finite K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳_K).obj 0) :=
    Module.Finite.equiv ((linearEquivTensorCohomologyZeroPullback H_K O_𝒳).trans
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eOK 0))
  have hH0_𝒳K_pos :
      0 < Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳_K).obj 0) :=
    finrank_cohomology_zero_trivial_pos_of_nonempty h𝒳K_ne
  exact ⟨hχO_𝒳K, le_antisymm hH0_𝒳K_le hH0_𝒳K_pos⟩

private lemma isFiniteType_invertibleSheaf_obj {Y : Scheme.{u}} (L : InvertibleSheaf Y) :
    L.obj.IsFiniteType :=
  let E : FiniteLocallyFreeSheaf Y :=
    ⟨L.obj, ((InvertibleSheaf.toFiniteLocallyFree Y).obj L).property⟩
  inferInstanceAs E.obj.IsFiniteType

private lemma moduleFinite_cohomology_invertibleSheaf_proj
    {A : Type u} [CommRing A] [IsNoetherianRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    (L : InvertibleSheaf (Proj J.quotientGrading)) (n : ℕ) :
    Module.Finite A (Scheme.Modules.Cohomology L.obj n) :=
  @moduleFinite_cohomology_proj A _ _ r J L.obj
    (InvertibleSheaf.isQuasicoherent_obj L)
    (isFiniteType_invertibleSheaf_obj L) n

private lemma isQuasicoherent_of_isFiniteLocallyFree {Y : Scheme.{u}} {M : Y.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree Y M) : M.IsQuasicoherent :=
  let F : _root_.SheafOfModules Y.ringCatSheaf := M
  have _ : F.IsLocallyFree := hM.1
  inferInstanceAs F.IsQuasicoherent

private lemma isFiniteType_of_isFiniteLocallyFree {Y : Scheme.{u}} {M : Y.Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree Y M) : M.IsFiniteType :=
  let F : _root_.SheafOfModules Y.ringCatSheaf := M
  have _ : F.IsFinitePresentation := hM.2
  inferInstanceAs F.IsFiniteType

private lemma moduleFinite_cohomology_of_isFiniteLocallyFree_proj
    {A : Type u} [CommRing A] [IsNoetherianRing A] {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) A))
    {M : (Proj J.quotientGrading).Modules}
    (hM : Scheme.Modules.isFiniteLocallyFree (Proj J.quotientGrading) M) (n : ℕ) :
    Module.Finite A (Scheme.Modules.Cohomology M n) :=
  @moduleFinite_cohomology_proj A _ _ r J M
    (isQuasicoherent_of_isFiniteLocallyFree hM)
    (isFiniteType_of_isFiniteLocallyFree hM) n

private lemma genericFiber_trivial_cohomology_invariants
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} (g : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hprop : IsProper (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hflat_ch : ∀ ch : Fin (r + 1),
      Module.Flat (PowerSeries k)
        (MvPolynomial (Fin r) (PowerSeries k) ⧸ J.toIdeal.map (TauCeti.dehomogenize ch)))
    (hcov_X :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤)
    (e_proj :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      Proj (baseChangeHomogIdeal k J).quotientGrading ≅ X)
    (he_proj_over :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      e_proj.hom ≫ (X ↘ Spec (.of k)) =
        (Proj (baseChangeHomogIdeal k J).quotientGrading ↘ Spec (.of k)))
    (hcov₀ :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      let J₀ := baseChangeHomogIdeal k J
      Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J₀.quotientGrading
          (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 1)) = ⊤) :
    let K := FractionRing (PowerSeries k)
    let 𝒳_K := Proj (baseChangeHomogIdeal K J).quotientGrading
    Scheme.Modules.eulerCharBelow K 𝒳_K (InvertibleSheaf.trivial 𝒳_K).obj 2 = 1 - (g : ℤ) ∧
      Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial 𝒳_K).obj 0) = 1 := by
  have _ := hprop
  have _ := hflat
  have hU : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 0) one_pos
  have hV : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 1) one_pos
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  have _ := moduleFinite_cohomology_invertibleSheaf_proj J
    (InvertibleSheaf.trivial _) 0
  have _ := moduleFinite_cohomology_invertibleSheaf_proj J
    (InvertibleSheaf.trivial _) 1
  have _ := moduleFinite_cohomology_invertibleSheaf_proj J₀
    (InvertibleSheaf.trivial _) 0
  let eOX : (Scheme.Modules.pullback e_proj.hom).obj (InvertibleSheaf.trivial X).obj ≅
      (InvertibleSheaf.trivial (Proj J₀.quotientGrading)).obj :=
    (Scheme.Modules.pullback e_proj.hom).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
      Scheme.Modules.pullbackObjUnitIso e_proj.hom ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (Proj J₀.quotientGrading)).symm
  have hH0_𝒳₀ :=
    (finrank_cohomology_trivial_eq_of_iso_over e_proj he_proj_over 0).trans
      (finrank_cohomology_zero_trivial_eq_one_of_prestable k (X := X))
  have hχO_𝒳₀ : Scheme.Modules.eulerCharBelow k (Proj J₀.quotientGrading)
      (InvertibleSheaf.trivial (Proj J₀.quotientGrading)).obj 2 = 1 - (g : ℤ) := by
    rw [← Scheme.Modules.eulerCharBelow_congr k eOX 2,
      eulerCharBelow_pullback_eq_of_iso_over e_proj he_proj_over (InvertibleSheaf.trivial X).obj 2]
    exact hg
  have _ : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of k))
  have hcov₀_S :
      ⨆ ch ∈ ({0, 1} : Finset (Fin (r + 1))), Proj.basicOpen J₀.quotientGrading
        (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X ch)) = ⊤ := by
    rw [iSup_pair_eq_sup]
    exact hcov₀
  have h𝒳K_ne := genericFiber_nonempty_of_specialFiber (R := PowerSeries k) (k := k)
    (K := FractionRing (PowerSeries k)) J {0, 1} (fun ch _ => hflat_ch ch) e_proj hcov₀_S
  exact trivial_cohomology_invariants_of_pullbacks g
    (isPullback_proj_baseChange k J)
    (isPullback_proj_baseChange (FractionRing (PowerSeries k)) J)
    hU hV hcov_X hH0_𝒳₀ hχO_𝒳₀ h𝒳K_ne

private lemma eulerChar_eq_of_pullbacks
    {k : Type u} [Field k]
    {𝒳 𝒳₀ 𝒳_K : Scheme.{u}}
    [𝒳.Over (Spec (.of (PowerSeries k)))]
    [𝒳₀.Over (Spec (.of k))]
    [𝒳_K.Over (Spec (.of (FractionRing (PowerSeries k))))]
    [IsProper (𝒳 ↘ Spec (.of (PowerSeries k)))]
    [Flat (𝒳 ↘ Spec (.of (PowerSeries k)))]
    {g₀ : 𝒳₀ ⟶ 𝒳}
    (H₀ : let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      IsPullback g₀ (𝒳₀ ↘ Spec (.of k)) (𝒳 ↘ Spec (.of (PowerSeries k)))
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) k))))
    {g_K : 𝒳_K ⟶ 𝒳}
    (H_K : IsPullback g_K (𝒳_K ↘ Spec (.of (FractionRing (PowerSeries k))))
      (𝒳 ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))))))
    {U V : 𝒳.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (M : 𝒳.Modules) [M.IsQuasicoherent]
    (hM_flf : Scheme.Modules.isFiniteLocallyFree 𝒳 M)
    (M₀ : 𝒳₀.Modules) (M_K : 𝒳_K.Modules)
    (e₀ : (Scheme.Modules.pullback g₀).obj M ≅ M₀)
    (e_K : (Scheme.Modules.pullback g_K).obj M ≅ M_K)
    [Module.Finite (PowerSeries k) (Scheme.Modules.Cohomology M 0)]
    [Module.Finite (PowerSeries k) (Scheme.Modules.Cohomology M 1)]
    [Module.Finite k (Scheme.Modules.Cohomology M₀ 0)] :
    Scheme.Modules.eulerCharBelow (FractionRing (PowerSeries k)) 𝒳_K M_K 2 =
      Scheme.Modules.eulerCharBelow k 𝒳₀ M₀ 2 := by
  let R := PowerSeries k
  let K := FractionRing R
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have hInter : IsAffineOpen (U ⊓ V) :=
    (isAffineHom_diagonal_iff (f := π)).mp inferInstance ⊤ (isAffineOpen_top _) U le_top V le_top
      hU hV
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace π
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated π
  have _ : Module.Finite k (Scheme.Modules.Cohomology ((Scheme.Modules.pullback g₀).obj M) 0) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e₀ 0).symm
  have _ : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op U)) :=
    flat_sections_of_isFiniteLocallyFree M hM_flf hU
  have _ : Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op V)) :=
    flat_sections_of_isFiniteLocallyFree M hM_flf hV
  have _ : Module.Flat R
      (((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V))) :=
    flat_sections_of_isFiniteLocallyFree M hM_flf hInter
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  obtain ⟨hχM_eq, _⟩ :=
    dvr_twoAffine_eulerCharBelow_and_finrank_zero (powerSeriesQuotMaximalEquiv k)
      H₀ H_K M hU hV hInter hUV
  rw [← Scheme.Modules.eulerCharBelow_congr K e_K 2, hχM_eq,
    Scheme.Modules.eulerCharBelow_congr k e₀ 2]

private lemma genericFiber_twistingOne_eulerChar_eq
    {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [i.IsOver (Spec (.of k))]
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hprop : IsProper (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hcov_X :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤)
    (e_proj :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      Proj (baseChangeHomogIdeal k J).quotientGrading ≅ X)
    (he_proj_i :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      e_proj.hom ≫ i = projClosedImmersion (baseChangeHomogIdeal k J)) :
    let K := FractionRing (PowerSeries k)
    let J_K := baseChangeHomogIdeal K J
    Scheme.Modules.eulerCharBelow K (Proj J_K.quotientGrading)
        (((InvertibleSheaf.pullback (projClosedImmersion J_K)).obj
          (projectiveSpaceTwistingOne K r)).obj) 2 =
      Scheme.Modules.eulerCharBelow k X
        (((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)).obj) 2 := by
  have _ := hprop
  have _ := hflat
  have hU : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 0) one_pos
  have hV : IsAffineOpen
      (Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1))) :=
    Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading 1) one_pos
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  let J_K := baseChangeHomogIdeal (FractionRing (PowerSeries k)) J
  let L1 := (InvertibleSheaf.pullback (projClosedImmersion J)).obj
    (projectiveSpaceTwistingOne (PowerSeries k) r)
  let M1 := L1.obj
  have hM1_flf : Scheme.Modules.isFiniteLocallyFree (Proj J.quotientGrading) M1 :=
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L1).property
  have _ := isQuasicoherent_of_isFiniteLocallyFree hM1_flf
  have _ := moduleFinite_cohomology_of_isFiniteLocallyFree_proj J hM1_flf 0
  have _ := moduleFinite_cohomology_of_isFiniteLocallyFree_proj J hM1_flf 1
  let L1₀ := (InvertibleSheaf.pullback (projClosedImmersion J₀)).obj
    (projectiveSpaceTwistingOne k r)
  let L1K := (InvertibleSheaf.pullback (projClosedImmersion J_K)).obj
    (projectiveSpaceTwistingOne (FractionRing (PowerSeries k)) r)
  have _ := moduleFinite_cohomology_invertibleSheaf_proj J₀ L1₀ 0
  let eM1₀ := projTwistingOnePullbackBaseChangeIso (S := k) J
  let eM1K := projTwistingOnePullbackBaseChangeIso (S := FractionRing (PowerSeries k)) J
  have hχ1_𝒳K := eulerChar_eq_of_pullbacks
    (isPullback_proj_baseChange k J)
    (isPullback_proj_baseChange (FractionRing (PowerSeries k)) J)
    hU hV hcov_X M1 hM1_flf L1₀.obj L1K.obj eM1₀ eM1K
  have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) =
      (Proj J₀.quotientGrading ↘ Spec (.of k)) := by
    rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
      comp_over (projClosedImmersion J₀) (Spec (.of k))]
  let L1i := (InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)
  let eIso1 : (Scheme.Modules.pullback e_proj.hom).obj L1i.obj ≅ L1₀.obj :=
    (Scheme.Modules.pullback e_proj.hom).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj i _)) ≪≫
      (Scheme.Modules.pullbackComp e_proj.hom i).app _ ≪≫
      (Scheme.Modules.pullbackCongr he_proj_i).app _ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj (projClosedImmersion J₀) _)).symm
  change Scheme.Modules.eulerCharBelow (FractionRing (PowerSeries k))
    (Proj J_K.quotientGrading) L1K.obj 2 =
    Scheme.Modules.eulerCharBelow k X L1i.obj 2
  rw [hχ1_𝒳K, ← Scheme.Modules.eulerCharBelow_congr k eIso1 2]
  exact eulerCharBelow_pullback_eq_of_iso_over e_proj he_proj_over L1i.obj 2

private lemma genus_eq_of_eulerCharBelow_trivial {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1)]
    {g : ℕ}
    (hχ : Scheme.Modules.eulerCharBelow K Y (InvertibleSheaf.trivial Y).obj 2 = 1 - (g : ℤ))
    (hH0 : Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) = 1) :
    Y.genus K = g := by
  rw [Scheme.genus_def]
  rw [Scheme.Modules.eulerCharBelow_two, hH0, Nat.cast_one] at hχ
  omega

private lemma eulerDegree_eq_of_eulerCharBelow_eq {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    {L_X : InvertibleSheaf X} {L_Y : InvertibleSheaf Y} {d : ℤ} {g : ℕ}
    (hL : Scheme.Modules.eulerCharBelow K Y L_Y.obj 2 =
      Scheme.Modules.eulerCharBelow k X L_X.obj 2)
    (hO_Y : Scheme.Modules.eulerCharBelow K Y (InvertibleSheaf.trivial Y).obj 2 = 1 - (g : ℤ))
    (hO_X : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    (hdeg : L_X.eulerDegree k = d) :
    L_Y.eulerDegree K = d := by
  rw [InvertibleSheaf.eulerDegree_def, hL, hO_Y, ← hO_X, ← InvertibleSheaf.eulerDegree_def]
  exact hdeg

private lemma genericFiber_prestable_curve_genus_nondeg_of_ideal
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} (d : ℤ) (g : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    (i : X ⟶ projectiveSpace k r)
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) (PowerSeries k)))
    (hprop : IsProper (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hlfp : LocallyOfFinitePresentation (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))))
    (hflat_ch : ∀ ch : Fin (r + 1),
      Module.Flat (PowerSeries k)
        (MvPolynomial (Fin r) (PowerSeries k) ⧸ J.toIdeal.map (TauCeti.dehomogenize ch)))
    (hcov_X :
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) = ⊤)
    (e₀ : (specialFiber (PowerSeries k) (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k)))).left
      ≅ X)
    (he₀_over : e₀.hom ≫ (X ↘ Spec (.of k)) =
      (specialFiber (PowerSeries k) (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k)))).hom ≫
        Spec.map (CommRingCat.ofHom PowerSeries.residueFieldOfPowerSeries.symm.toRingHom))
    (hker_eq :
      let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
      (projClosedImmersion (baseChangeHomogIdeal k J)).ker = i.ker)
    (hsm_K : SmoothOfRelativeDimension 1
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
        Spec (.of (FractionRing (PowerSeries k)))))
    (hinj_K :
      let J_K := baseChangeHomogIdeal (FractionRing (PowerSeries k)) J
      Function.Injective
        ((projClosedImmersion J_K).pullbackSectionsLE
          (projectiveSpaceTwistingOne (FractionRing (PowerSeries k)) r).obj ⊤ ⊤ le_rfl)) :
    let R := PowerSeries k
    let K := FractionRing R
    let 𝒳 := Proj J.quotientGrading
    let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
    let J_K := baseChangeHomogIdeal K J
    let 𝒳_K := Proj J_K.quotientGrading
    PrestableFamily π ∧
    ∃ (hK_curve : 𝒳_K.IsCurveOver K),
      have _ := hK_curve
      ∃ (hK_dvr : ∀ y : CodimensionOnePoint 𝒳_K, IsDiscreteValuationRing (𝒳_K.presheaf.stalk y.1)),
        have _ := hK_dvr
        (have _ := finiteDimensional_cohomology_one_trivial_of_isProper K
            (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := 𝒳_K) K);
          𝒳_K.genus K = g) ∧
        IsNonDegenerateProjectiveEmbedding K r d (projClosedImmersion J_K) := by
  dsimp only
  have _ : IsClosedImmersion i := hnd.1
  have _ : i.IsOver (Spec (.of k)) := hnd.2.1
  let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
  let J₀ := baseChangeHomogIdeal k J
  let lift_hom : Proj J₀.quotientGrading ⟶ X :=
    IsClosedImmersion.lift i (projClosedImmersion J₀) hker_eq.symm.le
  have _ : IsIso lift_hom := IsClosedImmersion.isIso_lift i (projClosedImmersion J₀) hker_eq.symm
  let e_proj : Proj J₀.quotientGrading ≅ X := asIso lift_hom
  have he_proj_i : e_proj.hom ≫ i = projClosedImmersion J₀ :=
    IsClosedImmersion.lift_fac i (projClosedImmersion J₀) hker_eq.symm.le
  have he_proj_over : e_proj.hom ≫ (X ↘ Spec (.of k)) =
      (Proj J₀.quotientGrading ↘ Spec (.of k)) := by
    rw [← comp_over i (Spec (.of k)), ← Category.assoc, he_proj_i,
      comp_over (projClosedImmersion J₀) (Spec (.of k))]
  have hcov_S :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ⨆ a ∈ ({0, 1} : Finset (Fin (r + 1))),
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections a) = ⊤ := by
    dsimp only
    rw [iSup_pair_eq_sup]
    exact hcov
  have hcov₀_S := iSup_basicOpen_of_iso_projClosedImmersion i J₀ e_proj he_proj_i {0, 1} hcov_S
  have hcov₀ :
      Proj.basicOpen J₀.quotientGrading (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 0)) ⊔
        Proj.basicOpen J₀.quotientGrading
          (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X 1)) = ⊤ :=
    (iSup_pair_eq_sup (0 : Fin (r + 1)) 1 fun a =>
      Proj.basicOpen J₀.quotientGrading
        (Ideal.Quotient.mk J₀.toIdeal (MvPolynomial.X a))).symm.trans hcov₀_S
  obtain ⟨hχO_𝒳K, hH0_𝒳K⟩ := genericFiber_trivial_cohomology_invariants g hg J hprop hflat
    hflat_ch hcov_X e_proj he_proj_over hcov₀
  have hχ1_eq := genericFiber_twistingOne_eulerChar_eq i J hprop hflat hcov_X e_proj
    he_proj_i
  dsimp only at hχO_𝒳K hH0_𝒳K hχ1_eq
  have _ := geometricallyConnected_of_finrank_cohomology_zero_trivial_eq_one
    (FractionRing (PowerSeries k)) hH0_𝒳K
  have _ : ConnectedSpace
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading) :=
    GeometricallyConnected.connectedSpace_of_subsingleton
      (f := Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
        Spec (.of (FractionRing (PowerSeries k))))
  have _ := hsm_K
  have _ := SmoothOfRelativeDimension.smooth 1
    (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
      Spec (.of (FractionRing (PowerSeries k))))
  have _ := LocallyOfFiniteType.isLocallyNoetherian
    (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
      Spec (.of (FractionRing (PowerSeries k))))
  have _ := isRegularLocalRing_stalk_of_smooth
    (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
      Spec (.of (FractionRing (PowerSeries k))))
  have _ := isIntegral_of_connected_of_isRegularLocalRing_stalk
    (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading)
  have hdim_K : topologicalKrullDim
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading) = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
        Spec (.of (FractionRing (PowerSeries k))))
  have hK_curve :
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading).IsCurveOver
        (FractionRing (PowerSeries k)) := ⟨hdim_K⟩
  have _ := hK_curve
  have hK_dvr : ∀ y : CodimensionOnePoint
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading),
      IsDiscreteValuationRing
        ((Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k))
          J).quotientGrading).presheaf.stalk y.1) :=
    fun y => isDiscreteValuationRing_stalk_of_smooth (FractionRing (PowerSeries k)) y
  have _ := hK_dvr
  have hPre_K := PrestableFamily.of_smooth
    (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k)) J).quotientGrading ↘
      Spec (.of (FractionRing (PowerSeries k))))
  have hPre_gen : PrestableFamily
      (genericFiber (PowerSeries k) (FractionRing (PowerSeries k))
        (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k)))).hom := by
    have hcomp := projBaseChangeIso_hom_genericFiber_hom (FractionRing (PowerSeries k)) J
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
      (projBaseChangeIso (FractionRing (PowerSeries k)) J).hom _).mp (hcomp.symm ▸ hPre_K)
  have hPre_spec : PrestableFamily
      (specialFiber (PowerSeries k)
        (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k)))).hom := by
    let eSpec : Spec (.of (IsLocalRing.ResidueField (PowerSeries k))) ≅ Spec (.of k) :=
      Scheme.Spec.mapIso PowerSeries.residueFieldOfPowerSeries.symm.toCommRingCatIso.op
    have h1 : PrestableFamily (e₀.hom ≫ (X ↘ Spec (.of k))) :=
      (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
        e₀.hom (X ↘ Spec (.of k))).mpr inferInstance
    rw [he₀_over] at h1
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @PrestableFamily)
      _ eSpec.hom).mp h1
  have hPre_π : PrestableFamily (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k))) :=
    (prestableFamily_iff_genericFiber_and_specialFiber (FractionRing (PowerSeries k))
      (Proj J.quotientGrading ↘ Spec (.of (PowerSeries k)))).mpr
      ⟨hprop, hflat, hlfp, hPre_gen, hPre_spec⟩
  have _ := finiteDimensional_cohomology_one_trivial_of_isProper
    (FractionRing (PowerSeries k)) hdim_K
  have hgenus := genus_eq_of_eulerCharBelow_trivial hχO_𝒳K hH0_𝒳K
  have hdeg_K := eulerDegree_eq_of_eulerCharBelow_eq hχ1_eq hχO_𝒳K hg hnd.2.2.1
  exact ⟨hPre_π, hK_curve, hK_dvr, hgenus, ⟨inferInstance, inferInstance, hdeg_K, hinj_K⟩⟩

/-- Given a prestable curve `i : X ↪ ℙʳ_k` (`r ≥ 1`, `k = k̄`) of arithmetic genus `g` and
degree `d`, covered by its first two standard charts, with a smooth-generic-fiber algebraized
deformation `𝒳 = Proj (formalHomogIdeal L)` over `R = k⟦t⟧`, the family `π : 𝒳 ⟶ Spec R` is a
`PrestableFamily` and its generic fiber `𝒳_K = Proj J_K` is a smooth proper curve of genus `g`
with DVR codimension-one stalks and a non-degenerate degree-`d` projective embedding. -/
theorem genericFiber_prestable_curve_genus_nondeg
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} [NeZero r] (d : ℤ) (g : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    (i : X ⟶ projectiveSpace k r)
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁)
    (hsm_K : SmoothOfRelativeDimension 1
      (Proj (baseChangeHomogIdeal (FractionRing (PowerSeries k))
        (formalHomogIdeal L)).quotientGrading ↘ Spec (.of (FractionRing (PowerSeries k))))) :
    let R := PowerSeries k
    let K := FractionRing R
    let J := formalHomogIdeal L
    let 𝒳 := Proj J.quotientGrading
    let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
    let J_K := baseChangeHomogIdeal K J
    let 𝒳_K := Proj J_K.quotientGrading
    PrestableFamily π ∧
    ∃ (hK_curve : 𝒳_K.IsCurveOver K),
      have _ := hK_curve
      ∃ (hK_dvr : ∀ y : CodimensionOnePoint 𝒳_K, IsDiscreteValuationRing (𝒳_K.presheaf.stalk y.1)),
        have _ := hK_dvr
        (have _ := finiteDimensional_cohomology_one_trivial_of_isProper K
            (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := 𝒳_K) K);
          𝒳_K.genus K = g) ∧
        IsNonDegenerateProjectiveEmbedding K r d (projClosedImmersion J_K) := by
  have _ : IsClosedImmersion i := hnd.1
  have _ : i.IsOver (Spec (.of k)) := hnd.2.1
  obtain ⟨hprop, hflat, hlfp, _, _, hcov_X, _, ⟨e₀, he₀_over⟩, _⟩ :=
    formalCurveAlgebraization i hcov L
  exact genericFiber_prestable_curve_genus_nondeg_of_ideal d g hg i hnd hcov (formalHomogIdeal L)
    hprop hflat hlfp (moduleFlat_dehomogenize_formalHomogIdeal L) hcov_X e₀ he₀_over
    (specialFiber_projClosedImmersion_ker_eq i hcov L) hsm_K
    (injective_pullbackSections_twistingOne_genericFiber i hcov hnd.2.2.2 L)

end TwistingSheafAndGenericCurve

end PaperLib.AlgebraicGeometry.Moduli
