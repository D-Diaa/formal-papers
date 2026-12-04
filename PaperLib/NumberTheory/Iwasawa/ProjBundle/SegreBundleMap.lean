/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrowderLodayBott
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LocalEquality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# Equivariant Segre Embedding, $\mathcal{O}(1)$ Cocycle Additivity, and Direct-Sum Inclusions
Over any commutative ring `R` (Grothendieck, Hartshorne Ch. II, Milne Ch. VI), constructs the
equivariant Segre closed immersion `segreMap` (`prodProjAction` ↔ `kroneckerGL`), Čech $1$-cocycle
and Kummer first-Chern additivity, disjoint direct-sum closed immersions (`blockDirectSumHom`), and
ground/sharpness witnesses (`sharpness_kummer_modulus_invertible`, `\label{sec:pb-sbm-main}`). -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace TauCeti TauCeti.SymmetricAlgebra TauCeti.ProjectiveSpectrum
  HomogeneousLocalization PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrowderLodayBott
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
open CategoryTheory.Category (assoc id_comp comp_id)
open AlgebraicGeometry.Proj (fromOfGlobalSections fromOfGlobalSections_naturality
  fromOfGlobalSections_map fromOfGlobalSections_preimage_basicOpen
  fromOfGlobalSections_eq_toSpecΓ_awayLift fromOfGlobalSections_toSpecZero awayToSection awayι
  basicOpenIsoSpec basicOpenIsoSpec_hom basicOpenIsoSpec_inv_ι)
open Finset (sum_congr sum_mul sum_comm mul_sum sum_eq_single sum_mul_sum)
open ConcreteCategory (congr_hom)
open Scheme.Hom (comp_appTop appLE_comp_appLE resLE_comp_ι resLE_comp_ι_assoc preimage_inf)
open Sheaf.NonabelianH1 (equivSheafH equivSheafH_map mk_eq_mk_of_hom)
open Ideal (subset_span span_le eq_top_of_isUnit_mem mem_span_range_iff_exists_fun)
open Localization (mk_one_eq_algebraMap mk_eq_mk_iff r_of_eq)
open scoped BigOperators
namespace PaperLib.NumberTheory.Iwasawa.ProjBundle.SegreBundleMap
universe u
section CoordHelpers
variable (R : Type u) [CommRing R]
private abbrev SAlg (N : ℕ) := _root_.SymmetricAlgebra R (Fin N → R)
private abbrev symHom (N : ℕ) := SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)
private theorem projBasicOpen_eq (N i) : projBasicOpen R N i = Proj.basicOpen (symHom R N)
    (projCoord R N i) := rfl
private theorem projSpaceToSpec_eq (N : ℕ) : projSpaceToSpec R N = projToSpec R (Fin N → R) := rfl
private theorem glProjAction_hom_eq (N : ℕ) (g : GL (Fin N) R) : (glProjAction R N g).asIso.hom =
    Proj.map (SymmetricAlgebra.gradedMap R (glToLinearEquiv R N g⁻¹).toLinearMap)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
      simpa only [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
        SymmetricAlgebra.map_surjective R _ (glToLinearEquiv R N g⁻¹).surjective)) := by
  change (Proj.symmetricAlgebraAut R (glToLinearEquiv R N g)).asIso.hom = _
  rw [Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_hom]; rfl
private theorem vec_eq_sum_single {N : ℕ} (v : Fin N → R) :
    v = ∑ i : Fin N, v i • Pi.single (M := fun _ : Fin N ↦ R) i (1 : R) := by
  ext _; simp [Finset.sum_apply, Pi.single_apply]
private theorem algHom_pow_scale {A : Type u} [CommRing A] [Algebra R A] {N : ℕ} (f g : SAlg R N
    →ₐ[R] A) (c : A) (hc : ∀ b, g (projCoord R N b) = c * f (projCoord R N b)) {n : ℕ} {a : SAlg R
    N} (ha : a ∈ symHom R N n) : g a = c ^ n * f a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [pow_zero, one_mul, AlgHom.commutes, AlgHom.commutes]
  | add _ _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2, mul_add]
  | mem_mul _ hm _ _ _ ih =>
    obtain ⟨v, rfl⟩ := hm; have hι : g (_root_.SymmetricAlgebra.ι R _ v) = c * f
        (_root_.SymmetricAlgebra.ι R _ v) := by
      rw [vec_eq_sum_single R v]; simp only [map_sum, map_smul, mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_; change v b • g (projCoord R N b) = c * (v b • f
        (projCoord R N b)); rw [hc b, Algebra.smul_def, Algebra.smul_def]; ring
    rw [map_mul, map_mul, hι, ih, pow_succ']; ring
private theorem symRingHom_ext {A : Type u} [CommRing A] {N : ℕ} {f g : SAlg R N →+* A}
    (halg : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hc : ∀ i, f (projCoord R N i) = g (projCoord R N i)) : f = g := by
  let _ : Algebra R A := (f.comp (algebraMap R _)).toAlgebra
  refine congrArg AlgHom.toRingHom (_root_.SymmetricAlgebra.algHom_ext (R := R) (M := Fin N → R)
    (A := A) (F := { toRingHom := f, commutes' := fun _ ↦ rfl })
    (G := { toRingHom := g, commutes' := fun r ↦ (halg r).symm }) (LinearMap.ext fun v ↦ ?_))
  change f (_root_.SymmetricAlgebra.ι R _ v) = g (_root_.SymmetricAlgebra.ι R _ v)
  rw [vec_eq_sum_single R v]; simp only [map_sum]; refine sum_congr rfl fun i _ ↦ by
    rw [map_smul]; change f (v i • projCoord R N i) = g (v i • projCoord R N i)
    rw [Algebra.smul_def, map_mul, map_mul, halg, hc]
/-- Evaluation homomorphism `Sym_R(R^N) →+* A` sending `X_i ↦ y i` (`\label{def:pb-sbm-coord}`). -/
@[expose] def symCoordHom {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N → A) :
    _root_.SymmetricAlgebra R (Fin N → R) →+* A :=
  let _ : Algebra R A := φ.toAlgebra
  (_root_.SymmetricAlgebra.lift (R := R) (M := Fin N → R) (A := A)
    { toFun := fun v ↦ ∑ i : Fin N, φ (v i) * y i
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
        Algebra.smul_def, mul_sum, mul_assoc]; rfl }).toRingHom
/-- `symCoordHom` evaluates coordinate `X_i` to `y i` (`\label{def:pb-sbm-coord}`). -/
@[simp] theorem symCoordHom_projCoord {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N →
    A) (i : Fin N) : symCoordHom R φ y (projCoord R N i) = y i := by
  let _ : Algebra R A := φ.toAlgebra; let e := Pi.single (M := fun _ : Fin N ↦ R) i (1 : R)
  change (_root_.SymmetricAlgebra.lift _) (_root_.SymmetricAlgebra.ι R (Fin N → R) e) = y i
  rw [_root_.SymmetricAlgebra.lift_ι_apply]; change ∑ j : Fin N, φ (e j) * y j = y i
  rw [sum_eq_single i (fun _ _ h ↦ by simp [e, Pi.single_eq_of_ne h])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [e]
/-- `symCoordHom` restricts to `φ` on base scalars (`\label{def:pb-sbm-coord}`). -/
@[simp] theorem symCoordHom_algebraMap {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N →
    A) (r : R) : symCoordHom R φ y (algebraMap R (_root_.SymmetricAlgebra R (Fin N → R)) r) = φ r :=
  let _ : Algebra R A := φ.toAlgebra; AlgHom.commutes (_root_.SymmetricAlgebra.lift _) r
private theorem symCoordHom_comp {A B : Type u} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+*
    B) {N : ℕ} (y : Fin N → A) : ψ.comp (symCoordHom R φ y) = symCoordHom R (ψ.comp φ) (fun i ↦ ψ (y
    i)) := symRingHom_ext R (fun _ ↦ by simp) (fun _ ↦ by simp)
private theorem symCoordHom_scale {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N → A) (c
    : A) {n : ℕ} {a : SAlg R N} (ha : a ∈ symHom R N n) : symCoordHom R φ (fun i ↦ c * y i) a = c ^
    n * symCoordHom R φ y a := let _ : Algebra R A := φ.toAlgebra; algHom_pow_scale R
    (_root_.SymmetricAlgebra.lift _) (_root_.SymmetricAlgebra.lift _) c (fun _ ↦ by
      change symCoordHom R φ _ _ = c * symCoordHom R φ _ _; simp) ha
private theorem symCoordHom_matAction {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N →
    A) (g : GL (Fin N) R) : (symCoordHom R φ y).comp (SymmetricAlgebra.gradedMap R (glToLinearEquiv
    R N g).toLinearMap).toRingHom = symCoordHom R φ (fun a ↦ ∑ k : Fin N, φ (g.1 k a) * y k) :=
  symRingHom_ext R (fun r ↦ by
    change symCoordHom R φ y (SymmetricAlgebra.gradedMap R _ (algebraMap R _ r)) = _
    rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes, symCoordHom_algebraMap,
      symCoordHom_algebraMap]) (fun a ↦ by
    let _ : Algebra R A := φ.toAlgebra
    change symCoordHom R φ y (SymmetricAlgebra.gradedMap R _ (projCoord R N a)) = _
    rw [SymmetricAlgebra.gradedMap_apply, symCoordHom_projCoord]
    change (_root_.SymmetricAlgebra.lift _) (SymmetricAlgebra.map R _ (_root_.SymmetricAlgebra.ι R _
      _)) = _; rw [SymmetricAlgebra.map_apply_ι, _root_.SymmetricAlgebra.lift_ι_apply]
    change ∑ k, φ (g.1.mulVec (Pi.single a 1) k) * y k = _
    exact sum_congr rfl fun _ _ ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply])
private theorem span_matMul_eq_top {A : Type u} [CommRing A] {N : ℕ} (φ : R →+* A) (g : GL (Fin N)
    R) (y : Fin N → A) (hspan : Ideal.span (Set.range y) = ⊤) : Ideal.span (Set.range fun a ↦ ∑ k :
    Fin N, φ (g.1 k a) * y k) = ⊤ := top_unique <| hspan ▸ span_le.mpr fun _ ⟨j, hj⟩ ↦ by
  rw [← hj, show y j = ∑ a : Fin N, φ (g⁻¹.1 a j) * (∑ k : Fin N, φ (g.1 k a) * y k) by
    simp_rw [mul_sum]; rw [sum_comm]; trans ∑ k : Fin N, φ ((g.1 * g⁻¹.1) k j) * y k
    · rw [Units.mul_inv, sum_eq_single j (fun _ _ h ↦ by simp [Matrix.one_apply_ne h])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    · exact sum_congr rfl fun _ _ ↦ by
        rw [Matrix.mul_apply, map_sum, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring]
  exact Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_left _ _ (subset_span ⟨a, rfl⟩)
private theorem mapIrrel {A : Type u} [CommRing A] (φ : R →+* A) {N : ℕ} (y : Fin N → A) (hspan :
    Ideal.span (Set.range y) = ⊤) : (HomogeneousIdeal.irrelevant (symHom R N)).toIdeal.map
    (symCoordHom R φ y) = ⊤ := top_unique <| hspan ▸ span_le.mpr fun _ ⟨i, hi⟩ ↦ by
  rw [← hi, ← symCoordHom_projCoord R φ y i]; refine Ideal.mem_map_of_mem _ ?_
  change projCoord R N i ∈ HomogeneousIdeal.irrelevant _
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _ (projCoord_mem R N i) one_ne_zero]
/-- Pullback of base scalars `R →+* Γ(X, U)` along `p : X ⟶ Spec R` (`\label{def:pb-sbm-coord}`). -/
@[expose] def baseScalarToSections {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (U : X.Opens) : R →+*
    Γ(X, U) := ((ΓSpecIso (.of R)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom
private abbrev bSec {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) := baseScalarToSections R p
/-- Global sections specialization of `baseScalarToSections` (`\label{def:pb-sbm-coord}`). -/
@[simp] theorem baseScalarToSections_top {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) :
    baseScalarToSections R p ⊤ = ((ΓSpecIso (.of R)).inv ≫ p.appTop).hom := by
  unfold baseScalarToSections; simp
private theorem bSec_appTop_apply {X Y : Scheme.{u}} {pX : X ⟶ Spec (.of R)} {pY : Y ⟶ Spec (.of R)}
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (r : R) : f.appTop.hom (bSec R pY ⊤ r) = bSec R pX ⊤ r := by
  simp only [bSec, baseScalarToSections_top]
  change (((ΓSpecIso (.of R)).inv ≫ pY.appTop) ≫ f.appTop).hom r = _; rw [assoc, ← comp_appTop, hf]
private theorem topIso_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (hVU : V ≤ f ⁻¹ᵁ U) : U.topIso.inv ≫ (f.resLE U V hVU).appTop = f.appLE U V hVU ≫ V.topIso.inv
    := (congrArg (U.topIso.inv ≫ ·) (Scheme.Hom.resLE_app_top f hVU)).trans
    (Iso.inv_hom_id_assoc U.topIso _)
private theorem topIso_homOfLE {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : U.topIso.inv ≫
    (X.homOfLE h).appTop = X.presheaf.map (homOfLE h).op ≫ V.topIso.inv := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact (X.presheaf.map_comp _ _).symm.trans
    ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))
private theorem opens_ι_appTop_eq {X : Scheme.{u}} (U : X.Opens) : U.ι.appTop =
    X.presheaf.map (homOfLE le_top).op ≫ U.topIso.inv := X.presheaf.map_comp _ _
private theorem bSec_opens_top {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (U : X.Opens) :
    bSec R (U.ι ≫ p) ⊤ = U.topIso.inv.hom.comp (bSec R p U) := by
  ext _; rw [bSec, baseScalarToSections_top]; unfold bSec baseScalarToSections
  rw [comp_appTop, opens_ι_appTop_eq]; rfl
private theorem appLE_res_eq {X Y : Scheme.{u}} (f : X ⟶ Y) {B B' : Y.Opens} {U W : X.Opens} (hBB :
    B' ≤ B) (hU : U ≤ f ⁻¹ᵁ B) (hW : W ≤ f ⁻¹ᵁ B') (hWU : W ≤ U) (s : Γ(Y, B)) :
    (X.presheaf.map (homOfLE hWU).op).hom ((f.appLE B U hU).hom s) =
    (f.appLE B' W hW).hom ((Y.presheaf.map (homOfLE hBB).op).hom s) := by
  change (f.appLE _ _ hU ≫ X.presheaf.map _).hom s = (Y.presheaf.map _ ≫ f.appLE _ W hW).hom s
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
private theorem toSpecΓ_inj {X : Scheme.{u}} {A : CommRingCat.{u}} {φ₁ φ₂ : A ⟶ Γ(X, ⊤)}
    (h : X.toSpecΓ ≫ Spec.map φ₁ = X.toSpecΓ ≫ Spec.map φ₂) : φ₁ = φ₂ := by
  simpa only [comp_appTop, Scheme.toSpecΓ_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Iso.inv_hom_id, comp_id] using congrArg (fun f : X ⟶ Spec A ↦ (ΓSpecIso A).inv ≫ f.appTop) h
private abbrev awayRatio (N : ℕ) (i a : Fin N) : Away (symHom R N) (projCoord R N i) := Away.mk
    (symHom R N) (projCoord_mem R N i) 1 (projCoord R N a) (by simpa using projCoord_mem R N a)
private theorem awayRatio_self (N : ℕ) (i : Fin N) : awayRatio R N i i = 1 := by
  apply val_injective; rw [Away.val_mk, val_one, ← Localization.mk_one]
  exact mk_eq_mk_iff.mpr (r_of_eq (by simp))
/-- Regular coordinate ratio `X_a / X_i ∈ Γ(ℙ^{N-1}_R, D₊(X_i))` (`\label{def:pb-sbm-coord}`). -/
@[expose] def projCoordRatio (N : ℕ) (i a : Fin N) : Γ(projSpaceScheme R N, projBasicOpen R N i) :=
    (awayToSection (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) (projCoord R N i)).hom
    (Away.mk (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) (projCoord_mem R N i) 1
    (projCoord R N a) (by simpa using projCoord_mem R N a))
private theorem coordRatio_val (N : ℕ) (i a : Fin N) (x : projBasicOpen R N i) :
    ((projCoordRatio R N i a).1 x).val = Localization.mk (projCoord R N a) ⟨projCoord R N i, x.2⟩ :=
  (Proj.val_awayToSection_mk_apply (projCoord_mem R N i) 1 (projCoord R N a)
    (by simpa using projCoord_mem R N a) x).trans (by congr 1; exact Subtype.ext (pow_one _))
/-- Diagonal coordinate ratio `X_i / X_i = 1` (`\label{def:pb-sbm-coord}`). -/
@[simp] theorem projCoordRatio_self (N : ℕ) (i : Fin N) : projCoordRatio R N i i = 1 := by
  change (awayToSection _ _).hom (awayRatio R N i i) = 1; rw [awayRatio_self, map_one]
/-- Identification of `projO1TransitionUnit` with `projCoordRatio` (`\label{def:pb-sbm-coord}`). -/
@[simp] theorem projO1TransitionUnit_coe_val (N : ℕ) (i j : Fin N) : (projO1TransitionUnit R N i j :
    Γ(projSpaceScheme R N, projBasicOpen R N i ⊓ projBasicOpen R N j)) = ((projSpaceScheme R
    N).presheaf.map (homOfLE inf_le_left).op).hom (projCoordRatio R N i j) := by
  apply Subtype.ext; funext x; apply val_injective
  exact (Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val _ _ x).trans
    (coordRatio_val R N i j ⟨x.1, x.2.1⟩).symm
private theorem coordRatio_mul_inf (N : ℕ) (i j a : Fin N) : ((projSpaceScheme R N).presheaf.map
    (homOfLE inf_le_left).op).hom (projCoordRatio R N i j) * ((projSpaceScheme R N).presheaf.map
    (homOfLE inf_le_right).op).hom (projCoordRatio R N j a) = ((projSpaceScheme R N).presheaf.map
    (homOfLE inf_le_left).op).hom (projCoordRatio R N i a) := by
  apply Subtype.ext; funext x; apply val_injective
  change ((projCoordRatio R N i j).1 ⟨x.1, x.2.1⟩ * (projCoordRatio R N j a).1 ⟨x.1, x.2.2⟩).val = _
  rw [val_mul]; have := x.1.isPrime
  refine (congrArg₂ (· * ·) (coordRatio_val R N i j ⟨x.1, x.2.1⟩) (coordRatio_val R N j a ⟨x.1,
    x.2.2⟩)).trans ((Localization.mk_mul _ _ _ _).trans (Eq.trans (mk_eq_mk_iff.mpr (r_of_eq (by
    change projCoord R N i * (projCoord R N j * projCoord R N a) =
      (projCoord R N i * projCoord R N j) * projCoord R N a; ring)))
    (coordRatio_val R N i a ⟨x.1, x.2.1⟩).symm))
private theorem toSpecΓ_opens_eq {X : Scheme.{u}} (U : X.Opens) : U.toScheme.toSpecΓ ≫ Spec.map
    U.topIso.inv = U.toSpecΓ := rfl
private theorem basicOpenToSpec_eq {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) : (Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (awayToSection 𝒜 f)
    = Proj.basicOpenToSpec 𝒜 f := rfl
private theorem awayToSec_fromZero (N : ℕ) (i : Fin N) (r : R) : (awayToSection (symHom R N)
    (projCoord R N i)).hom (fromZeroRingHom (symHom R N) (.powers (projCoord R N i)) (algebraMap R
    (symHom R N 0) r)) = bSec R (projSpaceToSpec R N) (projBasicOpen R N i) r := by
  have hp := (projSpaceToSpec_eq R N).trans (projToSpec_def R (Fin N → R))
  change _ = bSec R (projSpaceToSpec R N) (projBasicOpen R N i) r; rw [hp]
  exact (congr_hom (show (ΓSpecIso (.of R)).inv ≫ (Proj.toSpecZero (symHom R N) ≫ Spec.map
    (CommRingCat.ofHom (algebraMap R (symHom R N 0)))).appTop ≫ (Proj (symHom R N)).presheaf.map
    (homOfLE (le_top : Proj.basicOpen (symHom R N) (projCoord R N i) ≤ ⊤)).op = CommRingCat.ofHom
    (algebraMap R _) ≫ CommRingCat.ofHom (fromZeroRingHom (symHom R N) _) ≫ awayToSection (symHom R
    N) (projCoord R N i) by rw [comp_appTop, assoc, show (Proj.toSpecZero (symHom R N)).appTop ≫
      (Proj _).presheaf.map (homOfLE le_top).op = (Proj.toSpecZero _).appLE ⊤ _ le_top by
        simp [Scheme.Hom.appTop, Scheme.Hom.appLE],
      Proj.toSpecZero_appLE_basicOpen _ (projCoord_mem R N i) one_pos,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]) r).symm
private theorem away_gen_ratios (N : ℕ) (i : Fin N) :
    let _ : Algebra R (Away (symHom R N) (projCoord R N i)) := ((fromZeroRingHom (symHom R N)
      (.powers (projCoord R N i))).comp (algebraMap R (symHom R N 0))).toAlgebra
    Algebra.adjoin R (Set.range fun a : Fin N ↦ awayRatio R N i a) = ⊤ := by
  intro _; let c := projCoord R N i; set S := Algebra.adjoin R (Set.range (awayRatio R N i))
  refine top_unique fun x _ ↦ ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (symHom R N) (projCoord_mem R N i) x
  let ψ : SAlg R N →+* S := symCoordHom R (algebraMap R S)
    (fun b ↦ ⟨awayRatio R N i b, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  suffices S.val (ψ a) = Away.mk (symHom R N) (projCoord_mem R N i) n a ha from this ▸ (ψ a).2
  apply val_injective; rw [Away.val_mk]; let L := Localization.Away c
  let _ : Algebra R L := ((algebraMap (SAlg R N) L).comp (algebraMap R _)).toAlgebra
  have hmk z : algebraMap (SAlg R N) L z = Localization.mk z 1 := (mk_one_eq_algebraMap z).symm
  have hscale := algHom_pow_scale R
    ({ toRingHom := (algebraMap _ L).comp (S.val.toRingHom.comp ψ), commutes' := fun r ↦ by
        change (S.val (ψ (algebraMap R _ r))).val = _
        rw [symCoordHom_algebraMap]; exact mk_one_eq_algebraMap _ } : _ →ₐ[R] L)
    ({ toRingHom := algebraMap (SAlg R N) L, commutes' := fun _ ↦ rfl } : _ →ₐ[R] L)
    (algebraMap _ L c) (fun b ↦ by
      change algebraMap _ L (projCoord R N b) = _ * (S.val (ψ (projCoord R N b))).val
      rw [symCoordHom_projCoord]; change _ = _ * (Away.mk (symHom R N) (projCoord_mem R N i) 1 _
        _).val; rw [Away.val_mk, hmk, hmk, Localization.mk_mul]
      exact mk_eq_mk_iff.mpr (r_of_eq (by simp [c]))) ha
  rw [show n • (1 : ℕ) = n from mul_one n] at hscale
  apply (IsLocalization.map_units (M := .powers c) L ⟨c ^ n, n, rfl⟩).mul_left_cancel
  change algebraMap _ L (c ^ n) * _ = _; rw [map_pow]; refine hscale.symm.trans ?_
  change algebraMap _ L a = (algebraMap _ L c) ^ n * _; rw [← map_pow, hmk, hmk,
    Localization.mk_mul]; exact (mk_eq_mk_iff.mpr (r_of_eq (by simp [c, mul_comm]))).symm
private theorem appLE_coordRatio {X : Scheme.{u}} {N : ℕ} (g : X ⟶ projSpaceScheme R N) (W :
    X.Opens) (q₀ q' : Fin N) (hWq : W ≤ g ⁻¹ᵁ projBasicOpen R N q₀) (f : SAlg R N →+* Γ(W.toScheme,
    ⊤)) (hf : (HomogeneousIdeal.irrelevant (symHom R N)).toIdeal.map f = ⊤) (hrep :
    fromOfGlobalSections (symHom R N) f hf = W.ι ≫ g) (hfu : IsUnit (f (projCoord R N q₀))) :
    W.topIso.inv.hom ((g.appLE (projBasicOpen R N q₀) W hWq).hom (projCoordRatio R N q₀ q')) =
    (↑hfu.unit⁻¹ : Γ(W.toScheme, ⊤)) * f (projCoord R N q') := by
  let B := Proj.basicOpen (symHom R N) (projCoord R N q₀); have hWq' : W ≤ g ⁻¹ᵁ B := hWq
  have haway : awayToSection (symHom R N) (projCoord R N q₀) ≫ g.appLE B W hWq' ≫ W.topIso.inv =
      CommRingCat.ofHom (Away.lift (symHom R N) f hfu) := toSpecΓ_inj <| by
    rw [← cancel_mono (awayι (symHom R N) _ (projCoord_mem R N q₀) one_pos), Spec.map_comp,
      Spec.map_comp, ← assoc, ← assoc, show (W.toScheme.toSpecΓ ≫ Spec.map W.topIso.inv) ≫ Spec.map
      (g.appLE B W hWq') = g.resLE B W hWq' ≫ B.toSpecΓ from Scheme.Opens.toSpecΓ_SpecMap_appLE g B
      W hWq', assoc, assoc, show g.resLE B W hWq' ≫ B.toSpecΓ ≫ Spec.map (awayToSection (symHom R N)
      _) ≫ awayι (symHom R N) _ (projCoord_mem R N q₀) one_pos = W.ι ≫ g by
        rw [← basicOpenIsoSpec_inv_ι (symHom R N) _ (projCoord_mem R N q₀) one_pos, ← assoc
          B.toSpecΓ, basicOpenToSpec_eq, ← basicOpenIsoSpec_hom (symHom R N) _ (projCoord_mem R N
          q₀) one_pos, Iso.hom_inv_id_assoc, resLE_comp_ι], ← hrep,
      fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := symHom R N) f hf one_pos (projCoord_mem R N q₀)
        hfu, assoc]
  change W.topIso.inv.hom ((g.appLE _ W _).hom ((awayToSection _ _).hom _)) = _
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, Away.lift_mk,
    pow_one, mul_comm] using congr_hom haway (awayRatio R N q₀ q')
private theorem fromGS_ratio_ι (N : ℕ) (i : Fin N) :
    let B := Proj.basicOpen (symHom R N) (projCoord R N i)
    let f : SAlg R N →+* Γ(B.toScheme, ⊤) := symCoordHom R (B.topIso.inv.hom.comp (bSec R
      (projSpaceToSpec R N) B)) (fun a ↦ B.topIso.inv.hom ((awayToSection (symHom R N) (projCoord R
      N i)).hom (awayRatio R N i a)))
    fromOfGlobalSections (symHom R N) f (mapIrrel R _ _ (eq_top_of_isUnit_mem _ (subset_span ⟨i,
        rfl⟩) (by dsimp; rw [awayRatio_self, map_one, map_one]; exact isUnit_one))) = B.ι := by
  intro B f; let c := projCoord R N i; have hf1 : f c = 1 := by
    rw [show f c = B.topIso.inv.hom ((awayToSection (symHom R N) c).hom (awayRatio R N i i)) from
      symCoordHom_projCoord R _ _ i, awayRatio_self, map_one, map_one]
  have hu : IsUnit (f c) := hf1 ▸ isUnit_one
  have hinv1 : (↑hu.unit⁻¹ : Γ(B.toScheme, ⊤)) = 1 :=
    congrArg Units.val (inv_eq_one.mpr (Units.ext hf1))
  let _ : Algebra R (Away (symHom R N) c) :=
    ((fromZeroRingHom (symHom R N) (.powers c)).comp (algebraMap R (symHom R N 0))).toAlgebra
  have hEq : CommRingCat.ofHom (Away.lift (symHom R N) f hu) = awayToSection (symHom R N) c ≫
      B.topIso.inv := CommRingCat.hom_ext <| RingHom.ext fun x ↦ (Algebra.adjoin_le (S := ({
      RingHom.eqLocus (Away.lift (symHom R N) f hu) (awayToSection (symHom R N) c ≫
        B.topIso.inv).hom with
      algebraMap_mem' := fun r ↦ by
        change Away.lift (symHom R N) f hu (algebraMap (symHom R N 0) _ (algebraMap R _ r)) =
          B.topIso.inv.hom ((awayToSection (symHom R N) _).hom (fromZeroRingHom (symHom R N) _
          (algebraMap R (symHom R N 0) r)))
        rw [Away.lift_algebraMap, awayToSec_fromZero]; exact symCoordHom_algebraMap R _ _ r } :
      Subalgebra R _)) (by
      rintro _ ⟨a, rfl⟩; change Away.lift (symHom R N) f hu (awayRatio R N i a) = _
      rw [Away.lift_mk, pow_one, hinv1, mul_one]; exact symCoordHom_projCoord R _ _ a))
    ((away_gen_ratios R N i).symm ▸ Algebra.mem_top)
  rw [fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := symHom R N) f _ one_pos (projCoord_mem R N i)
    hu, ← basicOpenIsoSpec_inv_ι (symHom R N) c (projCoord_mem R N i) one_pos, hEq, Spec.map_comp,
    assoc, ← assoc, toSpecΓ_opens_eq, ← assoc, basicOpenToSpec_eq, ← basicOpenIsoSpec_hom (symHom R
    N) c (projCoord_mem R N i) one_pos, Iso.hom_inv_id_assoc]
private theorem fromGS_appLE {X : Scheme.{u}} {pX : X ⟶ Spec (.of R)} {N : ℕ} (g : X ⟶
    projSpaceScheme R N) (hg : g ≫ projSpaceToSpec R N = pX) (i : Fin N) (U : X.Opens)
    (hU : U ≤ g ⁻¹ᵁ projBasicOpen R N i) :
    let y a := U.topIso.inv.hom ((g.appLE (projBasicOpen R N i) U hU).hom (projCoordRatio R N i a))
    ∃ hspan : Ideal.span (Set.range y) = ⊤, fromOfGlobalSections (symHom R N) (symCoordHom R (bSec R
        (U.ι ≫ pX) ⊤) y) (mapIrrel R _ y hspan) = U.ι ≫ g := by
  intro y; refine ⟨eq_top_of_isUnit_mem _ (subset_span ⟨i, rfl⟩) (by
    dsimp [y]; rw [projCoordRatio_self, map_one, map_one]; exact isUnit_one), ?_⟩
  let B := Proj.basicOpen (symHom R N) (projCoord R N i); have hUB : U ≤ g ⁻¹ᵁ B := hU
  have hres := resLE_comp_ι g hUB
  rw [← fromGS_ratio_ι R N i, fromOfGlobalSections_naturality] at hres
  rw [← hres]; congr 1; refine symRingHom_ext R (fun r ↦ by
    rw [RingHom.comp_apply, symCoordHom_algebraMap, symCoordHom_algebraMap, ← bSec_opens_top]
    exact (bSec_appTop_apply R (g.resLE B U hUB) (by rw [resLE_comp_ι_assoc, hg]) r).symm)
    (fun a ↦ by rw [RingHom.comp_apply, symCoordHom_projCoord, symCoordHom_projCoord]
                exact (congr_hom (topIso_resLE g hUB) (projCoordRatio R N i a)).symm)
private theorem fromGS_preimage_coord {X : Scheme.{u}} {N : ℕ} (φ : R →+* Γ(X, ⊤)) (w : Fin N →
    Γ(X, ⊤)) (hw : Ideal.span (Set.range w) = ⊤) (k : Fin N) : fromOfGlobalSections (symHom R N)
    (symCoordHom R φ w) (mapIrrel R _ w hw) ⁻¹ᵁ projBasicOpen R N k = X.basicOpen (w k) := by
  rw [projBasicOpen_eq, fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos (projCoord_mem R N k),
    symCoordHom_projCoord]
private theorem fromGS_glAct {X : Scheme.{u}} {N : ℕ} (φ : R →+* Γ(X, ⊤)) (y : Fin N → Γ(X, ⊤))
    (hspan : Ideal.span (Set.range y) = ⊤) (g : GL (Fin N) R) : fromOfGlobalSections (symHom R N)
    (symCoordHom R φ (fun a ↦ ∑ k, φ (g⁻¹.1 k a) * y k)) (mapIrrel R _ _ (span_matMul_eq_top R φ g⁻¹
    y hspan)) = fromOfGlobalSections (symHom R N) (symCoordHom R φ y) (mapIrrel R _ y hspan) ≫
    (glProjAction R N g).asIso.hom := by
  rw [glProjAction_hom_eq, fromOfGlobalSections_map]; congr 1
  exact (symCoordHom_matAction R φ y g⁻¹).symm
/-- Product `ℙ^{N₁-1}_R ×_{Spec R} ℙ^{N₂-1}_R` over `Spec R` (`\label{def:pb-sbm-prod}`). -/
abbrev projProdScheme (N₁ N₂ : ℕ) : Scheme.{u} := pullback (projSpaceToSpec R N₁) (projSpaceToSpec R
  N₂)
/-- First projection `ℙ^{N₁-1}_R ×_R ℙ^{N₂-1}_R ⟶ ℙ^{N₁-1}_R` (`\label{def:pb-sbm-prod}`). -/
@[expose] def projProdFst (N₁ N₂ : ℕ) : projProdScheme R N₁ N₂ ⟶ projSpaceScheme R N₁ :=
  pullback.fst _ _
/-- Second projection `ℙ^{N₁-1}_R ×_R ℙ^{N₂-1}_R ⟶ ℙ^{N₂-1}_R` (`\label{def:pb-sbm-prod}`). -/
@[expose] def projProdSnd (N₁ N₂ : ℕ) : projProdScheme R N₁ N₂ ⟶ projSpaceScheme R N₂ :=
  pullback.snd _ _
/-- Structural morphism `projProdScheme R N₁ N₂ ⟶ Spec R` (`\label{def:pb-sbm-prod}`). -/
@[expose] def projProdToSpec (N₁ N₂ : ℕ) : projProdScheme R N₁ N₂ ⟶ Spec (.of R) :=
  projProdFst R N₁ N₂ ≫ projSpaceToSpec R N₁
/-- Compatibility of `projProdSnd` with `projProdToSpec` (`\label{def:pb-sbm-prod}`). -/
@[reassoc (attr := simp)] theorem projProdSnd_comp_projSpaceToSpec (N₁ N₂ : ℕ) :
    projProdSnd R N₁ N₂ ≫ projSpaceToSpec R N₂ = projProdToSpec R N₁ N₂ := pullback.condition.symm
/-- Componentwise `GL_{N₁} × GL_{N₂}`-action on `projProdScheme` (`\label{def:pb-sbm-prod}`). -/
@[expose] def prodProjAction (N₁ N₂ : ℕ) : GL (Fin N₁) R × GL (Fin N₂) R →* Aut (projProdScheme R N₁
    N₂) where
  toFun g := .of
    { hom := pullback.map (projSpaceToSpec R N₁) (projSpaceToSpec R N₂) _ _ (glProjAction R N₁
        g.1).asIso.hom (glProjAction R N₂ g.2).asIso.hom (𝟙 _) (by simp) (by simp)
      inv := pullback.map (projSpaceToSpec R N₁) (projSpaceToSpec R N₂) _ _ (glProjAction R N₁
        g.1).asIso.inv (glProjAction R N₂ g.2).asIso.inv (𝟙 _) (by simp) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  map_one' := by apply Aut.ext; apply Iso.ext; apply pullback.hom_ext <;> simp
  map_mul' _ _ := by apply Aut.ext; apply Iso.ext; apply pullback.hom_ext <;> simp [Aut.mul_asIso]
/-- First projection equivariance of `prodProjAction` (`\label{def:pb-sbm-prod}`). -/
@[reassoc (attr := simp)] theorem prodProjAction_hom_fst (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin
    N₂) R) : (prodProjAction R N₁ N₂ g).asIso.hom ≫ projProdFst R N₁ N₂ = projProdFst R N₁ N₂ ≫
    (glProjAction R N₁ g.1).asIso.hom := pullback.lift_fst _ _ _
/-- Second projection equivariance of `prodProjAction` (`\label{def:pb-sbm-prod}`). -/
@[reassoc (attr := simp)] theorem prodProjAction_hom_snd (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin
    N₂) R) : (prodProjAction R N₁ N₂ g).asIso.hom ≫ projProdSnd R N₁ N₂ = projProdSnd R N₁ N₂ ≫
    (glProjAction R N₂ g.2).asIso.hom := pullback.lift_snd _ _ _
/-- `prodProjAction` preserves `projProdToSpec` (`\label{def:pb-sbm-prod}`). -/
@[reassoc (attr := simp)] theorem prodProjAction_hom_toSpec (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin
    N₂) R) : (prodProjAction R N₁ N₂ g).asIso.hom ≫ projProdToSpec R N₁ N₂ = projProdToSpec R N₁ N₂
    := by unfold projProdToSpec; rw [← assoc, prodProjAction_hom_fst, assoc,
            glProjAction_hom_projSpaceToSpec]
/-- Standard affine product chart `U_{i, j}` (`\label{def:pb-sbm-segre}`). -/
abbrev segreChart (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : (projProdScheme R N₁ N₂).Opens :=
  projProdFst R N₁ N₂ ⁻¹ᵁ projBasicOpen R N₁ i ⊓ projProdSnd R N₁ N₂ ⁻¹ᵁ projBasicOpen R N₂ j
/-- The standard product charts cover `projProdScheme` (`\label{lem:pb-sbm-segre-cover}`). -/
theorem iSup_segreChart_eq_top (N₁ N₂ : ℕ) :
    ⨆ p : Fin N₁ × Fin N₂, segreChart R N₁ N₂ p.1 p.2 = ⊤ := top_unique fun _ _ ↦ by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_projBasicOpen_eq_top R N₁).ge (Set.mem_univ _))
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((iSup_projBasicOpen_eq_top R N₂).ge (Set.mem_univ _))
  exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
/-- Open cover by the standard product charts `segreChart` (`\label{def:pb-sbm-segre}`). -/
@[expose] def segreChartOpenCover (N₁ N₂ : ℕ) : (projProdScheme R N₁ N₂).OpenCover :=
  (projProdScheme R N₁ N₂).openCoverOfIsOpenCover (fun p : Fin N₁ × Fin N₂ ↦ segreChart R N₁ N₂ p.1
    p.2) (TopologicalSpace.IsOpenCover.mk (iSup_segreChart_eq_top R N₁ N₂))
/-- Isomorphism `segreChart i j ≅ D₊(Y_i) ×_R D₊(Z_j)` (`\label{lem:pb-sbm-segre-cover}`). -/
def segreChartIsoPullback (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : (segreChart R N₁ N₂ i j).toScheme
    ≅ pullback ((projBasicOpen R N₁ i).ι ≫ projSpaceToSpec R N₁) ((projBasicOpen R N₂ j).ι ≫
    projSpaceToSpec R N₂) :=
  let U := segreChart R N₁ N₂ i j; let B₁ := projBasicOpen R N₁ i; let B₂ := projBasicOpen R N₂ j
  let π₁ := projProdFst R N₁ N₂; let π₂ := projProdSnd R N₁ N₂
  let h₁ := π₁.resLE B₁ U inf_le_left; let h₂ := π₂.resLE B₂ U inf_le_right
  let gInv : pullback (B₁.ι ≫ projSpaceToSpec R N₁) (B₂.ι ≫ projSpaceToSpec R N₂) ⟶ projProdScheme R
    N₁ N₂ := pullback.lift (pullback.fst _ _ ≫ B₁.ι) (pullback.snd _ _ ≫ B₂.ι) (by
      rw [assoc, assoc, pullback.condition])
  have hfst : gInv ≫ π₁ = pullback.fst _ _ ≫ B₁.ι := pullback.lift_fst _ _ _
  have hsnd : gInv ≫ π₂ = pullback.snd _ _ ≫ B₂.ι := pullback.lift_snd _ _ _
  let gLift : pullback (B₁.ι ≫ projSpaceToSpec R N₁) (B₂.ι ≫ projSpaceToSpec R N₂) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι gInv (by
      rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]
      exact ⟨by change (gInv ≫ π₁).base x ∈ (B₁ : Set _); rw [hfst, ← B₁.range_ι]; exact ⟨_, rfl⟩,
        by change (gInv ≫ π₂).base x ∈ (B₂ : Set _); rw [hsnd, ← B₂.range_ι]; exact ⟨_, rfl⟩⟩)
  have hLift : gLift ≫ U.ι = gInv := IsOpenImmersion.lift_fac _ _ _
  { hom := pullback.lift h₁ h₂ (by
      rw [resLE_comp_ι_assoc, resLE_comp_ι_assoc]
      exact congrArg (U.ι ≫ ·) (projProdSnd_comp_projSpaceToSpec R N₁ N₂).symm), inv := gLift
    hom_inv_id := by
      rw [← cancel_mono U.ι, id_comp, assoc, hLift]; apply pullback.hom_ext
      · change (pullback.lift h₁ h₂ _ ≫ gInv) ≫ π₁ = _; rw [assoc, hfst, pullback.lift_fst_assoc,
          resLE_comp_ι]; rfl
      · change (pullback.lift h₁ h₂ _ ≫ gInv) ≫ π₂ = _; rw [assoc, hsnd, pullback.lift_snd_assoc,
          resLE_comp_ι]; rfl
    inv_hom_id := by apply pullback.hom_ext
                     · rw [id_comp, assoc, pullback.lift_fst, ← cancel_mono B₁.ι, assoc,
                         resLE_comp_ι, ← assoc, hLift]; exact hfst
                     · rw [id_comp, assoc, pullback.lift_snd, ← cancel_mono B₂.ι, assoc,
                         resLE_comp_ι, ← assoc, hLift]; exact hsnd }
/-- Every standard product chart `segreChart` is affine (`\label{lem:pb-sbm-segre-cover}`). -/
theorem isAffineOpen_segreChart (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : IsAffineOpen (segreChart R
    N₁ N₂ i j) :=
  have : IsAffine (projBasicOpen R N₁ i).toScheme := isAffineOpen_projBasicOpen R N₁ i
  have : IsAffine (projBasicOpen R N₂ j).toScheme := isAffineOpen_projBasicOpen R N₂ j
  IsAffine.of_isIso (segreChartIsoPullback R N₁ N₂ i j).hom
/-- Local Segre coordinates `x_{a,b}` on `U_{i, j}` (`\label{def:pb-sbm-segre}`). -/
@[expose] def segreChartCoords (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : Fin (N₁ * N₂) →
    Γ(projProdScheme R N₁ N₂, segreChart R N₁ N₂ i j) := fun k ↦
  ((projProdFst R N₁ N₂).appLE (projBasicOpen R N₁ i) (segreChart R N₁ N₂ i j) inf_le_left).hom
    (projCoordRatio R N₁ i (finProdFinEquiv.symm k).1) * ((projProdSnd R N₁ N₂).appLE
    (projBasicOpen R N₂ j) (segreChart R N₁ N₂ i j) inf_le_right).hom (projCoordRatio R N₂ j
    (finProdFinEquiv.symm k).2)
/-- Evaluation of `segreChartCoords` on a pair index `(a, b)` (`\label{def:pb-sbm-segre}`). -/
@[simp] theorem segreChartCoords_apply (N₁ N₂ : ℕ) (i a : Fin N₁) (j b : Fin N₂) : segreChartCoords
    R N₁ N₂ i j (finProdFinEquiv (a, b)) = ((projProdFst R N₁ N₂).appLE (projBasicOpen R N₁ i)
    (segreChart R N₁ N₂ i j) inf_le_left).hom (projCoordRatio R N₁ i a) * ((projProdSnd R N₁
    N₂).appLE (projBasicOpen R N₂ j) (segreChart R N₁ N₂ i j) inf_le_right).hom (projCoordRatio R
    N₂ j b) := by simp [segreChartCoords]
/-- Diagonal normalization of `segreChartCoords` (`\label{def:pb-sbm-segre}`). -/
theorem segreChartCoords_diag (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : segreChartCoords R N₁
    N₂ i j (finProdFinEquiv (i, j)) = 1 := by
  rw [segreChartCoords_apply, projCoordRatio_self, projCoordRatio_self, map_one, map_one, mul_one]
/-- Ring homomorphism `Sym_R(R^{N₁*N₂}) →+* Γ(U_{i, j}, ⊤)` (`\label{def:pb-sbm-segre}`). -/
@[expose] def segreChartCoordHom (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : _root_.SymmetricAlgebra R
    (Fin (N₁ * N₂) → R) →+* Γ((segreChart R N₁ N₂ i j).toScheme, ⊤) := symCoordHom R ((segreChart R
    N₁ N₂ i j).topIso.inv.hom.comp (baseScalarToSections R (projProdToSpec R N₁ N₂) (segreChart R N₁
    N₂ i j))) (fun k ↦ (segreChart R N₁ N₂ i j).topIso.inv.hom (segreChartCoords R N₁ N₂ i j k))
/-- Local Segre morphism `U_{i, j} ⟶ ℙ^{N₁*N₂-1}_R` (`\label{def:pb-sbm-segre}`). -/
@[expose] def segreLocalMap (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : (segreChart R N₁ N₂ i
    j).toScheme ⟶ projSpaceScheme R (N₁ * N₂) := fromOfGlobalSections
    (SymmetricAlgebra.homogeneousSubmodule R (Fin (N₁ * N₂) → R)) (segreChartCoordHom R N₁ N₂ i j)
    (by exact mapIrrel R _ _ (eq_top_of_isUnit_mem _ (subset_span ⟨finProdFinEquiv (i, j), rfl⟩)
      (by dsimp; rw [segreChartCoords_diag, map_one]; exact isUnit_one)))
/-- **The Equivariant Segre Morphism** `σ` (`\label{def:pb-sbm-segre}`). -/
@[expose] def segreMap (N₁ N₂ : ℕ) : projProdScheme R N₁ N₂ ⟶ projSpaceScheme R (N₁ * N₂) :=
  (segreChartOpenCover R N₁ N₂).glueMorphisms (fun p ↦ segreLocalMap R N₁ N₂ p.1 p.2) (fun p q ↦ by
    let P := projProdScheme R N₁ N₂; let π₁ := projProdFst R N₁ N₂; let π₂ := projProdSnd R N₁ N₂
    let U₁ := segreChart R N₁ N₂ p.1 p.2; let U₂ := segreChart R N₁ N₂ q.1 q.2; let W := U₁ ⊓ U₂
    change pullback.fst U₁.ι U₂.ι ≫ _ = pullback.snd U₁.ι U₂.ι ≫ _
    let e := (isPullback_opens_inf U₁ U₂).isoPullback.symm
    rw [← cancel_epi e.inv, ← assoc, show e.inv ≫ pullback.fst U₁.ι U₂.ι =
        P.homOfLE (inf_le_left : W ≤ U₁) by simp [e]; rfl, ← assoc, show e.inv ≫
        pullback.snd U₁.ι U₂.ι = P.homOfLE (inf_le_right : W ≤ U₂) by simp [e]; rfl]
    let hW1 : W ≤ π₁ ⁻¹ᵁ (projBasicOpen R N₁ q.1 ⊓ projBasicOpen R N₁ p.1) :=
      le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left)
    let hW2 : W ≤ π₂ ⁻¹ᵁ (projBasicOpen R N₂ q.2 ⊓ projBasicOpen R N₂ p.2) :=
      le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)
    let φ₁ := (π₁.appLE _ W hW1).hom; let φ₂ := (π₂.appLE _ W hW2).hom
    let c : Γ(P, W)ˣ := Units.map φ₁.toMonoidHom (projO1TransitionUnit R N₁ q.1 p.1) *
      Units.map φ₂.toMonoidHom (projO1TransitionUnit R N₂ q.2 p.2)
    unfold segreLocalMap; rw [fromOfGlobalSections_naturality, fromOfGlobalSections_naturality]
    let cW : Γ(W.toScheme, ⊤)ˣ := Units.map W.topIso.inv.hom.toMonoidHom c
    refine (fromOfGlobalSections_eq_of_unit_rescaling (symHom R (N₁ * N₂)) _ _ cW (fun _ _ ha ↦ ?_)
      _).symm
    have hside : ∀ i j (hWU : W ≤ segreChart R N₁ N₂ i j), (P.homOfLE hWU).appTop.hom.comp
      (segreChartCoordHom R N₁ N₂ i j) = symCoordHom R (bSec R (W.ι ≫ projProdToSpec R N₁ N₂) ⊤)
      (fun k ↦ W.topIso.inv.hom ((P.presheaf.map (homOfLE hWU).op).hom (segreChartCoords R N₁ N₂ i j
      k))) := fun i j hWU ↦ symRingHom_ext R (fun r ↦ by
        rw [RingHom.comp_apply, segreChartCoordHom, symCoordHom_algebraMap, symCoordHom_algebraMap,
          ← bSec_opens_top]; exact bSec_appTop_apply R (P.homOfLE hWU) (by simp) r)
      (fun k ↦ by rw [RingHom.comp_apply, segreChartCoordHom, symCoordHom_projCoord,
        symCoordHom_projCoord]; exact congr_hom (topIso_homOfLE hWU) _)
    rw [hside p.1 p.2 inf_le_left, hside q.1 q.2 inf_le_right, show (fun k ↦ W.topIso.inv.hom
      ((P.presheaf.map (homOfLE inf_le_right).op).hom (segreChartCoords R N₁ N₂ q.1 q.2 k))) = fun k
      ↦ (cW : Γ(W.toScheme, ⊤)) * W.topIso.inv.hom ((P.presheaf.map (homOfLE inf_le_left).op).hom
        (segreChartCoords R N₁ N₂ p.1 p.2 k)) by
        funext k; obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective k
        change W.topIso.inv.hom _ = W.topIso.inv.hom (c : Γ(P, W)) * _; rw [← map_mul]; congr 1
        rw [segreChartCoords_apply, segreChartCoords_apply, map_mul, map_mul,
          appLE_res_eq π₁ inf_le_left _ hW1 inf_le_right, appLE_res_eq π₁ inf_le_right _ hW1
          inf_le_left, appLE_res_eq π₂ inf_le_left _ hW2 inf_le_right, appLE_res_eq π₂ inf_le_right
          _ hW2 inf_le_left]
        have hm1 := congrArg φ₁ (coordRatio_mul_inf R N₁ q.1 p.1 a')
        have hm2 := congrArg φ₂ (coordRatio_mul_inf R N₂ q.2 p.2 b'); rw [map_mul] at hm1 hm2
        change _ = (φ₁ (projO1TransitionUnit R N₁ q.1 p.1 : _) *
          φ₂ (projO1TransitionUnit R N₂ q.2 p.2 : _)) * (_ * _)
        rw [projO1TransitionUnit_coe_val, projO1TransitionUnit_coe_val, ← hm1, ← hm2]; ring]
    exact symCoordHom_scale R _ _ (cW : Γ(W.toScheme, ⊤)) ha)
/-- Restriction of `segreMap R N₁ N₂` to `segreChart R N₁ N₂ i j` (`\label{def:pb-sbm-segre}`). -/
@[reassoc (attr := simp)] theorem segreChart_ι_comp_segreMap (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) :
    (segreChart R N₁ N₂ i j).ι ≫ segreMap R N₁ N₂ = segreLocalMap R N₁ N₂ i j :=
  (segreChartOpenCover R N₁ N₂).ι_glueMorphisms _ _ (i, j)
/-- `segreMap R N₁ N₂` is a morphism over `Spec R` (`\label{lem:pb-sbm-segre-props}`). -/
@[reassoc (attr := simp)] theorem segreMap_comp_projSpaceToSpec (N₁ N₂ : ℕ) : segreMap R N₁ N₂ ≫
    projSpaceToSpec R (N₁ * N₂) = projProdToSpec R N₁ N₂ := by
  refine (segreChartOpenCover R N₁ N₂).hom_ext _ _ fun ⟨i, j⟩ ↦ ?_; let U := segreChart R N₁ N₂ i j
  change U.ι ≫ segreMap R N₁ N₂ ≫ projSpaceToSpec R (N₁ * N₂) = U.ι ≫ projProdToSpec R N₁ N₂
  rw [← assoc, segreChart_ι_comp_segreMap, segreLocalMap, projSpaceToSpec_eq, projToSpec_def,
    ← assoc, fromOfGlobalSections_toSpecZero, assoc, ← Spec.map_comp, show CommRingCat.ofHom
    (algebraMap R _) ≫ CommRingCat.ofHom ((segreChartCoordHom R N₁ N₂ i j).comp (algebraMap (symHom
    R (N₁ * N₂) 0) _)) = (ΓSpecIso (.of R)).inv ≫ (U.ι ≫ projProdToSpec R N₁ N₂).appTop by
      apply CommRingCat.hom_ext; ext _; change segreChartCoordHom R N₁ N₂ i j (algebraMap R _ _) = _
      rw [segreChartCoordHom, symCoordHom_algebraMap, ← bSec_opens_top, bSec,
        baseScalarToSections_top],
    Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← Scheme.isoSpec_Spec_inv,
    Scheme.toSpecΓ_isoSpec_inv, comp_id]
/-- **Standard Preimage of Segre Charts** (`\label{lem:pb-sbm-segre-props}`). -/
@[simp] theorem segreMap_preimage_projBasicOpen (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂) : segreMap R
    N₁ N₂ ⁻¹ᵁ projBasicOpen R (N₁ * N₂) (finProdFinEquiv (i, j)) = segreChart R N₁ N₂ i j := by
  let q := finProdFinEquiv (i, j)
  have hproj : ∀ {X : Scheme.{u}} {pX : X ⟶ Spec (.of R)} {N : ℕ} (f : X ⟶ projSpaceScheme R N) (_ :
    f ≫ projSpaceToSpec R N = pX) (k a : Fin N) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ projBasicOpen R N k)
    (y : U.toScheme), y ∈ U.toScheme.basicOpen (U.topIso.inv.hom ((f.appLE (projBasicOpen R N k) U
    hU).hom (projCoordRatio R N k a))) → U.ι y ∈ f ⁻¹ᵁ projBasicOpen R N a := fun f hf k a U hU y hy
    ↦ by obtain ⟨hw, hrep⟩ := fromGS_appLE R f hf k U hU
         change y ∈ (U.ι ≫ f) ⁻¹ᵁ projBasicOpen R _ a
         rw [← hrep, fromGS_preimage_coord R _ _ hw]; exact hy
  have hspan_sc (a b) : Ideal.span (Set.range fun k ↦ (segreChart R N₁ N₂ a b).topIso.inv.hom
      (segreChartCoords R N₁ N₂ a b k)) = ⊤ := eq_top_of_isUnit_mem _ (subset_span
    ⟨finProdFinEquiv (a, b), rfl⟩) (by dsimp; rw [segreChartCoords_diag, map_one]; exact isUnit_one)
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨⟨p₁, p₂⟩, y, rfl⟩ := (segreChartOpenCover R N₁ N₂).exists_eq x
    have hy : y ∈ segreLocalMap R N₁ N₂ p₁ p₂ ⁻¹ᵁ projBasicOpen R (N₁ * N₂) q := by
      have h1 : ((segreChart R N₁ N₂ p₁ p₂).ι ≫ segreMap R N₁ N₂).base y ∈ projBasicOpen R _ q :=
        hx; rw [segreChart_ι_comp_segreMap] at h1; exact h1
    dsimp only [segreLocalMap, segreChartCoordHom] at hy
    rw [fromGS_preimage_coord R _ _ (hspan_sc p₁ p₂), segreChartCoords_apply, map_mul,
      Scheme.basicOpen_mul] at hy
    exact ⟨hproj (projProdFst R N₁ N₂) rfl p₁ i _ inf_le_left y hy.1, hproj (projProdSnd R N₁ N₂)
      (projProdSnd_comp_projSpaceToSpec R N₁ N₂) p₂ j _ inf_le_right y hy.2⟩
  · let y : (segreChart R N₁ N₂ i j).toScheme := ⟨x, hx⟩
    exact show ((segreChart R N₁ N₂ i j).ι ≫ segreMap R N₁ N₂).base y ∈ projBasicOpen R _ q by
      rw [segreChart_ι_comp_segreMap]; change y ∈ segreLocalMap R N₁ N₂ i j ⁻¹ᵁ projBasicOpen R _ q
      dsimp only [segreLocalMap, segreChartCoordHom]
      rw [fromGS_preimage_coord R _ _ (hspan_sc i j), segreChartCoords_diag, map_one,
        Scheme.basicOpen_of_isUnit _ isUnit_one]; trivial
private theorem segreMap_appLE_coordRatio (N₁ N₂ : ℕ) (i : Fin N₁) (j : Fin N₂)
    (k : Fin (N₁ * N₂)) : let U := segreChart R N₁ N₂ i j; let q := finProdFinEquiv (i, j)
    ((segreMap R N₁ N₂).appLE (projBasicOpen R (N₁ * N₂) q) U
      (segreMap_preimage_projBasicOpen R N₁ N₂ i j).ge).hom (projCoordRatio R (N₁ * N₂) q k) =
    segreChartCoords R N₁ N₂ i j k := by
  intro U q; apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  have hc1 : segreChartCoordHom R N₁ N₂ i j (projCoord R (N₁ * N₂) q) = 1 := by
    simp [segreChartCoordHom, q]
  have hu1 : IsUnit (segreChartCoordHom R N₁ N₂ i j (projCoord R (N₁ * N₂) q)) := hc1 ▸ isUnit_one
  rw [appLE_coordRatio R _ U _ _ _ _ _ (segreChart_ι_comp_segreMap R N₁ N₂ i j).symm hu1,
    congrArg Units.val (inv_eq_one.mpr (Units.ext hc1)), Units.val_one, one_mul, segreChartCoordHom,
    symCoordHom_projCoord]
private theorem mem_of_tensor_iso {A₁ A₂ B : Type u} [CommRing A₁] [CommRing A₂] [CommRing B]
    [Algebra R A₁] [Algebra R A₂] [Algebra R B] (ψ : TensorProduct R A₁ A₂ →+* B)
    (hsurj : Function.Surjective ψ) (S : Subalgebra R B)
    (hL_alg : ∀ r, ψ (algebraMap R A₁ r ⊗ₜ[R] 1) = algebraMap R B r)
    (hR_alg : ∀ r, ψ (1 ⊗ₜ[R] algebraMap R A₂ r) = algebraMap R B r)
    {s₁ : Set A₁} (hs₁ : Algebra.adjoin R s₁ = ⊤) (hm₁ : ∀ x ∈ s₁, ψ (x ⊗ₜ[R] 1) ∈ S)
    {s₂ : Set A₂} (hs₂ : Algebra.adjoin R s₂ = ⊤) (hm₂ : ∀ y ∈ s₂, ψ (1 ⊗ₜ[R] y) ∈ S)
    (b : B) : b ∈ S := by
  obtain ⟨t, rfl⟩ := hsurj b
  have hsub {A : Type u} [CommRing A] [Algebra R A] (ι : A →ₐ[R] B) {s : Set A}
      (hs : Algebra.adjoin R s = ⊤) (hm : ∀ a ∈ s, ι a ∈ S) (a : A) : ι a ∈ S :=
    (hs ▸ Algebra.adjoin_le_iff.mpr hm : (⊤ : Subalgebra R A) ≤ S.comap ι) Algebra.mem_top
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [show x ⊗ₜ[R] y = (x ⊗ₜ[R] (1 : A₂)) * ((1 : A₁) ⊗ₜ[R] y) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
    exact S.mul_mem (hsub ⟨ψ.comp Algebra.TensorProduct.includeLeftRingHom, hL_alg⟩ hs₁ hm₁ x)
      (hsub ⟨ψ.comp (Algebra.TensorProduct.includeRight : A₂ →ₐ[R] _).toRingHom, hR_alg⟩ hs₂ hm₂ y)
  | add _ _ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
/-- **The Segre Morphism Is a Closed Immersion** (`\label{thm:pb-sbm-segre-closed}`). -/
theorem isClosedImmersion_segreMap (N₁ N₂ : ℕ) : IsClosedImmersion (segreMap R N₁ N₂) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ ((Equiv.iSup_comp finProdFinEquiv).trans
    (iSup_projBasicOpen_eq_top R (N₁ * N₂))) fun ⟨i, j⟩ ↦ ?_
  rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_congr (e₁ := rfl) (e₂ :=
    segreMap_preimage_projBasicOpen R N₁ N₂ i j) (P := @IsClosedImmersion)]
  let q := finProdFinEquiv (i, j); let U := segreChart R N₁ N₂ i j; let σ := segreMap R N₁ N₂
  let B₁₂ := projBasicOpen R (N₁ * N₂) q
  have hpre : U ≤ σ ⁻¹ᵁ B₁₂ := (segreMap_preimage_projBasicOpen R N₁ N₂ i j).ge
  have : IsAffine U.toScheme := isAffineOpen_segreChart R N₁ N₂ i j
  have : IsAffine B₁₂.toScheme := isAffineOpen_projBasicOpen R (N₁ * N₂) q
  refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
  let c₁ := projCoord R N₁ i; let c₂ := projCoord R N₂ j
  let A₁ := Away (symHom R N₁) c₁; let A₂ := Away (symHom R N₂) c₂
  let _ : Algebra R A₁ := ((fromZeroRingHom (symHom R N₁) _).comp (algebraMap R _)).toAlgebra
  let _ : Algebra R A₂ := ((fromZeroRingHom (symHom R N₂) _).comp (algebraMap R _)).toAlgebra
  let _ : Algebra R Γ(U.toScheme, ⊤) := (bSec R (U.ι ≫ projProdToSpec R N₁ N₂) ⊤).toAlgebra
  let e₁ : (projBasicOpen R N₁ i).toScheme ≅ Spec (.of A₁) :=
    basicOpenIsoSpec (symHom R N₁) c₁ (projCoord_mem R N₁ i) one_pos
  let e₂ : (projBasicOpen R N₂ j).toScheme ≅ Spec (.of A₂) :=
    basicOpenIsoSpec (symHom R N₂) c₂ (projCoord_mem R N₂ j) one_pos
  have hB {N : ℕ} (k : Fin N) : (Proj.basicOpen (symHom R N) (projCoord R N k)).ι ≫
      projSpaceToSpec R N = (basicOpenIsoSpec (symHom R N) (projCoord R N k) (projCoord_mem R N k)
      one_pos).hom ≫ Spec.map (CommRingCat.ofHom ((fromZeroRingHom (symHom R N) _).comp
      (algebraMap R _))) := by
    rw [← Iso.inv_comp_eq]; exact (assoc _ _ _).symm.trans (by
      rw [basicOpenIsoSpec_inv_ι, projSpaceToSpec_eq, awayι_projToSpec])
  let eChart : U.toScheme ≅ Spec (.of (TensorProduct R A₁ A₂)) := segreChartIsoPullback R N₁ N₂ i j
    ≪≫ asIso (pullback.map _ _ _ _ e₁.hom e₂.hom (𝟙 _) (by rw [comp_id]; exact hB i)
      (by rw [comp_id]; exact hB j)) ≪≫ pullbackSpecIso R A₁ A₂
  let ψT : CommRingCat.of (TensorProduct R A₁ A₂) ⟶ Γ(U.toScheme, ⊤) :=
    (ΓSpecIso _).inv ≫ eChart.hom.appTop
  have heSpec : U.toScheme.toSpecΓ ≫ Spec.map ψT = eChart.hom := by
    dsimp only [ψT]; rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv, comp_id]
  have hside : ∀ {N : ℕ} (k : Fin N) (π : projProdScheme R N₁ N₂ ⟶ projSpaceScheme R N)
    (_ : π ≫ projSpaceToSpec R N = projProdToSpec R N₁ N₂) (hU : U ≤ π ⁻¹ᵁ projBasicOpen R N k)
    (incl : Away (symHom R N) (projCoord R N k) →+* TensorProduct R A₁ A₂),
    eChart.hom ≫ Spec.map (CommRingCat.ofHom incl) = π.resLE (projBasicOpen R N k) U hU ≫
    (basicOpenIsoSpec (symHom R N) _ (projCoord_mem R N k) one_pos).hom → (∀ x, ψT.hom (incl x) =
    U.topIso.inv.hom ((π.appLE (projBasicOpen R N k) U hU).hom ((awayToSection (symHom R N)
    (projCoord R N k)).hom x))) ∧ (∀ r, U.topIso.inv.hom ((π.appLE (projBasicOpen R N k) U hU).hom
    (bSec R (projSpaceToSpec R N) _ r)) = bSec R (U.ι ≫ projProdToSpec R N₁ N₂) ⊤ r) :=
    fun {N} k π hπ hU incl hecl ↦
    ⟨fun x ↦ congr_hom (show CommRingCat.ofHom incl ≫ ψT = awayToSection (symHom R N) (projCoord R
      N k) ≫ π.appLE (projBasicOpen R N k) U hU ≫ U.topIso.inv from toSpecΓ_inj (by
        rw [Spec.map_comp, ← assoc, heSpec, hecl, basicOpenIsoSpec_hom, ← basicOpenToSpec_eq]
        exact (Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc π (projBasicOpen R N k) U hU _).symm.trans
          (by rw [← toSpecΓ_opens_eq, assoc]; exact congrArg (U.toScheme.toSpecΓ ≫ ·)
                (((assoc _ _ _).symm.trans (congrArg (· ≫ _) (Spec.map_comp _ _).symm)).trans
                  (Spec.map_comp _ _).symm)))) x, fun r ↦ by
      change (π.appLE (projBasicOpen R N k) U hU ≫ U.topIso.inv).hom _ = _
      rw [← congr_hom (topIso_resLE π hU)]
      change (π.resLE _ U hU).appTop.hom (((projBasicOpen R N k).topIso.inv.hom.comp
        (bSec R (projSpaceToSpec R N) _)) r) = _
      rw [← bSec_opens_top]; exact bSec_appTop_apply R _ (by rw [resLE_comp_ι_assoc, hπ]) r⟩
  have hL := hside i (projProdFst R N₁ N₂) rfl inf_le_left Algebra.TensorProduct.includeLeftRingHom
    (by dsimp only [eChart]; rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, assoc, assoc,
          pullbackSpecIso_hom_fst, pullback.map, pullback.lift_fst, ← assoc]
        exact congrArg (· ≫ e₁.hom) (pullback.lift_fst _ _ _))
  have hR := hside j (projProdSnd R N₁ N₂) (projProdSnd_comp_projSpaceToSpec R N₁ N₂) inf_le_right
    (Algebra.TensorProduct.includeRight (R := R) (A := A₁) (B := A₂) : A₂ →+* _) (by
    dsimp only [eChart]; rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, assoc, assoc,
      pullbackSpecIso_hom_snd, pullback.map, pullback.lift_snd, ← assoc]
    exact congrArg (· ≫ e₂.hom) (pullback.lift_snd _ _ _))
  let res := σ.resLE B₁₂ U hpre
  let Ssub : Subalgebra R Γ(U.toScheme, ⊤) := { res.appTop.hom.range with
    algebraMap_mem' := fun r ↦ ⟨bSec R (B₁₂.ι ≫ projSpaceToSpec R (N₁ * N₂)) ⊤ r,
      bSec_appTop_apply R res (by rw [resLE_comp_ι_assoc, segreMap_comp_projSpaceToSpec]) r⟩ }
  have hcoord a b : U.topIso.inv.hom (segreChartCoords R N₁ N₂ i j (finProdFinEquiv (a, b))) ∈ Ssub
    := ⟨B₁₂.topIso.inv.hom (projCoordRatio R (N₁ * N₂) q (finProdFinEquiv (a, b))), by
      change (B₁₂.topIso.inv ≫ res.appTop).hom _ = _; rw [congr_hom (topIso_resLE σ hpre)]
      exact congrArg U.topIso.inv.hom (segreMap_appLE_coordRatio R N₁ N₂ i j _)⟩
  exact mem_of_tensor_iso R ψT.hom (fun s ↦ ⟨(ΓSpecIso _).hom.hom (eChart.inv.appTop.hom s), by
      change (eChart.inv.appTop ≫ (ΓSpecIso _).hom ≫ (ΓSpecIso _).inv ≫ eChart.hom.appTop).hom s = s
      rw [Iso.hom_inv_id_assoc, ← comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl⟩) Ssub
    (fun r ↦ (hL.1 _).trans ((congrArg (fun t ↦ U.topIso.inv.hom (((projProdFst R N₁ N₂).appLE
      (projBasicOpen R N₁ i) U inf_le_left).hom t)) (awayToSec_fromZero R N₁ i r)).trans (hL.2 r)))
    (fun r ↦ (hR.1 _).trans ((congrArg (fun t ↦ U.topIso.inv.hom (((projProdSnd R N₁ N₂).appLE
      (projBasicOpen R N₂ j) U inf_le_right).hom t)) (awayToSec_fromZero R N₂ j r)).trans (hR.2 r)))
    (away_gen_ratios R N₁ i) (by
      rintro _ ⟨a, rfl⟩; change ψT.hom (Algebra.TensorProduct.includeLeftRingHom _) ∈ Ssub
      rw [hL.1]; have hc := hcoord a j
      rw [segreChartCoords_apply, projCoordRatio_self, map_one, mul_one] at hc; exact hc)
    (away_gen_ratios R N₂ j) (by
      rintro _ ⟨b, rfl⟩; change ψT.hom ((Algebra.TensorProduct.includeRight (R := R) (A := A₁)
        (B := A₂) : A₂ →+* _) _) ∈ Ssub
      rw [hR.1]; have hc := hcoord i b
      rw [segreChartCoords_apply, projCoordRatio_self, map_one, one_mul] at hc; exact hc)
private theorem pb_comp_segre {U₀ : Scheme.{u}} {pU : U₀ ⟶ Spec (.of R)} (N₁ N₂ : ℕ) (f : U₀ ⟶
    projProdScheme R N₁ N₂) (hfSpec : f ≫ projProdToSpec R N₁ N₂ = pU) (y : Fin N₁ → Γ(U₀, ⊤))
    (hy_span : Ideal.span (Set.range y) = ⊤) (hy_rep : fromOfGlobalSections (symHom R N₁)
    (symCoordHom R (bSec R pU ⊤) y) (mapIrrel R _ y hy_span) = f ≫ projProdFst R N₁ N₂) (z : Fin N₂
    → Γ(U₀, ⊤)) (hz_span : Ideal.span (Set.range z) = ⊤) (hz_rep : fromOfGlobalSections (symHom R
    N₂) (symCoordHom R (bSec R pU ⊤) z) (mapIrrel R _ z hz_span) = f ≫ projProdSnd R N₁ N₂) :
    ∃ hspan : Ideal.span (Set.range fun k ↦
      y (finProdFinEquiv.symm k).1 * z (finProdFinEquiv.symm k).2) = ⊤,
    fromOfGlobalSections (symHom R (N₁ * N₂)) (symCoordHom R (bSec R pU ⊤) (fun k ↦
      y (finProdFinEquiv.symm k).1 * z (finProdFinEquiv.symm k).2)) (mapIrrel R _ _ hspan) =
    f ≫ segreMap R N₁ N₂ := by
  let φ := bSec R pU ⊤; let π₁ := projProdFst R N₁ N₂; let π₂ := projProdSnd R N₁ N₂
  let yz : Fin (N₁ * N₂) → Γ(U₀, ⊤) := fun k ↦
    y (finProdFinEquiv.symm k).1 * z (finProdFinEquiv.symm k).2
  have hspan : Ideal.span (Set.range yz) = ⊤ := by
    obtain ⟨ry, hry⟩ := mem_span_range_iff_exists_fun.mp (hy_span ▸ Submodule.mem_top (x := 1))
    obtain ⟨rz, hrz⟩ := mem_span_range_iff_exists_fun.mp (hz_span ▸ Submodule.mem_top (x := 1))
    rw [Ideal.eq_top_iff_one, show (1 : Γ(U₀, ⊤)) = ∑ p : Fin N₁ × Fin N₂, (ry p.1 * rz p.2) *
      (y p.1 * z p.2) by
      calc (1 : Γ(U₀, ⊤)) = (∑ i, ry i * y i) * (∑ j, rz j * z j) := by rw [hry, hrz, mul_one]
        _ = _ := by rw [sum_mul_sum, Fintype.sum_prod_type]
                    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
    exact Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (subset_span ⟨finProdFinEquiv p,
      by simp only [yz, Equiv.symm_apply_apply]⟩)
  refine ⟨hspan, ?_⟩
  let V (p : Fin N₁ × Fin N₂) : U₀.Opens := U₀.basicOpen (y p.1) ⊓ U₀.basicOpen (z p.2)
  have hcov : ⨆ p, V p = ⊤ := top_unique fun x _ ↦ by
    have hsp : ∀ {N : ℕ} (w : Fin N → Γ(U₀, ⊤)), Ideal.span (Set.range w) = ⊤ →
        ∃ i, x ∈ U₀.basicOpen (w i) := fun w hw ↦ Opens.mem_iSup.mp (by
      simpa only [iSup_range] using (iSup_basicOpen_of_span_eq_top (X := U₀) ⊤ _ hw).ge trivial)
    obtain ⟨i, hi⟩ := hsp y hy_span; obtain ⟨j, hj⟩ := hsp z hz_span
    exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  refine (U₀.openCoverOfIsOpenCover V (TopologicalSpace.IsOpenCover.mk hcov)).hom_ext _ _
    fun ⟨i, j⟩ ↦ ?_
  let W := V (i, j); let U := segreChart R N₁ N₂ i j; have hW_sub : W ≤ f ⁻¹ᵁ U := by
    rw [preimage_inf]; refine le_inf (inf_le_left.trans ?_) (inf_le_right.trans ?_)
    · rw [← Scheme.Hom.comp_preimage, ← hy_rep, fromGS_preimage_coord R φ y hy_span i]
    · rw [← Scheme.Hom.comp_preimage, ← hz_rep, fromGS_preimage_coord R φ z hz_span j]
  change W.ι ≫ fromOfGlobalSections _ _ _ = W.ι ≫ f ≫ segreMap R N₁ N₂
  rw [← assoc, ← resLE_comp_ι f hW_sub, assoc, segreChart_ι_comp_segreMap, segreLocalMap,
    fromOfGlobalSections_naturality, fromOfGlobalSections_naturality]
  have hisu s (hWs : W ≤ U₀.basicOpen s) : IsUnit (W.ι.appTop.hom s) := by
    rw [show W.ι = U₀.homOfLE hWs ≫ (U₀.basicOpen s).ι by simp, comp_appTop, opens_ι_appTop_eq]
    exact ((U₀.toRingedSpace.isUnit_res_basicOpen s).map (U₀.basicOpen s).topIso.inv.hom).map
      (U₀.homOfLE hWs).appTop.hom
  have hyu := hisu (y i) inf_le_left; have hzu := hisu (z j) inf_le_right
  refine (fromOfGlobalSections_eq_of_unit_rescaling (symHom R (N₁ * N₂)) _ _ (hyu.unit * hzu.unit)⁻¹
    (fun _ _ ha ↦ ?_) _).symm
  have hfac : ∀ {N : ℕ} (π : projProdScheme R N₁ N₂ ⟶ projSpaceScheme R N) (k c : Fin N) (hUπ : U ≤
    π ⁻¹ᵁ projBasicOpen R N k) (w : Fin N → Γ(U₀, ⊤)) (hw_s : Ideal.span (Set.range w) = ⊤) (_ :
    fromOfGlobalSections (symHom R N) (symCoordHom R φ w) (mapIrrel R _ w hw_s) = f ≫ π) (hwu :
    IsUnit (W.ι.appTop.hom (w k))), W.topIso.inv.hom ((f.appLE _ W hW_sub).hom ((π.appLE
    (projBasicOpen R N k) _ hUπ).hom (projCoordRatio R N k c))) = (↑hwu.unit⁻¹ : Γ(W.toScheme, ⊤)) *
    W.ι.appTop.hom (w c) := fun π k c hUπ w _ hw_rep hwu ↦ by
      have hWπ : W ≤ (f ≫ π) ⁻¹ᵁ projBasicOpen R _ k :=
        hW_sub.trans (Scheme.Hom.preimage_mono f hUπ)
      rw [show (f.appLE _ W hW_sub).hom ((π.appLE _ _ hUπ).hom (projCoordRatio R _ k c)) =
          ((f ≫ π).appLE _ W hWπ).hom (projCoordRatio R _ k c) by
        change (π.appLE _ _ hUπ ≫ f.appLE _ W hW_sub).hom _ = _; rw [appLE_comp_appLE]]
      simpa only [RingHom.comp_apply, symCoordHom_projCoord] using appLE_coordRatio R (f ≫ π) W k c
        hWπ (W.ι.appTop.hom.comp (symCoordHom R _ w)) _ ((fromOfGlobalSections_naturality _ _ _
          W.ι).symm.trans (congrArg (W.ι ≫ ·) hw_rep)) (by simpa only [RingHom.comp_apply,
          symCoordHom_projCoord] using hwu)
  rw [symCoordHom_comp, show (f.resLE _ W hW_sub).appTop.hom.comp (segreChartCoordHom R N₁ N₂ i j) =
    symCoordHom R (W.ι.appTop.hom.comp φ) (fun k ↦ (↑((hyu.unit * hzu.unit)⁻¹ : Γ(W.toScheme, ⊤)ˣ)
      : Γ(W.toScheme, ⊤)) * W.ι.appTop.hom (yz k)) by
    refine symRingHom_ext R (fun r ↦ by
      rw [RingHom.comp_apply, segreChartCoordHom, symCoordHom_algebraMap, symCoordHom_algebraMap,
        ← bSec_opens_top, RingHom.comp_apply]
      exact (bSec_appTop_apply R (f.resLE U W hW_sub) (by rw [resLE_comp_ι_assoc, hfSpec]) r).trans
        (bSec_appTop_apply R W.ι rfl r).symm) (fun k ↦ by
      obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective k
      have htk := congr_hom (topIso_resLE f hW_sub) (segreChartCoords R N₁ N₂ i j (finProdFinEquiv
        (a', b'))); simp only [CommRingCat.hom_comp, RingHom.comp_apply] at htk
      rw [RingHom.comp_apply, segreChartCoordHom, symCoordHom_projCoord, symCoordHom_projCoord, htk,
        segreChartCoords_apply, map_mul, map_mul, hfac π₁ i a' inf_le_left y hy_span hy_rep hyu,
        hfac π₂ j b' inf_le_right z hz_span hz_rep hzu]
      simp only [yz, Equiv.symm_apply_apply, map_mul, mul_inv_rev, Units.val_mul]; ring)]
  exact symCoordHom_scale R _ _ _ ha
/-- **Equivariance of the Segre Embedding** (`\label{thm:pb-sbm-segre-equiv}`). -/
@[reassoc] theorem segreMap_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) :
    (prodProjAction R N₁ N₂ g).asIso.hom ≫ segreMap R N₁ N₂ = segreMap R N₁ N₂ ≫ (glProjAction R (N₁
    * N₂) (kroneckerGL R N₁ N₂ g)).asIso.hom := by
  refine (segreChartOpenCover R N₁ N₂).hom_ext _ _ fun ⟨i, j⟩ ↦ ?_
  let U := segreChart R N₁ N₂ i j; let φ := bSec R (U.ι ≫ projProdToSpec R N₁ N₂) ⊤
  let π₁ := projProdFst R N₁ N₂; let π₂ := projProdSnd R N₁ N₂
  obtain ⟨hy₀_s, hy₀_r⟩ := fromGS_appLE R π₁ rfl i U inf_le_left
  obtain ⟨hz₀_s, hz₀_r⟩ := fromGS_appLE R π₂ (projProdSnd_comp_projSpaceToSpec R N₁ N₂) j U
    inf_le_right
  let y₀ a := U.topIso.inv.hom ((π₁.appLE _ U inf_le_left).hom (projCoordRatio R N₁ i a))
  let z₀ b := U.topIso.inv.hom ((π₂.appLE _ U inf_le_right).hom (projCoordRatio R N₂ j b))
  let y₁ a := ∑ k₁, φ (g.1⁻¹.1 k₁ a) * y₀ k₁; let z₁ b := ∑ k₂, φ (g.2⁻¹.1 k₂ b) * z₀ k₂
  obtain ⟨_, hL⟩ := pb_comp_segre R N₁ N₂ (U.ι ≫ (prodProjAction R N₁ N₂ g).asIso.hom)
    (by rw [assoc, prodProjAction_hom_toSpec]) y₁ (span_matMul_eq_top R _ g.1⁻¹ y₀ hy₀_s)
    (by rw [assoc, prodProjAction_hom_fst, ← assoc, ← hy₀_r]; exact fromGS_glAct R _ y₀ hy₀_s g.1)
    z₁ (span_matMul_eq_top R _ g.2⁻¹ z₀ hz₀_s)
    (by rw [assoc, prodProjAction_hom_snd, ← assoc, ← hz₀_r]; exact fromGS_glAct R _ z₀ hz₀_s g.2)
  change U.ι ≫ (prodProjAction R N₁ N₂ g).asIso.hom ≫ segreMap R N₁ N₂ = U.ι ≫ segreMap R N₁ N₂ ≫
    (glProjAction R (N₁ * N₂) (kroneckerGL R N₁ N₂ g)).asIso.hom
  rw [← assoc, ← hL, ← assoc, segreChart_ι_comp_segreMap, segreLocalMap, glProjAction_hom_eq,
    fromOfGlobalSections_map]; congr 1
  rw [segreChartCoordHom, ← bSec_opens_top, symCoordHom_matAction]; congr 1
  funext k; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [Equiv.symm_apply_apply, y₁, z₁, sum_mul_sum, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp finProdFinEquiv]
  refine sum_congr rfl fun ⟨k₁, k₂⟩ _ ↦ by
    rw [show (kroneckerGL R N₁ N₂ g)⁻¹.1 (finProdFinEquiv (k₁, k₂)) (finProdFinEquiv (a, b)) =
        g.1⁻¹.1 k₁ a * g.2⁻¹.1 k₂ b from (map_inv (kroneckerGL R N₁ N₂) g).symm ▸
          coe_kroneckerGL_apply R N₁ N₂ g.1⁻¹ g.2⁻¹ k₁ a k₂ b,
      map_mul, segreChartCoords_apply, map_mul]; ring
end CoordHelpers
/-! ### 2. Čech $1$-Cocycle Multiplication Law and Equivariant Tautological Torsor -/
section EquivKummerAdditivity
/-- **Čech $1$-Cocycle Multiplication Law for Segre** (`\label{thm:pb-sbm-cocycle}`). -/
theorem segreMap_pullback_projO1TransitionUnit (R : Type u) [CommRing R] (N₁ N₂ : ℕ) (i₁ i₂ : Fin
    N₁) (j₁ j₂ : Fin N₂) :
    let W := segreChart R N₁ N₂ i₁ j₁ ⊓ segreChart R N₁ N₂ i₂ j₂
    let hW : W ≤ segreMap R N₁ N₂ ⁻¹ᵁ (projBasicOpen R (N₁ * N₂) (finProdFinEquiv (i₁, j₁)) ⊓
        projBasicOpen R (N₁ * N₂) (finProdFinEquiv (i₂, j₂))) := by
      rw [preimage_inf, segreMap_preimage_projBasicOpen, segreMap_preimage_projBasicOpen]
    let hW1 : W ≤ projProdFst R N₁ N₂ ⁻¹ᵁ (projBasicOpen R N₁ i₁ ⊓ projBasicOpen R N₁ i₂) := le_inf
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    let hW2 : W ≤ projProdSnd R N₁ N₂ ⁻¹ᵁ (projBasicOpen R N₂ j₁ ⊓ projBasicOpen R N₂ j₂) := le_inf
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    Units.map ((segreMap R N₁ N₂).appLE _ W hW).hom.toMonoidHom (projO1TransitionUnit R (N₁ * N₂)
        (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))) = Units.map ((projProdFst R N₁
        N₂).appLE _ W hW1).hom.toMonoidHom (projO1TransitionUnit R N₁ i₁ i₂) * Units.map
        ((projProdSnd R N₁ N₂).appLE _ W hW2).hom.toMonoidHom (projO1TransitionUnit R N₂ j₁ j₂)
      := by
  intro W hW hW1 hW2; apply Units.ext
  let σ := segreMap R N₁ N₂; let π₁ := projProdFst R N₁ N₂; let π₂ := projProdSnd R N₁ N₂
  let q₁ := finProdFinEquiv (i₁, j₁); let q₂ := finProdFinEquiv (i₂, j₂)
  change (σ.appLE _ W hW).hom (projO1TransitionUnit R (N₁ * N₂) q₁ q₂ : _) =
    (π₁.appLE _ W hW1).hom (projO1TransitionUnit R N₁ i₁ i₂ : _) *
    (π₂.appLE _ W hW2).hom (projO1TransitionUnit R N₂ j₁ j₂ : _)
  rw [projO1TransitionUnit_coe_val, projO1TransitionUnit_coe_val, projO1TransitionUnit_coe_val,
    ← appLE_res_eq σ inf_le_left (segreMap_preimage_projBasicOpen R N₁ N₂ i₁ j₁).ge hW inf_le_left,
    ← appLE_res_eq π₁ inf_le_left inf_le_left hW1 inf_le_left, ← appLE_res_eq π₂ inf_le_left
    inf_le_right hW2 inf_le_left, ← map_mul, ← segreChartCoords_apply]
  exact congrArg _ (segreMap_appLE_coordRatio R N₁ N₂ i₁ j₁ q₂)
variable {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
/-- Affine equivariant sheaves form a Grothendieck category (`\label{lem:pb-sbm-groth}`). -/
instance isGrothendieckAbelian_sheaf_equivAffineTopology : IsGrothendieckAbelian.{u} (Sheaf
    (equivAffineTopology H X ρ) AddCommGrpCat.{u}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
/-- Étale equivariant sheaves form a Grothendieck category (`\label{lem:pb-sbm-groth}`). -/
instance isGrothendieckAbelian_sheaf_equivEtaleTopology : IsGrothendieckAbelian.{u} (Sheaf
    (equivEtaleTopology H X ρ) AddCommGrpCat.{u}) := IsGrothendieckAbelian.of_equivalence
  ((equivAffineToEtale H X ρ).sheafPushforwardContinuous AddCommGrpCat.{u} (equivAffineTopology H X
    ρ) (equivEtaleTopology H X ρ)).asEquivalence.symm
private def gmUnitsEquiv (U : (EquivEtaleSite H X ρ)ᵒᵖ) : ((abelianSheafToGrpSheaf
    (equivEtaleTopology H X ρ)).obj (gmEquivEtaleSheaf H X ρ)).obj.obj U ≃* Γ(U.unop.toEtale.left,
    ⊤)ˣ := (abelianSheafToGrpSheafObjEquiv (gmEquivEtaleSheaf H X ρ) U).symm.trans
    { toFun := fun x ↦ x.toAdd.toMul, invFun := fun x ↦ .ofAdd (.ofMul x),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
private theorem grpSheaf_map_add {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{u}} (f g : A ⟶ B) (U x) :
    ((abelianSheafToGrpSheaf J).map (f + g)).hom.app U x = ((abelianSheafToGrpSheaf J).map
    f).hom.app U x * ((abelianSheafToGrpSheaf J).map g).hom.app U x := by
  have hx := (abelianSheafToGrpSheafObjEquiv A U).apply_symm_apply x
  rw [← hx, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
    abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv, ← map_mul, ← ofAdd_add]
  exact congrArg (fun t ↦ abelianSheafToGrpSheafObjEquiv B U (.ofAdd t)) (congrArg (fun η : A.obj ⟶
    B.obj ↦ η.app U _) ((sheafToPresheaf J AddCommGrpCat).map_add (f := f) (g := g)))
/-- Product `G ⊞ G`-pretorsor `P₁ × P₂` (`\label{def:pb-sbm-torsor}`). -/
@[expose] def prodPreTorsor {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] (G : Sheaf J AddCommGrpCat.{u}) (P₁ P₂ : Sheaf.PreTorsor
    ((abelianSheafToGrpSheaf J).obj G)) :
    Sheaf.PreTorsor ((abelianSheafToGrpSheaf J).obj (G ⊞ G)) where
  presheaf := { obj := fun U ↦ P₁.presheaf.obj U × P₂.presheaf.obj U
                map := fun f ↦ ↾fun z ↦ (P₁.presheaf.map f z.1, P₂.presheaf.map f z.2)
                map_id := fun _ ↦ by ext ⟨_, _⟩ <;> simp
                map_comp := fun _ _ ↦ by ext ⟨_, _⟩ <;> simp }
  mulAction U :=
    let q₁ := ((abelianSheafToGrpSheaf J).map biprod.fst).hom.app U
    let q₂ := ((abelianSheafToGrpSheaf J).map biprod.snd).hom.app U
    { smul := fun g z ↦ (q₁ g • z.1, q₂ g • z.2)
      one_smul := fun z ↦ Prod.ext (by change q₁ 1 • z.1 = z.1; rw [map_one, one_smul])
        (by change q₂ 1 • z.2 = z.2; rw [map_one, one_smul])
      mul_smul := fun g₁ g₂ z ↦ Prod.ext
        (by change q₁ (g₁ * g₂) • z.1 = _; rw [map_mul, mul_smul]; rfl)
        (by change q₂ (g₁ * g₂) • z.2 = _; rw [map_mul, mul_smul]; rfl) }
  map_smul := fun _ _ f g ⟨x₁, x₂⟩ ↦ Prod.ext
    ((P₁.map_smul f _ x₁).trans (congrArg (· • _) (NatTrans.naturality_apply
      ((abelianSheafToGrpSheaf J).map biprod.fst).hom f g).symm))
    ((P₂.map_smul f _ x₂).trans (congrArg (· • _) (NatTrans.naturality_apply
      ((abelianSheafToGrpSheaf J).map biprod.snd).hom f g).symm))
  coversTop U := J.transitive (P₁.coversTop U) _ fun V _ hV ↦ by
    rcases hV with ⟨⟨_, ⟨x₁⟩⟩, ⟨a₁⟩⟩; exact J.superset_covering (fun W g hW ↦ by
      rcases hW with ⟨⟨_, ⟨x₂⟩⟩, ⟨a₂⟩⟩
      exact ⟨⟨W, ⟨(P₁.presheaf.map (g ≫ a₁).op x₁, P₂.presheaf.map a₂.op x₂)⟩⟩, ⟨𝟙 W⟩⟩)
      (P₂.coversTop V)
  bijective := fun U ↦ by
    let F := abelianSheafToGrpSheaf J; let q1 := (F.map (biprod.fst : G ⊞ G ⟶ G)).hom.app U
    let q2 := (F.map (biprod.snd : G ⊞ G ⟶ G)).hom.app U
    let i1 := (F.map (biprod.inl : G ⟶ G ⊞ G)).hom.app U
    let i2 := (F.map (biprod.inr : G ⟶ G ⊞ G)).hom.app U
    have hF (a : G ⟶ G ⊞ G) (b : G ⊞ G ⟶ G) (c : G ⟶ G) (h : a ≫ b = c) x : (F.map b).hom.app U
        ((F.map a).hom.app U x) = (F.map c).hom.app U x := congrArg (fun θ : F.obj G ⟶ F.obj G ↦
      θ.hom.app U x) ((F.map_comp a b).symm.trans (congrArg F.map h))
    have h0 x : (F.map (0 : G ⟶ G)).hom.app U x = 1 := mul_right_cancel (b := (F.map (0 :
      G ⟶ G)).hom.app U x) (by rw [← grpSheaf_map_add (0 : G ⟶ G) 0, zero_add, one_mul])
    have hid x : (F.map (𝟙 G)).hom.app U x = x := congrArg (fun θ : F.obj G ⟶ _ ↦ θ.hom.app U x)
      (CategoryTheory.Functor.map_id F G)
    have htot g : i1 (q1 g) * i2 (q2 g) = g := by
      have h := congrArg (fun f : G ⊞ G ⟶ G ⊞ G ↦ (F.map f).hom.app U g) (biprod.total (X := G))
      rw [grpSheaf_map_add, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_id] at h; exact h
    refine ⟨fun ⟨g, x₁, x₂⟩ ⟨g', y₁, y₂⟩ h ↦ ?_, fun ⟨⟨x', y'⟩, ⟨x, y⟩⟩ ↦ ?_⟩
    · dsimp only at h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Prod.ext_iff.mp h).2
      have h1 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
      have hg1 := (Prod.ext_iff.mp ((P₁.bijective U).1 (a₁ := (q1 g, x₁)) (a₂ := (q1 g', x₁))
        (Prod.ext h1.1 rfl))).1
      have hg2 := (Prod.ext_iff.mp ((P₂.bijective U).1 (a₁ := (q2 g, x₂)) (a₂ := (q2 g', x₂))
        (Prod.ext h1.2 rfl))).1
      dsimp only at hg1 hg2; exact Prod.ext (by rw [← htot g, ← htot g', hg1, hg2]) rfl
    · obtain ⟨⟨g₁, x₁⟩, hx⟩ := (P₁.bijective U).2 (x', x)
      obtain ⟨⟨g₂, y₂⟩, hy⟩ := (P₂.bijective U).2 (y', y)
      rcases Prod.ext_iff.mp hx with ⟨hx1, rfl⟩; rcases Prod.ext_iff.mp hy with ⟨hy1, rfl⟩
      refine ⟨(i1 g₁ * i2 g₂, (x₁, y₂)), Prod.ext (Prod.ext ?_ ?_) rfl⟩
      · change q1 (i1 g₁ * i2 g₂) • x₁ = x'
        rw [map_mul, hF _ _ _ biprod.inl_fst, hid, hF _ _ _ biprod.inr_fst, h0, mul_one]; exact hx1
      · change q2 (i1 g₁ * i2 g₂) • y₂ = y'
        rw [map_mul, hF _ _ _ biprod.inl_snd, h0, hF _ _ _ biprod.inr_snd, hid, one_mul]; exact hy1
private def preTorsorMapIso {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type u)] [J.WEqualsLocallyBijective (Type u)] {G₁ G₂ : Sheaf J GrpCat.{u}}
    (φ : G₁ ⟶ G₂) (Q : Sheaf.PreTorsor G₁) (R : Sheaf.PreTorsor G₂) (τ : Q.presheaf ⟶ R.presheaf)
    (hτ : ∀ U g z, τ.app U (g • z) = φ.hom.app U g • τ.app U z) : Q.sheafify.map φ ≅ R.sheafify :=
  let hW := J.W_of_isLocallyBijective Q.toSheafify
  let u : Q.sheafify.sheaf ⟶ R.sheafify.sheaf :=
    ObjectProperty.homMk ((hW.homEquiv _ R.sheafify.sheaf.property).symm (τ ≫ R.toSheafify))
  have hs : ∀ W w, u.hom.app W (Q.toSheafify.app W w) = R.toSheafify.app W (τ.app W w) := fun W w ↦
    congrArg (fun θ ↦ θ.app W w) ((hW.homEquiv _ R.sheafify.sheaf.property).apply_symm_apply _)
  asIso (Q.sheafify.mapLift u fun U g z ↦ Presheaf.ext_of_isLocallySurjective J Q.toSheafify
    (Z := R.sheafify.sheaf) z fun V f x hx ↦ by
      rw [R.sheafify.map_smul, ← NatTrans.naturality_apply u.hom f.op,
        ← NatTrans.naturality_apply u.hom f.op, Q.sheafify.map_smul, ← hx, ← Q.toSheafify_smul,
        hs, hs, hτ, R.toSheafify_smul, NatTrans.naturality_apply φ.hom f.op g])
private theorem exists_unit_eq {R : Type u} [CommRing R] {U₀ : Scheme.{u}} {pU : U₀ ⟶ Spec (.of R)}
    {N : ℕ} {gU : U₀ ⟶ projSpaceScheme R N} (y z : Fin N → Γ(U₀, ⊤)) (hy_s : Ideal.span (Set.range
    y) = ⊤) (hy_r : fromOfGlobalSections (symHom R N) (symCoordHom R (bSec R pU ⊤) y) (mapIrrel R _
    y hy_s) = gU) (hz_s : Ideal.span (Set.range z) = ⊤) (hz_r : fromOfGlobalSections (symHom R N)
    (symCoordHom R (bSec R pU ⊤) z) (mapIrrel R _ z hz_s) = gU) : ∃ u : Γ(U₀, ⊤)ˣ, ∀ b : Fin N, (u :
    Γ(U₀, ⊤)) * y b = z b := by
  let Ui (i : Fin N) : U₀.Opens := U₀.basicOpen (y i); let φ := bSec R pU ⊤
  have hUi : ∀ i, Ui i = U₀.basicOpen (z i) := fun i ↦ by
    rw [← fromGS_preimage_coord R φ z hz_s i, hz_r, ← hy_r, fromGS_preimage_coord R φ y hy_s i]
  have hcov : ⨆ i : Fin N, Ui i = ⊤ := by
    simpa only [iSup_range, Ui] using iSup_basicOpen_of_span_eq_top (X := U₀) ⊤ (Set.range y) hy_s
  have hcross : ∀ a b : Fin N, z a * y b = y a * z b := fun a b ↦ TopCat.Sheaf.eq_of_locally_eq'
    (⟨U₀.presheaf, U₀.sheaf.2⟩ : TopCat.Sheaf CommRingCat U₀) Ui ⊤ (fun _ ↦ homOfLE le_top) hcov.ge
    _ _ fun i ↦ by
    let U := Ui i
    have hunit (w : Fin N → Γ(U₀, ⊤)) (hw : U = U₀.basicOpen (w i)) : IsUnit ((U.ι.appTop.hom.comp
        (symCoordHom R φ w)) (projCoord R N i)) := by
      rw [RingHom.comp_apply, symCoordHom_projCoord, opens_ι_appTop_eq]
      exact (show IsUnit (U₀.presheaf.map (homOfLE le_top).op (w i)) by
        rw [hw]; exact U₀.toRingedSpace.isUnit_res_basicOpen (w i)).map U.topIso.inv.hom
    have hyU := hunit y rfl; have hzU := hunit z (hUi i)
    have hU : U.ι ≫ fromOfGlobalSections (symHom R N) (symCoordHom R φ y) (mapIrrel R _ y hy_s) =
      U.ι ≫ fromOfGlobalSections (symHom R N) (symCoordHom R φ z) (mapIrrel R _ z hz_s) :=
      congrArg (U.ι ≫ ·) (hy_r.trans hz_r.symm)
    rw [fromOfGlobalSections_naturality, fromOfGlobalSections_naturality,
      fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := symHom R N) _ _ one_pos (projCoord_mem R N i)
      hyU, fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := symHom R N) _ _ one_pos (projCoord_mem R N
      i) hzU, ← assoc, ← assoc, cancel_mono] at hU
    obtain ⟨c, hc⟩ := (Away.lift_eq_iff_exists_unit _ _ (projCoord_mem R N i) hyU hzU).mp (congrArg
      CommRingCat.Hom.hom (toSpecΓ_inj hU))
    have hrel k : U.ι.appTop.hom (z k) = (c : Γ(U.toScheme, ⊤)) * U.ι.appTop.hom (y k) := by
      simpa only [RingHom.comp_apply, symCoordHom_projCoord, pow_one] using hc 1 (projCoord R N k)
        (projCoord_mem R N k)
    apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
    have hi (t : Γ(U₀, ⊤)) : U.topIso.inv.hom (U₀.presheaf.map (homOfLE le_top).op t) =
      U.ι.appTop.hom t := by rw [opens_ι_appTop_eq]; rfl
    change U.topIso.inv.hom (U₀.presheaf.map _ (z a * y b)) = _
    rw [hi, hi, map_mul, map_mul, hrel a, hrel b]; ring
  obtain ⟨ry, hry⟩ := mem_span_range_iff_exists_fun.mp (hy_s ▸ Submodule.mem_top (x := (1 : _)))
  obtain ⟨rz, hrz⟩ := mem_span_range_iff_exists_fun.mp (hz_s ▸ Submodule.mem_top (x := (1 : _)))
  let u := ∑ i, ry i * z i; let v := ∑ j, rz j * y j; have huy : ∀ b, u * y b = z b := fun b ↦ by
    rw [sum_mul]; simp_rw [mul_assoc, hcross _ b, ← mul_assoc]; rw [← sum_mul, hry, one_mul]
  have huv : u * v = 1 := by rw [mul_sum, show ∑ j, u * (rz j * y j) = ∑ j, rz j * (u * y j) from
    sum_congr rfl fun _ _ ↦ by ring]; simpa only [huy] using hrz
  exact ⟨⟨u, v, huv, (mul_comm u v).symm.trans huv⟩, huy⟩
private abbrev etaleHom (U : EquivEtaleSite H X ρ) : U.toEtale.left ⟶ X := U.toEtale.hom
private abbrev equivProjTautPred {R : Type u} [CommRing R] {N : ℕ} (pX : X ⟶ Spec (.of R)) (f : X ⟶
    projSpaceScheme R N) (U : (EquivEtaleSite H X ρ)ᵒᵖ) (y : Fin N → Γ(U.unop.toEtale.left, ⊤)) :
    Prop := ∃ hspan : Ideal.span (Set.range y) = ⊤, fromOfGlobalSections (symHom R N) (symCoordHom R
    (bSec R (etaleHom U.unop ≫ pX) ⊤) y) (mapIrrel R _ y hspan) = etaleHom U.unop ≫ f
@[instance_reducible] private def equivProjTautMulAction {R : Type u} [CommRing R] {N : ℕ}
    (pX : X ⟶ Spec (.of R)) (f : X ⟶ projSpaceScheme R N) (U : (EquivEtaleSite H X ρ)ᵒᵖ) :
    MulAction (((abelianSheafToGrpSheaf (equivEtaleTopology H X ρ)).obj (gmEquivEtaleSheaf H X
      ρ)).obj.obj U) { y // equivProjTautPred pX f U y } :=
  { smul := fun g y ↦ let c := gmUnitsEquiv U g; ⟨fun i ↦ (c : Γ(U.unop.toEtale.left, ⊤)) * y.1 i,
      by obtain ⟨hspan, hrep⟩ := y.2
         refine ⟨top_unique <| hspan ▸ span_le.mpr fun _ ⟨i, hi⟩ ↦ by
           rw [← hi, show y.1 i = (↑c⁻¹ : _) * ((c : _) * y.1 i) by
             rw [← mul_assoc, Units.inv_mul, one_mul]]
           exact Ideal.mul_mem_left _ _ (subset_span ⟨i, rfl⟩),
           (fromOfGlobalSections_eq_of_unit_rescaling (symHom R N) _ _ c (fun _ _ ha ↦
             symCoordHom_scale R _ y.1 (c : _) ha) _).trans hrep⟩⟩
    one_smul := fun y ↦ Subtype.ext (funext fun i ↦ by
      change (gmUnitsEquiv U 1 : _) * y.1 i = y.1 i; rw [map_one, Units.val_one, one_mul])
    mul_smul := fun g₁ g₂ y ↦ Subtype.ext (funext fun i ↦ by
      change (gmUnitsEquiv U (g₁ * g₂) : _) * y.1 i = (gmUnitsEquiv U g₁ : _) * ((gmUnitsEquiv U
        g₂ : _) * y.1 i); rw [map_mul, Units.val_mul, mul_assoc]) }
private def equivProjTautPresheaf {R : Type u} [CommRing R] {N : ℕ} {pX : X ⟶ Spec (.of R)} (hpX :
    ∀ h : H, (ρ h).asIso.hom ≫ pX = pX) (f : X ⟶ projSpaceScheme R N) (φ : H →* GL (Fin N) R) (hf :
    ∀ h : H, (ρ h).asIso.hom ≫ f = f ≫ (glProjAction R N (φ h)).asIso.hom) :
    (EquivEtaleSite H X ρ)ᵒᵖ ⥤ Type u where
  obj U := { y // equivProjTautPred pX f U y }
  map {U V} α := ↾fun y ↦ ⟨fun a ↦ ∑ k : Fin N, bSec R (etaleHom V.unop ≫ pX) ⊤
    ((φ α.unop.groupElem).1 k a) * α.unop.left.appTop.hom (y.1 k), by
      let g := α.unop.groupElem; let ℓ := α.unop.left; let bV := bSec R (etaleHom V.unop ≫ pX) ⊤
      obtain ⟨hspan, hrep⟩ := y.2
      have hbase : ℓ.appTop.hom.comp (bSec R (etaleHom U.unop ≫ pX) ⊤) = bV := RingHom.ext fun
        r ↦ bSec_appTop_apply R ℓ (by rw [← assoc, ← α.unop.w, assoc, hpX]) r
      have hspan0 : Ideal.span (Set.range (ℓ.appTop.hom ∘ y.1)) = ⊤ := by
        rw [Set.range_comp, ← Ideal.map_span, hspan, Ideal.map_top]
      refine ⟨span_matMul_eq_top R _ (φ g) _ hspan0, ?_⟩
      have h1 : etaleHom V.unop ≫ f = (ℓ ≫ etaleHom U.unop ≫ f) ≫
          (glProjAction R N (φ g)⁻¹).asIso.hom := by
        rw [← assoc, ← α.unop.w, assoc, assoc, ← assoc ((ρ g).asIso.hom) f, hf, assoc,
          ← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, inv_mul_cancel, map_one, Aut.one_asIso,
          Iso.refl_hom, comp_id]
      have h2 : ℓ ≫ etaleHom U.unop ≫ f = fromOfGlobalSections (symHom R N) (symCoordHom R bV
          (ℓ.appTop.hom ∘ y.1)) (mapIrrel R _ _ hspan0) := by
        rw [← hrep, fromOfGlobalSections_naturality]; congr 1; rw [symCoordHom_comp, hbase]; rfl
      rw [h1, h2]; simpa only [inv_inv, Function.comp_apply] using fromGS_glAct R bV
        (ℓ.appTop.hom ∘ y.1) hspan0 (φ g)⁻¹⟩
  map_id U := by
    ext y a; change ∑ k, bSec R _ ⊤ ((φ 1).1 k a) * (𝟙 U.unop.toEtale.left : _ ⟶ _).appTop.hom
      (y.1 k) = y.1 a
    rw [map_one, Units.val_one, sum_eq_single a (fun _ _ h ↦ by simp [Matrix.one_apply_ne h])
      (fun h ↦ absurd (Finset.mem_univ a) h), Matrix.one_apply_eq, map_one, one_mul,
      Scheme.Hom.id_appTop]; rfl
  map_comp {U V W} α β := by
    ext y a; have hbase := bSec_appTop_apply R β.unop.left (by rw [← assoc, ← β.unop.w, assoc, hpX])
    change ∑ k, bSec R _ ⊤ ((φ (α.unop.groupElem * β.unop.groupElem)).1 k a) * (β.unop.left ≫
      α.unop.left).appTop.hom (y.1 k) = ∑ m, bSec R _ ⊤ ((φ β.unop.groupElem).1 m a) *
      β.unop.left.appTop.hom (∑ k, bSec R _ ⊤ ((φ α.unop.groupElem).1 k m) *
      α.unop.left.appTop.hom (y.1 k))
    simp_rw [map_sum, map_mul, mul_sum, hbase, comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply]
    rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ by
      rw [Units.val_mul, Matrix.mul_apply, map_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
private theorem equivProjTaut_bijective {R : Type u} [CommRing R] {N : ℕ} (pX : X ⟶ Spec (.of R))
    (f : X ⟶ projSpaceScheme R N) (U : (EquivEtaleSite H X ρ)ᵒᵖ) :
    let _ := equivProjTautMulAction pX f U
    Function.Bijective (fun p : (((abelianSheafToGrpSheaf (equivEtaleTopology H X ρ)).obj
      (gmEquivEtaleSheaf H X ρ)).obj.obj U) × { y // equivProjTautPred pX f U y } ↦
      (p.1 • p.2, p.2)) :=
  ⟨fun ⟨g, y⟩ ⟨g', y'⟩ h ↦ by
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
    refine Prod.ext ((gmUnitsEquiv U).injective (Units.ext ?_)) rfl
    have h1' i : (gmUnitsEquiv U g : _) * y.1 i = (gmUnitsEquiv U g' : _) * y.1 i :=
      congrFun (congrArg Subtype.val h1) i
    obtain ⟨r, hr⟩ := mem_span_range_iff_exists_fun.mp (y.2.1 ▸ Submodule.mem_top (x := 1))
    have hmul (c : Γ(U.unop.toEtale.left, ⊤)) : c = ∑ i, r i * (c * y.1 i) := by
      calc c = c * ∑ i, r i * y.1 i := by rw [hr, mul_one]
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hmul (gmUnitsEquiv U g : _), hmul (gmUnitsEquiv U g' : _)]
    exact sum_congr rfl fun i _ ↦ by rw [h1' i], fun ⟨z, y⟩ ↦ by
    obtain ⟨u, hu⟩ := exists_unit_eq y.1 z.1 y.2.1 y.2.2 z.2.1 z.2.2
    exact ⟨((gmUnitsEquiv U).symm u, y), Prod.ext (Subtype.ext (funext fun i ↦ by
      change (gmUnitsEquiv U ((gmUnitsEquiv U).symm u) : _) * y.1 i = z.1 i
      rw [(gmUnitsEquiv U).apply_symm_apply]; exact hu i)) rfl⟩⟩
/-- **Tautological $H$-Equivariant `𝔾_m`-Pretorsor** (`\label{def:pb-sbm-torsor}`). -/
def equivProjTautPreTorsor {R : Type u} [CommRing R] {N : ℕ} {pX : X ⟶ Spec (.of R)} (hpX : ∀ h : H,
    (ρ h).asIso.hom ≫ pX = pX) (f : X ⟶ projSpaceScheme R N) (hfSpec : f ≫ projSpaceToSpec R N = pX)
    (φ : H →* GL (Fin N) R) (hf : ∀ h : H, (ρ h).asIso.hom ≫ f = f ≫ (glProjAction R N (φ
    h)).asIso.hom) : Sheaf.PreTorsor ((abelianSheafToGrpSheaf (equivEtaleTopology H X ρ)).obj
    (gmEquivEtaleSheaf H X ρ)) where
  presheaf := equivProjTautPresheaf hpX f φ hf
  mulAction := equivProjTautMulAction pX f
  map_smul := fun U V α g y ↦ Subtype.ext (funext fun a ↦ by
    let bV := bSec R (etaleHom V.unop ≫ pX) ⊤; let ℓ := α.unop.left
    have hgm : gmUnitsEquiv V (((abelianSheafToGrpSheaf (equivEtaleTopology H X ρ)).obj
        (gmEquivEtaleSheaf H X ρ)).obj.map α g) = Units.map ℓ.appTop.hom.toMonoidHom (gmUnitsEquiv
        U g) := by
      let e := abelianSheafToGrpSheafObjEquiv (gmEquivEtaleSheaf H X ρ)
      conv_lhs => rw [← (e U).apply_symm_apply g,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
      change ((e V).symm (e V _)).toAdd.toMul = _; rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]; rfl
    change ∑ k, bV ((φ α.unop.groupElem).1 k a) * ℓ.appTop.hom ((gmUnitsEquiv U g : _) * y.1 k) =
      (gmUnitsEquiv V _ : _) * ∑ k, bV ((φ α.unop.groupElem).1 k a) * ℓ.appTop.hom (y.1 k)
    rw [mul_sum, show (gmUnitsEquiv V _ : Γ(V.unop.toEtale.left, ⊤)) = ℓ.appTop.hom (gmUnitsEquiv U
      g : _) from congrArg Units.val hgm]
    exact sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring)
  coversTop := fun U ↦ by
    rw [mem_equivEtaleTopology_iff]; intro x; let gU := etaleHom U ≫ f
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_projBasicOpen_eq_top R N).ge (Set.mem_univ (gU x)))
    let V0 := gU ⁻¹ᵁ projBasicOpen R N i
    obtain ⟨hspan, hrep⟩ := fromGS_appLE R gU (by rw [assoc, hfSpec]) i V0 le_rfl
    have : Etale U.toEtale.hom := U.toEtale.prop; have : Etale V0.ι := inferInstance
    let V : X.Etale := Etale.mk (V0.ι ≫ U.toEtale.hom)
    let yV a := V0.topIso.inv.hom ((gU.appLE _ V0 le_rfl).hom (projCoordRatio R N i a))
    have hEq {q₁ q₂ : V0.toScheme ⟶ Spec (.of R)} (h : q₁ = q₂) : fromOfGlobalSections (symHom R N)
        (symCoordHom R (bSec R q₁ ⊤) yV) (mapIrrel R _ yV hspan) = fromOfGlobalSections (symHom R N)
        (symCoordHom R (bSec R q₂ ⊤) yV) (mapIrrel R _ yV hspan) := h ▸ rfl
    exact ⟨V, mkEtaleHom X V0.ι rfl, ⟨x, hi⟩, ⟨⟨⟨V⟩, ⟨⟨yV, hspan, (hEq (assoc V0.ι U.toEtale.hom
      pX)).trans (hrep.trans (assoc V0.ι U.toEtale.hom f).symm)⟩⟩⟩, ⟨𝟙 (⟨V⟩ : EquivEtaleSite H X
      ρ)⟩⟩, rfl⟩
  bijective := equivProjTaut_bijective pX f
/-- **Equivariant $\mathcal{O}(1)$ Class** (`\label{def:pb-sbm-kummer-c1}`). -/
@[expose] def equivProjO1Class {R : Type u} [CommRing R] {N : ℕ} {pX : X ⟶ Spec (.of R)} (hpX : ∀ h
    : H, (ρ h).asIso.hom ≫ pX = pX) (f : X ⟶ projSpaceScheme R N) (hfSpec : f ≫ projSpaceToSpec R N
    = pX) (φ : H →* GL (Fin N) R) (hf : ∀ h : H, (ρ h).asIso.hom ≫ f = f ≫ (glProjAction R N (φ
    h)).asIso.hom) : Sheaf.H (gmEquivEtaleSheaf H X ρ) 1 := equivSheafH (gmEquivEtaleSheaf H X ρ)
    (Sheaf.NonabelianH1.mk (equivProjTautPreTorsor hpX f hfSpec φ hf).sheafify)
/-- **Equivariant Kummer First-Chern Class** `c_1(f^* 𝒪(1))` (`\label{def:pb-sbm-kummer-c1}`). -/
@[expose] def equivProjKummerFirstChern {R : Type u} [CommRing R] {N : ℕ} {pX : X ⟶ Spec (.of R)}
    (hpX : ∀ h : H, (ρ h).asIso.hom ≫ pX = pX) (f : X ⟶ projSpaceScheme R N) (hfSpec : f ≫
    projSpaceToSpec R N = pX) (φ : H →* GL (Fin N) R) (hf : ∀ h : H, (ρ h).asIso.hom ≫ f = f ≫
    (glProjAction R N (φ h)).asIso.hom) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) : Sheaf.H
    (muEquivEtaleSheaf H X ρ n) 2 := equivEtaleKummerDelta H X ρ n hn 1 (equivProjO1Class hpX f
    hfSpec φ hf)
private abbrev segP₁ (R : Type u) [CommRing R] (N₁ N₂ : ℕ) := equivProjTautPreTorsor
  (prodProjAction_hom_toSpec R N₁ N₂) (projProdFst R N₁ N₂) rfl (MonoidHom.fst _ _)
  (prodProjAction_hom_fst R N₁ N₂)
private abbrev segP₂ (R : Type u) [CommRing R] (N₁ N₂ : ℕ) := equivProjTautPreTorsor
  (prodProjAction_hom_toSpec R N₁ N₂) (projProdSnd R N₁ N₂) (projProdSnd_comp_projSpaceToSpec R N₁
  N₂) (MonoidHom.snd _ _) (prodProjAction_hom_snd R N₁ N₂)
private abbrev segP₁₂ (R : Type u) [CommRing R] (N₁ N₂ : ℕ) := equivProjTautPreTorsor
  (prodProjAction_hom_toSpec R N₁ N₂) (segreMap R N₁ N₂) (segreMap_comp_projSpaceToSpec R N₁ N₂)
  (kroneckerGL R N₁ N₂) (segreMap_equivariant R N₁ N₂)
private theorem segreBilinearData (R : Type u) [CommRing R] (N₁ N₂ : ℕ) :
    ∃ μ : ∀ U, (segP₁ R N₁ N₂).presheaf.obj U → (segP₂ R N₁ N₂).presheaf.obj U →
      (segP₁₂ R N₁ N₂).presheaf.obj U, (∀ {U V} (α : U ⟶ V) x y, (segP₁₂ R N₁ N₂).presheaf.map α
        (μ U x y) = μ V ((segP₁ R N₁ N₂).presheaf.map α x) ((segP₂ R N₁ N₂).presheaf.map α y)) ∧
      (∀ U (g₁ g₂ : ((abelianSheafToGrpSheaf _).obj (gmEquivEtaleSheaf _ _ (prodProjAction R N₁
        N₂))).obj.obj U) x y, μ U (g₁ • x) (g₂ • y) = (g₁ * g₂) • μ U x y) :=
  ⟨fun U y z ↦ ⟨fun k ↦ let p := finProdFinEquiv.symm k; y.1 p.1 * z.1 p.2, pb_comp_segre R N₁ N₂
    U.unop.toEtale.hom rfl y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2⟩, fun {U V} α y z ↦ Subtype.ext (funext
    fun k ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
      dsimp only [segP₁, segP₂, segP₁₂, equivProjTautPreTorsor, equivProjTautPresheaf]
      let bV := bSec R (etaleHom V.unop ≫ projProdToSpec R N₁ N₂) ⊤
      let g := α.unop.groupElem; let ℓ := α.unop.left; rw [Equiv.symm_apply_apply]
      change ∑ m, bV ((kroneckerGL R N₁ N₂ g).1 m (finProdFinEquiv (a, b))) * ℓ.appTop.hom
        (y.1 (finProdFinEquiv.symm m).1 * z.1 (finProdFinEquiv.symm m).2) = (∑ k₁, bV (g.1.1 k₁ a) *
        ℓ.appTop.hom (y.1 k₁)) * (∑ k₂, bV (g.2.1 k₂ b) * ℓ.appTop.hom (z.1 k₂))
      rw [← Equiv.sum_comp finProdFinEquiv, sum_mul_sum, ← Fintype.sum_prod_type']
      refine sum_congr rfl fun ⟨k₁, k₂⟩ _ ↦ by rw [Equiv.symm_apply_apply, coe_kroneckerGL_apply R
        N₁ N₂ g.1 g.2 k₁ a k₂ b, map_mul, map_mul]; ring),
    fun U g₁ g₂ y z ↦ Subtype.ext (funext fun _ ↦ by
      change ((gmUnitsEquiv U g₁ : _) * y.1 _) * ((gmUnitsEquiv U g₂ : _) * z.1 _) =
        (gmUnitsEquiv U (g₁ * g₂) : _) * (y.1 _ * z.1 _); rw [map_mul, Units.val_mul]; ring)⟩
/-- **Equivariant `𝔾_m`-Torsor Iso under Segre** (`\label{thm:pb-sbm-o1-iso}`). -/
def segreEquivTautTorsorIso (R : Type u) [CommRing R] (N₁ N₂ : ℕ) : (prodPreTorsor
    (gmEquivEtaleSheaf (GL (Fin N₁) R × GL (Fin N₂) R) (projProdScheme R N₁ N₂) (prodProjAction R N₁
    N₂)) (equivProjTautPreTorsor (prodProjAction_hom_toSpec R N₁ N₂) (projProdFst R N₁ N₂) rfl
    (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) (prodProjAction_hom_fst R N₁ N₂))
    (equivProjTautPreTorsor (prodProjAction_hom_toSpec R N₁ N₂) (projProdSnd R N₁ N₂)
    (projProdSnd_comp_projSpaceToSpec R N₁ N₂) (MonoidHom.snd (GL (Fin N₁) R) (GL (Fin N₂) R))
    (prodProjAction_hom_snd R N₁ N₂))).sheafify.map ((abelianSheafToGrpSheaf _).map (biprod.fst +
    biprod.snd)) ≅ (equivProjTautPreTorsor (prodProjAction_hom_toSpec R N₁ N₂) (segreMap R N₁ N₂)
    (segreMap_comp_projSpaceToSpec R N₁ N₂) (kroneckerGL R N₁ N₂) (segreMap_equivariant R N₁
    N₂)).sheafify := preTorsorMapIso _ _ _
  { app := fun U ↦ ↾fun z ↦ (segreBilinearData R N₁ N₂).choose U z.1 z.2
    naturality := fun _ _ f ↦ by ext ⟨x, y⟩; exact ((segreBilinearData R N₁ N₂).choose_spec.1 f x
      y).symm } (fun U g z ↦ ((segreBilinearData R N₁ N₂).choose_spec.2 U _ _ z.1 z.2).trans
    (congrArg (· • _) (grpSheaf_map_add biprod.fst biprod.snd U g).symm))
/-- **Equivariant $H^1_H(\mathbb{G}_m)$ Additivity** (`\label{thm:pb-sbm-kummer-add}`). -/
theorem segre_equivProjO1Class_add (R : Type u) [CommRing R] (N₁ N₂ : ℕ) : equivProjO1Class
    (prodProjAction_hom_toSpec R N₁ N₂) (segreMap R N₁ N₂) (segreMap_comp_projSpaceToSpec R N₁ N₂)
    (kroneckerGL R N₁ N₂) (segreMap_equivariant R N₁ N₂) = equivProjO1Class
    (prodProjAction_hom_toSpec R N₁ N₂) (projProdFst R N₁ N₂) rfl (MonoidHom.fst (GL (Fin N₁) R) (GL
    (Fin N₂) R)) (prodProjAction_hom_fst R N₁ N₂) + equivProjO1Class (prodProjAction_hom_toSpec R N₁
    N₂) (projProdSnd R N₁ N₂) (projProdSnd_comp_projSpaceToSpec R N₁ N₂) (MonoidHom.snd (GL (Fin N₁)
    R) (GL (Fin N₂) R)) (prodProjAction_hom_snd R N₁ N₂) := by
  let G := gmEquivEtaleSheaf _ _ (prodProjAction R N₁ N₂)
  let Q := prodPreTorsor G (segP₁ R N₁ N₂) (segP₂ R N₁ N₂)
  have hmap (φ : G ⊞ G ⟶ G) (P : Sheaf.PreTorsor ((abelianSheafToGrpSheaf _).obj G))
      (e : Q.sheafify.map ((abelianSheafToGrpSheaf _).map φ) ≅ P.sheafify) : Sheaf.H.map φ 1
      (equivSheafH (G ⊞ G) (.mk Q.sheafify)) = equivSheafH G (.mk P.sheafify) := by
    rw [← equivSheafH_map, Sheaf.NonabelianH1.map_mk, mk_eq_mk_of_hom e.hom]
  unfold equivProjO1Class
  rw [← hmap (biprod.fst + biprod.snd) _ (segreEquivTautTorsorIso R N₁ N₂), Sheaf.H.map_add_apply,
    hmap biprod.fst _ (preTorsorMapIso _ Q _ ⟨fun _ ↦ ↾Prod.fst, fun _ _ _ ↦ rfl⟩ fun _ _ _ ↦ rfl),
    hmap biprod.snd _ (preTorsorMapIso _ Q _ ⟨fun _ ↦ ↾Prod.snd, fun _ _ _ ↦ rfl⟩ fun _ _ _ ↦ rfl)]
/-- Base-ring invertibility lifts to `projProdScheme` (`\label{lem:pb-sbm-kummer-unit}`). -/
theorem isUnit_natCast_projProd (R : Type u) [CommRing R] (N₁ N₂ n : ℕ) (hn : IsUnit (n : R)) :
    IsUnit (n : Γ(projProdScheme R N₁ N₂, ⊤)) :=
  map_natCast (bSec R (projProdToSpec R N₁ N₂) ⊤) n ▸ hn.map (bSec R (projProdToSpec R N₁ N₂) ⊤)
/-- **Equivariant Kummer First-Chern Additivity** (`\label{thm:pb-sbm-kummer-add}`). -/
theorem segre_equivKummerFirstChern_add (R : Type u) [CommRing R] (N₁ N₂ n : ℕ) (hn : IsUnit (n :
    R)) : equivProjKummerFirstChern (prodProjAction_hom_toSpec R N₁ N₂) (segreMap R N₁ N₂)
    (segreMap_comp_projSpaceToSpec R N₁ N₂) (kroneckerGL R N₁ N₂) (segreMap_equivariant R N₁ N₂) n
    (isUnit_natCast_projProd R N₁ N₂ n hn) = equivProjKummerFirstChern (prodProjAction_hom_toSpec R
    N₁ N₂) (projProdFst R N₁ N₂) rfl (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R))
    (prodProjAction_hom_fst R N₁ N₂) n (isUnit_natCast_projProd R N₁ N₂ n hn) +
    equivProjKummerFirstChern (prodProjAction_hom_toSpec R N₁ N₂) (projProdSnd R N₁ N₂)
    (projProdSnd_comp_projSpaceToSpec R N₁ N₂) (MonoidHom.snd (GL (Fin N₁) R) (GL (Fin N₂) R))
    (prodProjAction_hom_snd R N₁ N₂) n (isUnit_natCast_projProd R N₁ N₂ n hn) := by
  unfold equivProjKummerFirstChern; rw [segre_equivProjO1Class_add, map_add]
end EquivKummerAdditivity
/-! ### 3. Equivariant Direct-Sum Subspace Inclusions `ℙ^{N₁-1}_R, ℙ^{N₂-1}_R ⟶ ℙ^{N₁+N₂-1}_R` -/
section DirectSumInclusions
variable (R : Type u) [CommRing R]
/-- Coordinate projection dual to `e : Fin N ↪ Fin M` (`\label{def:pb-sbm-directsum}`). -/
@[expose] def embedCoordProj {N M : ℕ} (e : Fin N ↪ Fin M) : (Fin M → R) →ₗ[R] (Fin N → R) where
  toFun v i := v (e i); map_add' _ _ := rfl; map_smul' _ _ := rfl
private theorem embedCoordProj_surj {N M : ℕ} (e : Fin N ↪ Fin M) : Function.Surjective
    (SymmetricAlgebra.gradedMap R (embedCoordProj R e)) := by
  classical
  simpa only [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
    SymmetricAlgebra.map_surjective R (embedCoordProj R e) fun w ↦ ⟨Function.extend e w 0, funext
    fun i ↦ e.injective.extend_apply w 0 i⟩
/-- Projective subspace inclusion for `e : Fin N ↪ Fin M` (`\label{def:pb-sbm-directsum}`). -/
@[expose] def embedProj {N M : ℕ} (e : Fin N ↪ Fin M) : projSpaceScheme R N ⟶ projSpaceScheme R M :=
  Proj.map (SymmetricAlgebra.gradedMap R (embedCoordProj R e))
    (by exact HomogeneousIdeal.irrelevant_le_map_of_surjective _ (embedCoordProj_surj R e))
/-- Left inclusion `ι₁ : ℙ^{N₁-1}_R ⟶ ℙ^{N₁+N₂-1}_R` (`\label{def:pb-sbm-directsum}`). -/
@[expose] def directSumInclLeft (N₁ N₂ : ℕ) : projSpaceScheme R N₁ ⟶ projSpaceScheme R (N₁ + N₂) :=
    embedProj R (Function.Embedding.inl.trans finSumFinEquiv.toEmbedding)
/-- Right inclusion `ι₂ : ℙ^{N₂-1}_R ⟶ ℙ^{N₁+N₂-1}_R` (`\label{def:pb-sbm-directsum}`). -/
@[expose] def directSumInclRight (N₁ N₂ : ℕ) : projSpaceScheme R N₂ ⟶ projSpaceScheme R (N₁ + N₂) :=
    embedProj R (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding)
/-- `directSumInclLeft R N₁ N₂` is a closed immersion (`\label{thm:pb-sbm-directsum}`). -/
theorem isClosedImmersion_directSumInclLeft (N₁ N₂ : ℕ) : IsClosedImmersion (directSumInclLeft R N₁
    N₂) := Proj.isClosedImmersion_map _ _ (embedCoordProj_surj R _)
/-- `directSumInclRight R N₁ N₂` is a closed immersion (`\label{thm:pb-sbm-directsum}`). -/
theorem isClosedImmersion_directSumInclRight (N₁ N₂ : ℕ) : IsClosedImmersion (directSumInclRight R
    N₁ N₂) := Proj.isClosedImmersion_map _ _ (embedCoordProj_surj R _)
private theorem embedProj_toSpec {N M : ℕ} (e : Fin N ↪ Fin M) : embedProj R e ≫ projSpaceToSpec R
    M = projSpaceToSpec R N := by
  rw [embedProj, projSpaceToSpec_eq, projSpaceToSpec_eq, projToSpec_def, projToSpec_def,
    ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def, Proj.map_toSpecCoeff]
  intro _; apply Subtype.ext; simp [GradedRingHom.gradedZeroRingHom]
/-- `directSumInclLeft` commutes with maps to `Spec R` (`\label{thm:pb-sbm-directsum}`). -/
@[reassoc (attr := simp)] theorem directSumInclLeft_comp_projSpaceToSpec (N₁ N₂ : ℕ) :
    directSumInclLeft R N₁ N₂ ≫ projSpaceToSpec R (N₁ + N₂) = projSpaceToSpec R N₁ :=
  embedProj_toSpec R _
/-- `directSumInclRight` commutes with maps to `Spec R` (`\label{thm:pb-sbm-directsum}`). -/
@[reassoc (attr := simp)] theorem directSumInclRight_comp_projSpaceToSpec (N₁ N₂ : ℕ) :
    directSumInclRight R N₁ N₂ ≫ projSpaceToSpec R (N₁ + N₂) = projSpaceToSpec R N₂ :=
  embedProj_toSpec R _
private theorem blockDirectSum_entry (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R)
    (a b : Fin N₁ ⊕ Fin N₂) : (blockDirectSumHom R N₁ N₂ g).1 (finSumFinEquiv a) (finSumFinEquiv b)
    = Matrix.fromBlocks g.1.1 0 0 g.2.1 a b := by
  change ((finSumFinEquiv.reindexGL R) (fromBlocksGL g)).1 _ _ = _
  simp [Equiv.coe_reindexGL, coe_fromBlocksGL]
private theorem blockDirectSum_off (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) :
    (∀ i k, k ∉ Set.range (Function.Embedding.inl.trans (finSumFinEquiv (m := N₁) (n :=
      N₂)).toEmbedding) → (blockDirectSumHom R N₁ N₂ g).1 (finSumFinEquiv (.inl i)) k = 0) ∧
    (∀ i k, k ∉ Set.range (Function.Embedding.inr.trans (finSumFinEquiv (m := N₁) (n :=
      N₂)).toEmbedding) → (blockDirectSumHom R N₁ N₂ g).1 (finSumFinEquiv (.inr i)) k = 0) :=
  ⟨fun i k hk ↦ (finSumFinEquiv.surjective k).elim fun
      | .inl s, h => absurd ⟨s, h⟩ hk
      | .inr s, h => h ▸ blockDirectSum_entry R N₁ N₂ g (.inl i) (.inr s),
   fun i k hk ↦ (finSumFinEquiv.surjective k).elim fun
      | .inl s, h => h ▸ blockDirectSum_entry R N₁ N₂ g (.inr i) (.inl s)
      | .inr s, h => absurd ⟨s, h⟩ hk⟩
private theorem projMap_equiv_embed {N M : ℕ} (e : Fin N ↪ Fin M) (g₁ : GL (Fin N) R) (g₂ : GL (Fin
    M) R) (hin : ∀ i₁ i₂, g₂⁻¹.1 (e i₁) (e i₂) = g₁⁻¹.1 i₁ i₂) (hout : ∀ i k, k ∉ Set.range e →
    g₂⁻¹.1 (e i) k = 0) : (glProjAction R N g₁).asIso.hom ≫ embedProj R e = embedProj R e ≫
    (glProjAction R M g₂).asIso.hom := by
  rw [glProjAction_hom_eq, glProjAction_hom_eq, embedProj, ← Proj.map_comp, ← Proj.map_comp]
  refine Proj.map_congr ?_ _ _; rw [SymmetricAlgebra.gradedMap_comp,
    SymmetricAlgebra.gradedMap_comp]; congr 1; apply LinearMap.ext; intro v; funext i
  change Matrix.toLin' g₁⁻¹.1 (embedCoordProj R e v) i = Matrix.toLin' g₂⁻¹.1 v (e i)
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, embedCoordProj, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun k _ hk ↦ by
      rw [hout i k (fun ⟨j, hj⟩ ↦ hk (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)), zero_mul]),
    Finset.sum_map]; exact sum_congr rfl fun j _ ↦ by rw [hin i j]
/-- **Equivariance of `directSumInclLeft`** (`\label{thm:pb-sbm-directsum}`). -/
@[reassoc] theorem directSumInclLeft_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) :
    (glProjAction R N₁ g.1).asIso.hom ≫ directSumInclLeft R N₁ N₂ = directSumInclLeft R N₁ N₂ ≫
    (glProjAction R (N₁ + N₂) (blockDirectSumHom R N₁ N₂ g)).asIso.hom := projMap_equiv_embed R _
    g.1 _ (fun i₁ i₂ ↦ by rw [← map_inv]; exact blockDirectSum_entry R N₁ N₂ g⁻¹ (.inl i₁) (.inl
      i₂)) (fun i k hk ↦ by rw [← map_inv]; exact (blockDirectSum_off R N₁ N₂ g⁻¹).1 i k hk)
/-- **Equivariance of `directSumInclRight`** (`\label{thm:pb-sbm-directsum}`). -/
@[reassoc] theorem directSumInclRight_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) :
    (glProjAction R N₂ g.2).asIso.hom ≫ directSumInclRight R N₁ N₂ = directSumInclRight R N₁ N₂ ≫
    (glProjAction R (N₁ + N₂) (blockDirectSumHom R N₁ N₂ g)).asIso.hom := projMap_equiv_embed R _
    g.2 _ (fun i₁ i₂ ↦ by rw [← map_inv]; exact blockDirectSum_entry R N₁ N₂ g⁻¹ (.inr i₁) (.inr
      i₂)) (fun i k hk ↦ by rw [← map_inv]; exact (blockDirectSum_off R N₁ N₂ g⁻¹).2 i k hk)
/-- Direct-sum subspace images are disjoint (`\label{thm:pb-sbm-directsum}`). -/
theorem disjoint_range_directSumIncl (N₁ N₂ : ℕ) : Disjoint (Set.range (directSumInclLeft R N₁
    N₂).base) (Set.range (directSumInclRight R N₁ N₂).base) := by
  rw [Set.disjoint_left]; rintro _ ⟨y₁, rfl⟩ ⟨y₂, hy⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_projBasicOpen_eq_top R N₁).ge (Set.mem_univ y₁))
  let c := finSumFinEquiv (Sum.inl i : Fin N₁ ⊕ Fin N₂)
  have hmap {N : ℕ} (e : Fin N ↪ Fin (N₁ + N₂)) : SymmetricAlgebra.gradedMap R (embedCoordProj R e)
      (projCoord R (N₁ + N₂) c) = _root_.SymmetricAlgebra.ι R _ (embedCoordProj R e (Pi.single c
      1)) := by rw [SymmetricAlgebra.gradedMap_apply]; exact SymmetricAlgebra.map_apply_ι R _ _
  have h1 : directSumInclLeft R N₁ N₂ y₁ ∈ projBasicOpen R (N₁ + N₂) c := (SetLike.ext_iff.mp (by
    dsimp only [directSumInclLeft, embedProj]; rw [projBasicOpen_eq, projBasicOpen_eq,
      Proj.map_preimage_basicOpen, hmap]; congr 2; funext _; simp [c, embedCoordProj,
      Pi.single_apply] : directSumInclLeft R N₁ N₂ ⁻¹ᵁ projBasicOpen R _ c = _) y₁).mpr hi
  rw [← hy] at h1; exact (SetLike.ext_iff.mp (show directSumInclRight R N₁ N₂ ⁻¹ᵁ projBasicOpen R _
    c = ⊥ by dsimp only [directSumInclRight, embedProj]; rw [projBasicOpen_eq,
      Proj.map_preimage_basicOpen, hmap, show embedCoordProj R _ (Pi.single c 1) = 0 by
        funext _; exact Pi.single_eq_of_ne (fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h)) 1,
      map_zero, Proj.basicOpen_zero]) y₂).mp h1
private def embedProj_pullbackO1Iso {N M : ℕ} (e : Fin N ↪ Fin M) : (Scheme.Modules.pullback
    (embedProj R e)).obj (Proj.twistingSheaf (symHom R M) 1) ≅ Proj.twistingSheaf (symHom R N) 1 :=
  @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap (SymmetricAlgebra.gradedMap R (embedCoordProj R e))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (embedCoordProj_surj R e)) 1)
    (isIso_pullbackTwistingSheafMap _ _ 1)
/-- Pullback of `𝒪(1)` along `directSumInclLeft` (`\label{thm:pb-sbm-directsum}`). -/
def directSumInclLeftPullbackO1Iso (N₁ N₂ : ℕ) : (Scheme.Modules.pullback (directSumInclLeft R N₁
    N₂)).obj (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin (N₁ + N₂) → R)) 1) ≅
    Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin N₁ → R)) 1 :=
  embedProj_pullbackO1Iso R _
/-- Pullback of `𝒪(1)` along `directSumInclRight` (`\label{thm:pb-sbm-directsum}`). -/
def directSumInclRightPullbackO1Iso (N₁ N₂ : ℕ) : (Scheme.Modules.pullback (directSumInclRight R N₁
    N₂)).obj (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin (N₁ + N₂) → R)) 1) ≅
    Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin N₂ → R)) 1 :=
  embedProj_pullbackO1Iso R _
private theorem kummer_embed_retract {H : Type u} [Group H] {N M : ℕ} (e : Fin N ↪ Fin M) (φ₁ : H →*
    GL (Fin N) R) (φ₂ : H →* GL (Fin M) R) (hφ_in : ∀ (h : H) (i₁ i₂ : Fin N), (φ₂ h).1 (e i₁) (e
    i₂) = (φ₁ h).1 i₁ i₂) (hφ_out : ∀ (h : H) (i : Fin N) (k : Fin M), k ∉ Set.range e → (φ₂ h).1 (e
    i) k = 0) (hιEq : ∀ h, (((glProjAction R N).comp φ₁) h).asIso.hom ≫ embedProj R e = embedProj R
    e ≫ (glProjAction R M (φ₂ h)).asIso.hom) (n : ℕ) (hnP : IsUnit (n : Γ(projSpaceScheme R N, ⊤)))
    : let ρ := (glProjAction R N).comp φ₁
    let hp : ∀ h, (ρ h).asIso.hom ≫ projSpaceToSpec R N = projSpaceToSpec R N := fun h ↦
      glProjAction_hom_projSpaceToSpec R N (φ₁ h)
    equivProjKummerFirstChern (H := H) (ρ := ρ) hp (embedProj R e) (embedProj_toSpec R e) φ₂ hιEq n
        hnP = equivProjKummerFirstChern (H := H) (ρ := ρ) hp (𝟙 (projSpaceScheme R N)) (id_comp _)
        φ₁ (fun _ ↦ by simp [ρ]) n hnP := by
  classical
  intro ρ hp; unfold equivProjKummerFirstChern equivProjO1Class; congr 1
  apply congrArg (equivSheafH (gmEquivEtaleSheaf _ _ ρ))
  let P₁ := equivProjTautPreTorsor (H := H) (ρ := ρ) hp (𝟙 _) (id_comp _) φ₁ (fun _ ↦ by simp [ρ])
  let P₂ := equivProjTautPreTorsor (H := H) (ρ := ρ) hp (embedProj R e) (embedProj_toSpec R e) φ₂
    hιEq
  let τ : P₁.presheaf ⟶ P₂.presheaf :=
    { app := fun U ↦ ↾fun y ↦ ⟨Function.extend e y.1 0, by
        obtain ⟨hspan, hrep⟩ := y.2
        refine ⟨eq_top_iff.mpr (le_trans (le_of_eq hspan.symm) (span_le.mpr (by
          rintro _ ⟨i, rfl⟩; exact subset_span ⟨e i, e.injective.extend_apply y.1 0 i⟩))), ?_⟩
        rw [comp_id] at hrep; symm; refine (congrArg (· ≫ embedProj R e) hrep.symm).trans ?_
        rw [embedProj, fromOfGlobalSections_map]; congr 1; refine symRingHom_ext R (fun r ↦ by
          change symCoordHom R _ y.1 (SymmetricAlgebra.gradedMap R _ (algebraMap R _ r)) = _
          rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes, symCoordHom_algebraMap,
            symCoordHom_algebraMap]) (fun k ↦ by
          change symCoordHom R _ y.1 (SymmetricAlgebra.gradedMap R _ (projCoord R M k)) = _
          rw [SymmetricAlgebra.gradedMap_apply, symCoordHom_projCoord]
          change symCoordHom R _ y.1 (SymmetricAlgebra.map R (embedCoordProj R e)
            (_root_.SymmetricAlgebra.ι R _ (Pi.single k 1))) = _
          rw [SymmetricAlgebra.map_apply_ι]; by_cases hk : k ∈ Set.range e
          · obtain ⟨i, rfl⟩ := hk; rw [show embedCoordProj R e (Pi.single (e i) 1) = Pi.single i 1
              by funext _; simp [embedCoordProj, Pi.single_apply, e.injective.eq_iff]]
            exact (symCoordHom_projCoord R _ y.1 i).trans (e.injective.extend_apply y.1 0 i).symm
          · rw [show embedCoordProj R e (Pi.single k 1) = 0 by
              funext j; exact Pi.single_eq_of_ne (fun hj ↦ hk ⟨j, hj⟩) 1, map_zero, map_zero,
              Function.extend_apply' _ _ _ hk]; rfl)⟩
      naturality := fun _ V α ↦ by
        ext y; apply Subtype.ext; funext k; let g := α.unop.groupElem; let ℓ := α.unop.left
        dsimp only [P₁, P₂, equivProjTautPreTorsor, equivProjTautPresheaf]; symm
        let bV := bSec R (etaleHom V.unop ≫ projSpaceToSpec R N) ⊤
        change ∑ m, bV ((φ₂ g).1 m k) * ℓ.appTop.hom (Function.extend e y.1 0 m) =
          Function.extend e (fun i ↦ ∑ m₁, bV ((φ₁ g).1 m₁ i) * ℓ.appTop.hom (y.1 m₁)) 0 k
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun m _ hm ↦ by
          rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ ↦ hm (Finset.mem_map.mpr
            ⟨i, Finset.mem_univ _, hi⟩)), Pi.zero_apply, map_zero, mul_zero]), Finset.sum_map]
        by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk; rw [e.injective.extend_apply]
          exact sum_congr rfl fun _ _ ↦ by rw [hφ_in, e.injective.extend_apply]
        · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hφ_out _ j k hk, map_zero, zero_mul] }
  exact (mk_eq_mk_of_hom (P₁.sheafifyLift (τ ≫ P₂.toSheafify) (fun U g y ↦ by
    simp only [NatTrans.comp_app, types_comp_apply]; rw [← P₂.toSheafify_smul]; congr 1
    apply Subtype.ext; funext k; change Function.extend e (fun i ↦ (gmUnitsEquiv U g : _) * y.1 i)
      0 k = (gmUnitsEquiv U g : _) * Function.extend e y.1 0 k
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk; simp [e.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hk]))).symm
/-- **Kummer Compatibility for `directSumInclLeft`** (`\label{thm:pb-sbm-directsum}`). -/
theorem directSumInclLeft_equivKummerFirstChern (N₁ N₂ n : ℕ) (hn : IsUnit (n : R)) :
    let ρ₁ := (glProjAction R N₁).comp (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R))
    let hp₁ : ∀ g, (ρ₁ g).asIso.hom ≫ projSpaceToSpec R N₁ = projSpaceToSpec R N₁ := fun g ↦
      glProjAction_hom_projSpaceToSpec R N₁ g.1
    let hnP : IsUnit (n : Γ(projSpaceScheme R N₁, ⊤)) := by
      simpa only [map_natCast] using hn.map (baseScalarToSections R (projSpaceToSpec R N₁) ⊤)
    equivProjKummerFirstChern (H := GL (Fin N₁) R × GL (Fin N₂) R) (ρ := ρ₁) hp₁ (directSumInclLeft
      R N₁ N₂) (directSumInclLeft_comp_projSpaceToSpec R N₁ N₂) (blockDirectSumHom R N₁ N₂)
      (directSumInclLeft_equivariant R N₁ N₂) n hnP = equivProjKummerFirstChern (H := GL (Fin N₁) R
      × GL (Fin N₂) R) (ρ := ρ₁) hp₁ (𝟙 (projSpaceScheme R N₁)) (id_comp _) (MonoidHom.fst (GL (Fin
      N₁) R) (GL (Fin N₂) R)) (fun _ ↦ by simp [ρ₁]) n hnP :=
  kummer_embed_retract R (Function.Embedding.inl.trans finSumFinEquiv.toEmbedding)
    (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) (blockDirectSumHom R N₁ N₂) (fun g i₁ i₂ ↦
    blockDirectSum_entry R N₁ N₂ g (.inl i₁) (.inl i₂)) (fun g ↦ (blockDirectSum_off R N₁ N₂ g).1)
    (directSumInclLeft_equivariant R N₁ N₂) n _
/-- **Kummer Compatibility for `directSumInclRight`** (`\label{thm:pb-sbm-directsum}`). -/
theorem directSumInclRight_equivKummerFirstChern (N₁ N₂ n : ℕ) (hn : IsUnit (n : R)) :
    let ρ₂ := (glProjAction R N₂).comp (MonoidHom.snd (GL (Fin N₁) R) (GL (Fin N₂) R))
    let hp₂ : ∀ g, (ρ₂ g).asIso.hom ≫ projSpaceToSpec R N₂ = projSpaceToSpec R N₂ := fun g ↦
      glProjAction_hom_projSpaceToSpec R N₂ g.2
    let hnP : IsUnit (n : Γ(projSpaceScheme R N₂, ⊤)) := by
      simpa only [map_natCast] using hn.map (baseScalarToSections R (projSpaceToSpec R N₂) ⊤)
    equivProjKummerFirstChern (H := GL (Fin N₁) R × GL (Fin N₂) R) (ρ := ρ₂) hp₂ (directSumInclRight
      R N₁ N₂) (directSumInclRight_comp_projSpaceToSpec R N₁ N₂) (blockDirectSumHom R N₁ N₂)
      (directSumInclRight_equivariant R N₁ N₂) n hnP = equivProjKummerFirstChern (H := GL (Fin N₁) R
      × GL (Fin N₂) R) (ρ := ρ₂) hp₂ (𝟙 (projSpaceScheme R N₂)) (id_comp _) (MonoidHom.snd (GL (Fin
      N₁) R) (GL (Fin N₂) R)) (fun _ ↦ by simp [ρ₂]) n hnP :=
  kummer_embed_retract R (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding)
    (MonoidHom.snd (GL (Fin N₁) R) (GL (Fin N₂) R)) (blockDirectSumHom R N₁ N₂) (fun g i₁ i₂ ↦
    blockDirectSum_entry R N₁ N₂ g (.inr i₁) (.inr i₂)) (fun g ↦ (blockDirectSum_off R N₁ N₂ g).2)
    (directSumInclRight_equivariant R N₁ N₂) n _
end DirectSumInclusions
/-! ### 4. Closed Parameter-Free Ground Witness (`N₁ = 2, N₂ = 2`, `ℤ[1/3]`) and Sharpness -/
/-- **Ground Witness (`N₁ = N₂ = 2`, `ℤ[1/3]`, mod `3^m`)** (`\label{prop:pb-sbm-ground}`). -/
theorem ground_segreBundleMap_zInvThree (m : ℕ) :
    let R := Localization.Away (3 : ℤ)
    have h3 : IsUnit ((3 ^ m : ℕ) : R) := by
      simpa only [Nat.cast_pow] using (show IsUnit ((3 : ℕ) : R) by
        simpa using IsLocalization.Away.algebraMap_isUnit (S := R) (3 : ℤ)).pow m
    let u := isUnit_natCast_projProd R 2 2 (3 ^ m) h3
    IsClosedImmersion (segreMap R 2 2) ∧
    (∀ g : GL (Fin 2) R × GL (Fin 2) R, (prodProjAction R 2 2 g).asIso.hom ≫ segreMap R 2 2 =
      segreMap R 2 2 ≫ (glProjAction R (2 * 2) (kroneckerGL R 2 2 g)).asIso.hom) ∧
    equivProjKummerFirstChern (prodProjAction_hom_toSpec R 2 2) (segreMap R 2 2)
      (segreMap_comp_projSpaceToSpec R 2 2) (kroneckerGL R 2 2) (segreMap_equivariant R 2 2) (3 ^ m)
      u = equivProjKummerFirstChern (prodProjAction_hom_toSpec R 2 2) (projProdFst R 2 2) rfl
      (MonoidHom.fst (GL (Fin 2) R) (GL (Fin 2) R)) (prodProjAction_hom_fst R 2 2) (3 ^ m) u +
      equivProjKummerFirstChern (prodProjAction_hom_toSpec R 2 2) (projProdSnd R 2 2)
      (projProdSnd_comp_projSpaceToSpec R 2 2) (MonoidHom.snd (GL (Fin 2) R) (GL (Fin 2) R))
      (prodProjAction_hom_snd R 2 2) (3 ^ m) u ∧
    IsClosedImmersion (directSumInclLeft R 2 2) ∧ IsClosedImmersion (directSumInclRight R 2 2) ∧
      Disjoint (Set.range (directSumInclLeft R 2 2).base)
        (Set.range (directSumInclRight R 2 2).base) := by
  intro R h3 _; exact ⟨isClosedImmersion_segreMap R 2 2, segreMap_equivariant R 2 2,
    segre_equivKummerFirstChern_add R 2 2 (3 ^ m) h3, isClosedImmersion_directSumInclLeft R 2 2,
    isClosedImmersion_directSumInclRight R 2 2, disjoint_range_directSumIncl R 2 2⟩
/-- **Sharpness 1**: `3` is non-unit in `ℤ` (`\label{prop:pb-sbm-sharp}`). -/
theorem sharpness_kummer_modulus_invertible : ¬ IsUnit ((3 : ℕ) : ℤ) := by
  rw [Int.isUnit_iff]; omega
/-- **Sharpness 2**: Segre quadric relation (`\label{prop:pb-sbm-sharp}`). -/
theorem sharpness_segre_quadric_relation (R : Type u) [CommRing R] (i j : Fin 2) : segreChartCoords
    R 2 2 i j (finProdFinEquiv (0, 0)) * segreChartCoords R 2 2 i j (finProdFinEquiv (1, 1)) =
    segreChartCoords R 2 2 i j (finProdFinEquiv (0, 1)) * segreChartCoords R 2 2 i j
    (finProdFinEquiv (1, 0)) := by simp only [segreChartCoords_apply]; ring
/-- **Sharpness 3**: `kroneckerGL ≠ blockDirectSumHom` (`\label{prop:pb-sbm-sharp}`). -/
theorem sharpness_kronecker_ne_blockDirectSum :
    let R := Localization.Away (3 : ℤ)
    ∃ g : GL (Fin 2) R × GL (Fin 2) R, kroneckerGL R 2 2 g ≠ blockDirectSumHom R 2 2 g := by
  intro R; let u3 : Rˣ := (IsLocalization.Away.algebraMap_isUnit (S := R) (3 : ℤ)).unit
  let g₁ : GL (Fin 2) R := diagonalTorusHom R 2 (fun _ : Fin 2 ↦ u3)
  refine ⟨(g₁, 1), fun h ↦ ?_⟩; let idx : Fin 4 := finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))
  have h11 := congrArg (fun M : GL (Fin 4) R ↦ M.1 idx idx) h
  rw [show (kroneckerGL R 2 2 (g₁, 1)).1 idx idx = (u3 : R) by
        dsimp only [idx]; rw [coe_kroneckerGL_apply]; simp [g₁],
      show (blockDirectSumHom R 2 2 (g₁, 1)).1 idx idx = 1 by
        rw [show idx = finSumFinEquiv (Sum.inr (1 : Fin 2)) from rfl, blockDirectSum_entry]; simp]
    at h11
  have hzero : algebraMap ℤ R (2 : ℤ) = 0 := by
    have hsub := congrArg (· - algebraMap ℤ R 1) (show algebraMap ℤ R (3 : ℤ) = algebraMap ℤ R 1 by
      simpa [u3] using h11); rw [← map_sub, sub_self] at hsub; simpa using hsub
  obtain ⟨⟨_, k, rfl⟩, hmul⟩ := (IsLocalization.map_eq_zero_iff (.powers (3 : ℤ)) R 2).mp hzero
  exact absurd (hmul : (3 : ℤ) ^ k * 2 = 0) (by positivity)
end PaperLib.NumberTheory.Iwasawa.ProjBundle.SegreBundleMap
