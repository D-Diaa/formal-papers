/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.QuadricBertini
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjLinePoincare
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerSpreadSmooth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.VeroneseDualPencil
public import PaperLib.RingTheory.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Flat.Fiber.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.RegularLocalRing.Maximal
import TauCeti.RingTheory.Smooth.Fiber.Regular
import TauCeti.RingTheory.Smooth.Regular

/-!
# Lefschetz Pencil Foundational Geometry: Projective Embeddings, Slices, and Regularity

Foundational machinery for Lefschetz pencils (*SGA 7 II*, Exposé XVII, Thm. 2.5) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): projective embeddings over commutative
rings, hyperplane slices and their base-change functoriality, chart coordinate homomorphisms,
residue-field algebraicity, regular-local smoothness criteria, and degree-`1` Bertini avoidance.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite
open TopologicalSpace IsLocalRing HomogeneousLocalization PaperLib
open CommRingCat (ofHom)
open TauCeti (dehomogenize)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped BigOperators LinearAlgebra.Projectivization Matrix TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev stdOpen (R : Type) [CommRing R] {M : ℕ} (l : Fin (M + 1)) :=
  Proj.basicOpen (projSpaceGraded R M) (X l)

/-- Algebraic smoothness of relative dimension `d` implies scheme smoothness on `Spec`. -/
theorem specSmoothOfAlg {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)
    [Algebra.SmoothOfRelativeDimension d R S] :
    SmoothOfRelativeDimension d (Spec.map (ofHom (algebraMap R S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d),
    ← RingHom.smoothOfRelativeDimension_iff_locally]
  exact RingHom.smoothOfRelativeDimension_algebraMap.mpr inferInstance

/-- Scheme smoothness of relative dimension `d` on `Spec` implies algebraic smoothness. -/
theorem algSmoothOfSpec {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)
    (h : SmoothOfRelativeDimension d (Spec.map (ofHom (algebraMap R S)))) :
    Algebra.SmoothOfRelativeDimension d R S := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d),
    ← RingHom.smoothOfRelativeDimension_iff_locally] at h
  exact RingHom.smoothOfRelativeDimension_algebraMap.mp h

/-- On an affine open `U` of `f : Y ⟶ Spec R`, `hU.fromSpec ≫ f` is `Spec.map` of `appLE ⊤ U`. -/
theorem fromSpec_comp_eq_SpecMap {R : CommRingCat.{0}} {Y : Scheme.{0}} (f : Y ⟶ Spec R)
    {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

private lemma isMaximal_map_mk {A : Type} [CommRing A] {a : A} {m : Ideal A} [m.IsMaximal]
    (ham : a ∈ m) : (m.map (Ideal.Quotient.mk (Ideal.span {a}))).IsMaximal := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  let e := DoubleQuot.quotQuotEquivQuotOfLE ((Ideal.span_singleton_le_iff_mem m).mpr ham)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := A ⧸ m) (by simpa using congrArg e h)⟩, mul_comm, fun {x} hx ↦
      ⟨e.symm (e x)⁻¹, by
        apply e.injective; rw [map_mul, e.apply_symm_apply, map_one,
          mul_inv_cancel₀ fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))]⟩⟩

/-- Faithfully flat descent of `Algebra.SmoothOfRelativeDimension d` along a field extension
`K → L`. -/
theorem algSmoothOfBaseChangeField {K L Q : Type} [Field K] [Field L] [CommRing Q]
    [Algebra K L] [Algebra K Q] (d : ℕ) [Algebra.SmoothOfRelativeDimension d L (L ⊗[K] Q)] :
    Algebra.SmoothOfRelativeDimension d K Q := by
  let f := Spec.map (ofHom (algebraMap K Q)); let g := Spec.map (ofHom (algebraMap K L))
  let e := (pullbackSymmetry f g).trans (pullbackSpecIso K L Q)
  have _ : SmoothOfRelativeDimension d (pullback.snd f g) := by
    rw [show pullback.snd f g = e.hom ≫ Spec.map (ofHom (algebraMap L (L ⊗[K] Q))) by
      rw [← Iso.inv_comp_eq]; dsimp only [e]
      rw [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_snd]
      exact pullbackSpecIso_inv_fst K L Q]
    have _ := specSmoothOfAlg (R := L) (S := L ⊗[K] Q) d
    simpa using smoothOfRelativeDimension_comp 0 d e.hom _
  exact algSmoothOfSpec d (smoothOfRelativeDimension_of_baseChange_field (algebraMap K L) f d)

/-! ### Section 1: Projective Embeddings, Hyperplane Slices, and Chart Coordinates -/
section ProjEmbeddingAndHyperplane

/-- Structure-morphism identity `hU.fromSpec ≫ (Y ↘ Spec K) = Spec.map (baseRing U)`. -/
theorem fromSpec_comp_over_eq_SpecMap_baseRing {K : Type} [CommRing K] {Y : Scheme.{0}}
    [Y.Over (Spec (.of K))] {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ (Y ↘ Spec (.of K)) =
      Spec.map ((Y.baseRingToStructurePresheaf K).app (op U)) := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]; exact fromSpec_comp_eq_SpecMap _ hU

/-- Any affine open of a smooth `R`-scheme of relative dimension `d` has smooth section ring. -/
theorem smooth_algebra_of_isAffineOpen {R : CommRingCat.{0}} {d : ℕ} {Y : Scheme.{0}}
    (f : Y ⟶ Spec R) [SmoothOfRelativeDimension d f] {U : Y.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra R Γ(Y, U) := ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
    Algebra.SmoothOfRelativeDimension d R Γ(Y, U) := by
  let φ := (Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top
  let _ : Algebra R Γ(Y, U) := φ.hom.toAlgebra
  refine algSmoothOfSpec d ?_
  rw [show Spec.map (ofHom (algebraMap R Γ(Y, U))) = hU.fromSpec ≫ f from
    (fromSpec_comp_eq_SpecMap f hU).symm]
  simpa using smoothOfRelativeDimension_comp 0 d hU.fromSpec f

/-- Canonical isomorphism `projSpaceOver R n ≅ Proj R[X₀, …, Xₙ]` over `Spec R`. -/
@[expose] def projSpaceMvIso (R : CommRingCat.{0}) (n : ℕ) :
    (projSpaceOver R n).left ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  let e := AlgEquiv.quotientBot R (MvPolynomial (Fin (n + 1)) R)
  Proj.mapIso
    { __ := e.symm.toRingHom
      map_mem := fun {_ _} hp ↦ (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨_, hp, rfl⟩ }
    { __ := e.toRingHom
      map_mem := fun {_ _} hq ↦
        let ⟨_, hp, h⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq; h ▸ hp }
    e.symm_apply_apply e.apply_symm_apply

/-- `projSpaceMvIso R n` commutes with the structure morphisms to `Spec R`. -/
@[simp] theorem projSpaceMvIso_hom_toSpecCoeff (R : CommRingCat.{0}) (n : ℕ) :
    (projSpaceMvIso R n).hom ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) =
      (projSpaceOver R n).hom :=
  (congrArg (· ≫ _) (Proj.mapIso_hom _ _ _ _)).trans
    (Proj.map_toSpecCoeff _ _ _ fun _ ↦ Subtype.ext rfl)

/-- Base-change property of `R[X₀, …, Xₙ] → S[X₀, …, Xₙ]` for any `R`-algebra `S`. -/
theorem mvPolynomial_isBaseChange (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) :
    IsBaseChange S (AlgHom.mk (R := R) (MvPolynomial.map (algebraMap R S) (σ := Fin (n + 1)))
      fun r ↦ by simp [MvPolynomial.algebraMap_eq]).toLinearMap := by
  let bR := MvPolynomial.basisMonomials (Fin (n + 1)) R
  let bS := MvPolynomial.basisMonomials (Fin (n + 1)) S
  rw [show (AlgHom.mk (R := R) (MvPolynomial.map (algebraMap R S) (σ := Fin (n + 1))) _).toLinearMap
      = (Finsupp.linearCombination R bS).comp bR.repr.toLinearMap from bR.ext fun s ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.linearCombination_single, one_smul]
    change MvPolynomial.map (algebraMap R S) (monomial s (1 : R)) = monomial s (1 : S)
    rw [MvPolynomial.map_monomial, map_one]]
  exact IsBaseChange.comp_equiv bR.repr _ (IsBaseChange.of_basis R bS)

/-- Graded polynomial base-change homomorphism `R[X₀, …, Xₙ] →+*ᵍ S[X₀, …, Xₙ]`. -/
@[expose] def mvPolyBaseChangeGradedHom {R S : CommRingCat.{0}} (φ : R ⟶ S) (N : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S where
  toRingHom := MvPolynomial.map φ.hom
  map_mem := fun {d p} hp ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule d p).mp hp).map φ.hom)

/-- Induced morphism `Proj S[X₀, …, Xₙ] ⟶ Proj R[X₀, …, Xₙ]` from `φ : R ⟶ S`. -/
@[expose] def mvPolyBaseChangeProj {R S : CommRingCat.{0}} (φ : R ⟶ S) (N : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  let _ : Algebra R S := φ.hom.toAlgebra
  Proj.map (mvPolyBaseChangeGradedHom φ N)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ (mvPolyBaseChangeGradedHom φ N)
      (fun r ↦ by change MvPolynomial.map φ.hom (C r) = C (φ.hom r); exact MvPolynomial.map_C _ _)
      (mvPolynomial_isBaseChange R S N))

/-- Functoriality of `mvPolyBaseChangeProj` under composition `f ≫ g = fg`. -/
theorem mvPolyBaseChangeProj_comp {R R' S : CommRingCat.{0}} (f : R ⟶ R') (g : R' ⟶ S)
    {fg : R ⟶ S} (hfg : f ≫ g = fg) (N : ℕ) :
    mvPolyBaseChangeProj g N ≫ mvPolyBaseChangeProj f N = mvPolyBaseChangeProj fg N := by
  dsimp only [mvPolyBaseChangeProj]; rw [← Proj.map_comp]
  exact Proj.map_congr (DFunLike.ext _ _ fun p ↦ by
    change MvPolynomial.map g.hom (MvPolynomial.map f.hom p) = MvPolynomial.map fg.hom p
    rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, hfg]) _ _

/-- Pullback square for `Proj` of `R[X₀, …, Xₙ] → S[X₀, …, Xₙ]`. -/
theorem isPullback_mvPolyBaseChange {R S : CommRingCat.{0}} (φ : R ⟶ S) (N : ℕ) :
    IsPullback (mvPolyBaseChangeProj φ N)
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S))
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) (Spec.map φ) :=
  let _ : Algebra R S := φ.hom.toAlgebra
  Proj.isPullback_map_of_isBaseChange _ (mvPolyBaseChangeGradedHom φ N)
    (fun r ↦ by change MvPolynomial.map φ.hom (C r) = C (φ.hom r); exact MvPolynomial.map_C _ _)
    (mvPolynomial_isBaseChange R S N)

/-- Base-change of a projective embedding `i : Y ⟶ Proj R[X₀, …, Xₙ]` along `φ : R ⟶ S`. -/
@[expose] def baseChangeProjEmb {R S : CommRingCat.{0}} (φ : R ⟶ S) {N : ℕ}
    {Y : Over (Spec R)} (i : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) = Y.hom) :
    pullback Y.hom (Spec.map φ) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) :=
  pullback.lift (pullback.fst Y.hom (Spec.map φ) ≫ i) (pullback.snd Y.hom (Spec.map φ))
    (by rw [Category.assoc, hi, pullback.condition]) ≫
    (isPullback_mvPolyBaseChange φ N).isoPullback.inv

/-- `baseChangeProjEmb φ i hi` lies over `Spec S`. -/
@[simp] theorem baseChangeProjEmb_toSpecCoeff {R S : CommRingCat.{0}} (φ : R ⟶ S) {N : ℕ}
    {Y : Over (Spec R)} (i : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) = Y.hom) :
    baseChangeProjEmb φ i hi ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) =
      pullback.snd Y.hom (Spec.map φ) := by
  have hpb := isPullback_mvPolyBaseChange φ N
  rw [baseChangeProjEmb, Category.assoc,
    show hpb.isoPullback.inv ≫ Proj.toSpecCoeff _ = pullback.snd _ _ from
      (Iso.inv_comp_eq _).mpr hpb.isoPullback_hom_snd.symm, pullback.lift_snd]

/-- `baseChangeProjEmb φ i hi` is the base change of `i` along `Proj R[X] ← Proj S[X]`. -/
theorem isPullback_baseChangeProjEmb {R S : CommRingCat.{0}} (φ : R ⟶ S) {N : ℕ}
    {Y : Over (Spec R)} (i : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) = Y.hom) :
    IsPullback (pullback.fst Y.hom (Spec.map φ)) (baseChangeProjEmb φ i hi) i
      (mvPolyBaseChangeProj φ N) := by
  have hpb := isPullback_mvPolyBaseChange φ N
  have htot : IsPullback (pullback.fst Y.hom (Spec.map φ))
      (baseChangeProjEmb φ i hi ≫ Proj.toSpecCoeff _) (i ≫ Proj.toSpecCoeff _) (Spec.map φ) := by
    rw [baseChangeProjEmb_toSpecCoeff, hi]; exact IsPullback.of_hasPullback Y.hom (Spec.map φ)
  have htop : pullback.fst Y.hom (Spec.map φ) ≫ i =
      baseChangeProjEmb φ i hi ≫ mvPolyBaseChangeProj φ N := by
    rw [baseChangeProjEmb, Category.assoc,
      show hpb.isoPullback.inv ≫ mvPolyBaseChangeProj φ N = pullback.fst _ _ from
        (Iso.inv_comp_eq _).mpr hpb.isoPullback_hom_fst.symm, pullback.lift_fst]
  exact (IsPullback.of_right htot.flip htop.symm hpb.flip).flip

/-- `baseChangeProjEmb φ i hi` preserves closed immersions. -/
instance instIsClosedImmersion_baseChangeProjEmb {R S : CommRingCat.{0}} (φ : R ⟶ S) {N : ℕ}
    {Y : Over (Spec R)} (i : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    [IsClosedImmersion i]
    (hi : i ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) = Y.hom) :
    IsClosedImmersion (baseChangeProjEmb φ i hi) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_baseChangeProjEmb φ i hi) inferInstance


private lemma isHomogeneous_rename_equiv {R σ τ : Type*} [CommRing R] (e : σ ≃ τ) {d : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.renameEquiv R e p).IsHomogeneous d := by
  change (MvPolynomial.rename e p).IsHomogeneous d; intro s hs
  have hs_eq : s = Finsupp.mapDomain e (Finsupp.comapDomain e s e.injective.injOn) := by
    ext t; simp [Finsupp.mapDomain_equiv_apply]
  rw [hs_eq] at hs ⊢; rw [MvPolynomial.coeff_rename_mapDomain e e.injective] at hs
  simpa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index] using hp hs


/-- Homogeneous linear form `∑ r, H r · X r` in `R[X₀, …, X_N]`. -/
@[expose] def linearFormPoly {R : Type*} [CommRing R] {N : ℕ} (H : Fin (N + 1) → R) :
    MvPolynomial (Fin (N + 1)) R := ∑ r : Fin (N + 1), C (H r) * X r

@[simp] theorem linearFormPoly_eq {R : Type*} [CommRing R] {N : ℕ} (H : Fin (N + 1) → R) :
    linearFormPoly H = ∑ r : Fin (N + 1), C (H r) * X r := rfl

/-- `linearFormPoly H` is homogeneous of degree `1`. -/
theorem linearFormPoly_mem_graded {R : Type*} [CommRing R] {N : ℕ} (H : Fin (N + 1) → R) :
    linearFormPoly H ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 1 :=
  Submodule.sum_mem _ fun r _ ↦ by
    simpa only [zero_add] using SetLike.mul_mem_graded
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C (Fin (N + 1)) (H r)))
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R r))

/-- Homogeneous ideal generated by the linear form `linearFormPoly H`. -/
@[expose] def linearHomogIdeal {R : Type*} [CommRing R] {N : ℕ} (H : Fin (N + 1) → R) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  ⟨Ideal.span {linearFormPoly H},
    Ideal.isHomogeneous_span_singleton _ ⟨1, linearFormPoly_mem_graded H⟩⟩

@[simp] theorem linearHomogIdeal_toIdeal {R : Type*} [CommRing R] {N : ℕ} (H : Fin (N + 1) → R) :
    (linearHomogIdeal H).toIdeal = Ideal.span {linearFormPoly H} := rfl

/-- Graded quotient map `R[X₀, …, X_N] →+*ᵍ R[X₀, …, X_N] / I` over any commutative ring. -/
@[expose] def gradedQuotientMkRing {R : Type} [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem hx := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) I.toIdeal).mpr ⟨_, hx, rfl⟩

/-- Closed immersion `Proj (R[X₀, …, X_N] / I) ↪ Proj R[X₀, …, X_N]` over any commutative ring. -/
@[expose] def homogClosedInclRing {R : Type} [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    Proj I.quotientGrading ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  Proj.map (gradedQuotientMkRing I) (HomogeneousIdeal.irrelevant_le_map_of_surjective _
    fun y ↦ Ideal.Quotient.mk_surjective y)

instance instIsClosedImmersion_homogClosedInclRing {R : Type} [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    IsClosedImmersion (homogClosedInclRing I) :=
  Proj.isClosedImmersion_map (gradedQuotientMkRing I) _ (fun y ↦ Ideal.Quotient.mk_surjective y)

/-- `homogClosedInclRing I` commutes with `Proj.toSpecCoeff`. -/
theorem homogClosedInclRing_toSpecCoeff {R : Type} [CommRing R] {N : ℕ}
    (I : HomogeneousIdeal (projSpaceGraded R N)) :
    homogClosedInclRing I ≫ Proj.toSpecCoeff (projSpaceGraded R N) =
      Proj.toSpecCoeff I.quotientGrading :=
  Proj.map_toSpecCoeff (projSpaceGraded R N) (gradedQuotientMkRing I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective)
    fun _ ↦ Subtype.ext rfl

/-- Homogeneous ideal slice `Y ∩ V₊(I)` over any commutative ring `R`. -/
abbrev homogSliceRing {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) : Scheme.{0} :=
  pullback i_Y (homogClosedInclRing I)

/-- Closed immersion `Y ∩ V₊(I) ↪ Y` over any commutative ring `R`. -/
abbrev homogSliceProjRing {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)) :
    homogSliceRing i_Y I ⟶ Y := pullback.fst i_Y (homogClosedInclRing I)

/-- Hyperplane slice `Y ∩ V₊(H)` of a projective scheme `i_Y : Y ⟶ Proj R[X₀, …, X_N]`. -/
abbrev hyperplaneSlice {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) : Scheme.{0} := homogSliceRing i_Y (linearHomogIdeal H)

/-- Closed immersion `hyperplaneSlice i_Y H ⟶ Y`. -/
abbrev hyperplaneSliceProj {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) : hyperplaneSlice i_Y H ⟶ Y := homogSliceProjRing i_Y (linearHomogIdeal H)

/-- Open hyperplane complement `Y \ V₊(H) = i_Y⁻¹(D₊(L_H))` as an open of `Y.left`. -/
@[expose] def hyperplaneComplementOpen {R : CommRingCat.{0}} {N : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) : Y.left.Opens :=
  i_Y ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (linearFormPoly H)

/-- Open hyperplane complement `Y \ V₊(H)` packaged in `Over (Spec R)`. -/
@[expose] def hyperplaneComplementOver {R : CommRingCat.{0}} {N : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) : Over (Spec R) := Over.mk ((hyperplaneComplementOpen i_Y H).ι ≫ Y.hom)

/-- The open immersion `Y \ V₊(H) ↪ Y` in `Over (Spec R)`. -/
@[expose] def hyperplaneComplementImm {R : CommRingCat.{0}} {N : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) : hyperplaneComplementOver i_Y H ⟶ Y :=
  Over.homMk (hyperplaneComplementOpen i_Y H).ι rfl

/-- When `i_Y : Y ↪ Proj R[X₀, …, X_N]` is a closed immersion, `Y \ V₊(H)` is affine. -/
theorem isAffine_hyperplaneComplementOver {R : CommRingCat.{0}} {N : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    [IsClosedImmersion i_Y] (H : Fin (N + 1) → R) :
    IsAffine (hyperplaneComplementOver i_Y H).left :=
  (Proj.isAffineOpen_basicOpen _ (linearFormPoly H) (linearFormPoly_mem_graded H) one_pos).preimage
    i_Y

/-- The range of `Y \ V₊(H) ↪ Y` is the exact set-theoretic complement of `Y ∩ V₊(H) ↪ Y`. -/
theorem range_hyperplaneComplementOver {R : CommRingCat.{0}} {N : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (H : Fin (N + 1) → R) :
    Set.range (hyperplaneComplementImm i_Y H).left = (Set.range (hyperplaneSliceProj i_Y H))ᶜ := by
  ext y; change y ∈ Set.range (hyperplaneComplementOpen i_Y H).ι ↔
    y ∉ Set.range (pullback.fst i_Y (homogClosedInclRing (linearHomogIdeal H)))
  rw [Scheme.Opens.range_ι]
  have hmem : y ∈ Set.range (pullback.fst i_Y (homogClosedInclRing (linearHomogIdeal H))) ↔
      i_Y y ∈ Set.range (homogClosedInclRing (linearHomogIdeal H)) :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨pullback.snd i_Y _ z, by
        rw [← hz, ← Scheme.Hom.comp_apply, ← pullback.condition]; rfl⟩,
     fun ⟨w, hw⟩ ↦ let ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback y w hw.symm; ⟨z, hz⟩⟩
  rw [hmem]
  have hrange_I (x : Proj (projSpaceGraded R N)) :
      x ∈ Set.range (homogClosedInclRing (linearHomogIdeal H)) ↔
        linearFormPoly H ∈ (x : ProjectiveSpectrum (projSpaceGraded R N)).asHomogeneousIdeal := by
    let I := linearHomogIdeal H; refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ?_⟩
    · subst hz; let z' : ProjectiveSpectrum I.quotientGrading := z
      have h0 : Ideal.Quotient.mk I.toIdeal (linearFormPoly H) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change Ideal.Quotient.mk I.toIdeal (linearFormPoly H) ∈ z'.asHomogeneousIdeal
      rw [h0]; exact z'.asHomogeneousIdeal.zero_mem
    · let x' : ProjectiveSpectrum (projSpaceGraded R N) := x
      have hker : RingHom.ker (Ideal.Quotient.mk I.toIdeal) ≤ x'.asHomogeneousIdeal.toIdeal := by
        rw [Ideal.mk_ker]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
      let J := x'.asHomogeneousIdeal.toIdeal.map (Ideal.Quotient.mk I.toIdeal)
      have hcomap : J.comap (Ideal.Quotient.mk I.toIdeal) = x'.asHomogeneousIdeal.toIdeal :=
        (Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective _).trans
          (sup_eq_left.mpr hker)
      have hJ_hom : J.IsHomogeneous I.quotientGrading := fun d a ha ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hb : b ∈ x'.asHomogeneousIdeal.toIdeal := by rwa [← hcomap, Ideal.mem_comap]
        change (DirectSum.decompose I.quotientGrading ((gradedQuotientMkRing I) b) d :
          MvPolynomial (Fin (N + 1)) R ⧸ I.toIdeal) ∈ J
        rw [((gradedQuotientMkRing I).map_directSumDecompose).symm]
        exact Ideal.mem_map_of_mem _ (x'.asHomogeneousIdeal.isHomogeneous d hb)
      exact ⟨⟨⟨J, hJ_hom⟩, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker,
        fun hle' ↦ x'.not_irrelevant_le <| (HomogeneousIdeal.irrelevant_le _).mpr fun d hd F hF ↦ by
          have hJF : Ideal.Quotient.mk I.toIdeal F ∈ J := hle'
            (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((gradedQuotientMkRing I).map_mem hF))
          change F ∈ x'.asHomogeneousIdeal.toIdeal; rwa [← hcomap, Ideal.mem_comap]⟩,
        ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective hcomap)⟩
  rw [hrange_I (i_Y y)]; rfl

/-- Chart identification of `homogIdealSlice i_Z (linearHomogIdeal H)` on an affine open `U`. -/
theorem linearSlice_chart_iso {K : Type} [Field K] {N : ℕ} {Y : Scheme.{0}} [Y.Over (Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))] (H : Fin (N + 1) → K)
    (l : Fin (N + 1)) (U : Y.Opens) (hU : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    let f : Γ(Y, U) := chartCoordAlgHom i_Y l U hUle (dehomogenize l (linearFormPoly H))
    ∃ e : ((homogIdealSliceProj i_Y (linearHomogIdeal H) ⁻¹ᵁ U : _) : Scheme.{0}) ≅
        Spec (.of (Γ(Y, U) ⧸ Ideal.span {f})),
      e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
        (homogIdealSliceProj i_Y (linearHomogIdeal H) ∣_ U) ≫ hU.isoSpec.hom := by
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  obtain ⟨e0, he0⟩ := homogIdealSlice_chart_iso i_Y (linearHomogIdeal H) l U hU hUle
  have hIeq : ((linearHomogIdeal H).toIdeal.map (dehomogenize l)).map
      (chartCoordAlgHom i_Y l U hUle).toRingHom =
      Ideal.span {chartCoordAlgHom i_Y l U hUle (dehomogenize l (linearFormPoly H))} := by
    change ((Ideal.span _).map _).map _ = _
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]; rfl
  let eQ := Scheme.Spec.mapIso
    (Ideal.quotientEquivAlgOfEq Γ(Y, U) hIeq.symm).toRingEquiv.toCommRingCatIso.op
  refine ⟨e0 ≪≫ eQ, ?_⟩; rw [Iso.trans_hom, Category.assoc]
  exact (congrArg (e0.hom ≫ ·) (by
    change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1)).trans he0

/-- Adjunction identity `U.toSpecΓ ≫ Spec.map (ΓSpecIso.inv ≫ g.appTop ≫ U.topIso.hom) = g`. -/
theorem toSpecΓ_comp_SpecMap_appTop {Y : Scheme.{0}} (U : Y.Opens) {A : CommRingCat.{0}}
    (g : (U : Scheme.{0}) ⟶ Spec A) :
    U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ U.topIso.hom) = g := by
  rw [Scheme.Opens.toSpecΓ, Spec.map_comp, Spec.map_comp]; simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Ring-base affine coordinate homomorphism `R[Y₀,…,Y_{N-1}] →+* Γ(Y, U)` on `U ≤ i_Y⁻¹ D₊(X_l)`.
-/
@[expose] def ringChartCoordHom {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (homogeneousSubmodule (Fin (N + 1)) R)) (l : Fin (N + 1))
    (U : Y.Opens) (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) (X l)) :
    MvPolynomial (Fin N) R →+* Γ(Y, U) :=
  let g : (U : Scheme.{0}) ⟶ Spec (.of (MvPolynomial (Fin N) R)) :=
    i_Y.resLE (Proj.basicOpen (projSpaceGraded R N) (X l)) U hUle ≫ (projSpaceChartIso R N l).hom
  ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv ≫ g.appTop ≫ U.topIso.hom).hom

/-- Geometric `Spec` characterization of `ringChartCoordHom`. -/
theorem toSpecΓ_comp_SpecMap_ringChartCoordHom {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (homogeneousSubmodule (Fin (N + 1)) R)) (l : Fin (N + 1))
    (U : Y.Opens) (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) (X l)) :
    U.toSpecΓ ≫ Spec.map (ofHom (ringChartCoordHom i_Y l U hUle)) =
      i_Y.resLE (Proj.basicOpen (projSpaceGraded R N) (X l)) U hUle ≫
        (projSpaceChartIso R N l).hom := toSpecΓ_comp_SpecMap_appTop U _

/-- Over a field `K`, `ringChartCoordHom` agrees pointwise with `chartCoordAlgHom`. -/
theorem ringChartCoordHom_eq_chartCoordAlgHom {K : Type} [Field K] {M : ℕ} {Z : Scheme.{0}}
    [Z.Over (Spec (.of K))] (i_v : Z ⟶ projSpace K M) [i_v.IsOver (Spec (.of K))]
    (l : Fin (M + 1)) (U : Z.Opens) (hU : IsAffineOpen U)
    (hUle : U ≤ i_v ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K M) (X l)) (p : MvPolynomial (Fin M) K) :
    let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    ringChartCoordHom i_v l U hUle p = chartCoordAlgHom i_v l U hUle p := by
  let _ : Algebra K Γ(Z, U) := ((Z.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  have hspec : Spec.map (ofHom (ringChartCoordHom i_v l U hUle)) =
      Spec.map (ofHom (chartCoordAlgHom i_v l U hUle).toRingHom) := by
    rw [← cancel_epi hU.isoSpec.hom, SpecMap_chartCoordAlgHom i_v l U hU hUle,
      hU.isoSpec_hom, toSpecΓ_comp_SpecMap_ringChartCoordHom]
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) p

/-- Universal unit rescaling between local hyperplane equations on overlapping standard charts. -/
theorem ringChartCoordHom_transition_unit {R : Type} [CommRing R] {M : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (projSpaceGraded R M)) [IsClosedImmersion i_Y] (l₁ l₂ : Fin (M + 1)) :
    let U₁ := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l₁)
    let U₂ := i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R M) (X l₂)
    let V := U₁ ⊓ U₂
    ∃ u : Γ(Y, V)ˣ, ∀ H : Fin (M + 1) → R,
      (Y.presheaf.map (homOfLE (inf_le_left : V ≤ U₁)).op).hom
          (ringChartCoordHom i_Y l₁ U₁ le_rfl (dehomogenize l₁ (linearFormPoly H))) =
        (u : Γ(Y, V)) * (Y.presheaf.map (homOfLE (inf_le_right : V ≤ U₂)).op).hom
          (ringChartCoordHom i_Y l₂ U₂ le_rfl (dehomogenize l₂ (linearFormPoly H))) := by
  let 𝒜 := projSpaceGraded R M; let W₁₂ := Proj.basicOpen 𝒜 (X l₁ * X l₂)
  have hW_eq : W₁₂ = stdOpen R l₁ ⊓ stdOpen R l₂ := Proj.basicOpen_mul _ _ _
  let U₁ := i_Y ⁻¹ᵁ stdOpen R l₁; let U₂ := i_Y ⁻¹ᵁ stdOpen R l₂
  let V := U₁ ⊓ U₂; have hV_le : V ≤ i_Y ⁻¹ᵁ W₁₂ := by rw [hW_eq]; exact le_rfl
  have h12 : (X l₁ * X l₂ : MvPolynomial (Fin (M + 1)) R) ∈ 𝒜 2 :=
    SetLike.mul_mem_graded (X_mem_projSpaceGraded R M l₁) (X_mem_projSpaceGraded R M l₂)
  let A₁₂ := Away 𝒜 (X l₁ * X l₂)
  let g₁₂ : (V : Scheme.{0}) ⟶ Spec (.of A₁₂) :=
    i_Y.resLE W₁₂ V hV_le ≫ (Proj.basicOpenIsoSpec 𝒜 (X l₁ * X l₂) h12 two_pos).hom
  let ψ : A₁₂ →+* Γ(Y, V) := ((Scheme.ΓSpecIso (.of A₁₂)).inv ≫ g₁₂.appTop ≫ V.topIso.hom).hom
  have hψ_spec : V.toSpecΓ ≫ Spec.map (ofHom ψ) = g₁₂ := toSpecΓ_comp_SpecMap_appTop V g₁₂
  have hres (l l' : Fin (M + 1)) (hU : V ≤ i_Y ⁻¹ᵁ stdOpen R l)
      (heq : X l₁ * X l₂ = X l * X l') (z : Away 𝒜 (X l)) :
      (Y.presheaf.map (homOfLE hU).op).hom (ringChartCoordHom i_Y l
          (i_Y ⁻¹ᵁ stdOpen R l) le_rfl (projSpaceAwayEquiv R M l z)) =
        ψ (awayMap 𝒜 (X_mem_projSpaceGraded R M l') heq z) := by
    let W := stdOpen R l; let U := i_Y ⁻¹ᵁ W
    have hV_aff : IsAffineOpen V := by
      rw [show V = i_Y ⁻¹ᵁ W₁₂ from by ext x; simp [V, U₁, U₂, hW_eq]]
      exact (Proj.isAffineOpen_basicOpen 𝒜 _ h12 two_pos).preimage i_Y
    have h1 : g₁₂ ≫ Spec.map (ofHom (awayMap 𝒜 (X_mem_projSpaceGraded R M l') heq)) =
        Y.homOfLE hU ≫ i_Y.resLE W U le_rfl ≫ (projSpaceChartIso R M l).hom ≫
          Spec.map (ofHom (projSpaceAwayEquiv R M l).toRingHom) := by
      rw [show (projSpaceChartIso R M l).hom ≫
            Spec.map (ofHom (projSpaceAwayEquiv R M l).toRingHom) =
          (Proj.basicOpenIsoSpec 𝒜 (X l) (X_mem_projSpaceGraded R M l) one_pos).hom by
        rw [← Iso.eq_inv_comp, projSpaceChartIso_inv_eq, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]]
      exact (cancel_mono (Proj.awayι 𝒜 (X l) (X_mem_projSpaceGraded R M l) one_pos)).mp <| by
        rw [Category.assoc, Proj.SpecMap_awayMap_awayι (𝒜 := 𝒜)
            (f_deg := X_mem_projSpaceGraded R M l) (hm := one_pos)
            (g_deg := X_mem_projSpaceGraded R M l') (hx := heq),
          Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc,
          Scheme.Hom.resLE_comp_ι, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι,
          Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
    have hSpec_eq : V.toSpecΓ ≫ Spec.map (ofHom (projSpaceAwayEquiv R M l).toRingHom ≫
          ofHom (ringChartCoordHom i_Y l U le_rfl) ≫ Y.presheaf.map (homOfLE hU).op) =
        V.toSpecΓ ≫ Spec.map (ofHom (awayMap 𝒜 (X_mem_projSpaceGraded R M l') heq) ≫ ofHom ψ) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, ← Category.assoc V.toSpecΓ (Spec.map _),
        hψ_spec, ← Category.assoc V.toSpecΓ, ← Category.assoc V.toSpecΓ,
        Scheme.Opens.toSpecΓ_SpecMap_presheaf_map, Category.assoc (Y.homOfLE hU),
        toSpecΓ_comp_SpecMap_ringChartCoordHom, Category.assoc (Y.homOfLE hU),
        Category.assoc (i_Y.resLE W U le_rfl), h1]
    exact congrArg (fun f ↦ f.hom z) (Spec.map_inj.mp ((cancel_epi hV_aff.isoSpec.hom).mp (by
      simpa only [IsAffineOpen.isoSpec_hom] using hSpec_eq)))
  let u₀ : A₁₂ := Away.mk 𝒜 h12 1 (X l₂ * X l₂)
    (SetLike.mul_mem_graded (X_mem_projSpaceGraded R M l₂) (X_mem_projSpaceGraded R M l₂))
  let v₀ : A₁₂ := Away.mk 𝒜 h12 1 (X l₁ * X l₁)
    (SetLike.mul_mem_graded (X_mem_projSpaceGraded R M l₁) (X_mem_projSpaceGraded R M l₁))
  have huv : u₀ * v₀ = 1 :=
    HomogeneousLocalization.val_injective (𝒜 := 𝒜) (x := Submonoid.powers (X l₁ * X l₂)) <| by
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
      change Localization.mk (X l₂ * X l₂ : MvPolynomial (Fin (M + 1)) R) _ *
        Localization.mk (X l₁ * X l₁ : MvPolynomial (Fin (M + 1)) R) _ = 1
      rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_one, one_mul, Submonoid.mk_mul_mk, pow_one]; ring⟩
  refine ⟨⟨ψ u₀, ψ v₀, by rw [← map_mul, huv, map_one],
      by rw [← map_mul, mul_comm v₀ u₀, huv, map_one]⟩, fun H ↦ ?_⟩
  let L := linearFormPoly H
  let z₁ := Away.mk 𝒜 (X_mem_projSpaceGraded R M l₁) 1 L (linearFormPoly_mem_graded H)
  let z₂ := Away.mk 𝒜 (X_mem_projSpaceGraded R M l₂) 1 L (linearFormPoly_mem_graded H)
  have hz₁ : projSpaceAwayEquiv R M l₁ z₁ = dehomogenize l₁ L := by
    simpa [z₁] using projSpaceAwayEquiv_mk R M l₁ (m := 1)
      (hp := by simpa only [one_smul] using linearFormPoly_mem_graded H)
  have hz₂ : projSpaceAwayEquiv R M l₂ z₂ = dehomogenize l₂ L := by
    simpa [z₂] using projSpaceAwayEquiv_mk R M l₂ (m := 1)
      (hp := by simpa only [one_smul] using linearFormPoly_mem_graded H)
  rw [← hz₁, ← hz₂, hres l₁ l₂ inf_le_left rfl z₁, hres l₂ l₁ inf_le_right (mul_comm _ _) z₂,
    ← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective (𝒜 := 𝒜) (x := Submonoid.powers (X l₁ * X l₂))
  rw [awayMap_mk, HomogeneousLocalization.val_mul, awayMap_mk]
  change Localization.mk _ _ = Localization.mk _ _ * Localization.mk _ _
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [Submonoid.coe_one, one_mul, Submonoid.mk_mul_mk, pow_one]; ring⟩

/-- Transfer `HomogeneousLocalization.Away` along an equality `f₁ = f₂`. -/
theorem away_eq_cast {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] {f₁ f₂ : A} (hf : f₁ = f₂) {d : ℕ} (hd : 0 < d)
    (h₁ : f₁ ∈ 𝒜 d) (h₂ : f₂ ∈ 𝒜 d) :
    ∃ e : HomogeneousLocalization.Away 𝒜 f₁ ≃+* HomogeneousLocalization.Away 𝒜 f₂,
      (∀ m p hp, e (HomogeneousLocalization.Away.mk 𝒜 h₁ m p hp) =
        HomogeneousLocalization.Away.mk 𝒜 h₂ m p hp) ∧
      Spec.map (ofHom e.toRingHom) ≫ Proj.awayι 𝒜 f₁ h₁ hd = Proj.awayι 𝒜 f₂ h₂ hd := by
  subst hf; exact ⟨RingEquiv.refl _, fun _ _ _ ↦ rfl, by simp⟩

/-- Compatibility of `eqToIso` on `Proj R[X₀, …, X_{M}]` with `Proj.toSpecCoeff`. -/
theorem eqToIso_projSpace_toSpecCoeff {R : CommRingCat.{0}} {M D : ℕ} (hM : M + 1 = D) :
    (eqToIso (congrArg (fun k ↦ Proj (MvPolynomial.homogeneousSubmodule (Fin k) R)) hM)).inv ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin D) R) := by
  subst hM; simp

/-- Chart-level description of `mvPolyBaseChangeProj φ k` on `D₊(X i)`. -/
theorem awayι_mvPolyBaseChange {R S : CommRingCat.{0}} (φ : R ⟶ S) (k : ℕ) (i : Fin (k + 1)) :
    ∃ ψ_bc : HomogeneousLocalization.Away (projSpaceGraded R k) (X i) →+*
        HomogeneousLocalization.Away (projSpaceGraded S k) (X i),
      Proj.awayι (projSpaceGraded S k) (X i) (X_mem_projSpaceGraded S k i) one_pos ≫
          mvPolyBaseChangeProj φ k =
        Spec.map (ofHom ψ_bc) ≫
          Proj.awayι (projSpaceGraded R k) (X i) (X_mem_projSpaceGraded R k i) one_pos ∧
      (∀ p : MvPolynomial (Fin k) R,
        projSpaceAwayEquiv S k i (ψ_bc ((projSpaceAwayEquiv R k i).symm p)) =
          MvPolynomial.map φ.hom p) := by
  have hX_map : mvPolyBaseChangeGradedHom φ k (X i) = (X i : MvPolynomial (Fin (k + 1)) S) :=
    MvPolynomial.map_X φ.hom i
  obtain ⟨e_c, he_mk, he_away⟩ := away_eq_cast (projSpaceGraded S k) hX_map one_pos
    ((mvPolyBaseChangeGradedHom φ k).map_mem (X_mem_projSpaceGraded R k i))
    (X_mem_projSpaceGraded S k i)
  let ψ_bc := e_c.toRingHom.comp
    (HomogeneousLocalization.Away.map (mvPolyBaseChangeGradedHom φ k) (X i))
  refine ⟨ψ_bc, ?_, ?_⟩
  · dsimp only [mvPolyBaseChangeProj]
    rw [← he_away, Category.assoc, Proj.awayι_comp_map (mvPolyBaseChangeGradedHom φ k) _ one_pos
      (X i) (X_mem_projSpaceGraded R k i), ← Spec.map_comp_assoc]; rfl
  · have hcomp : (projSpaceAwayEquiv S k i).toRingHom.comp
        (ψ_bc.comp (projSpaceAwayEquiv R k i).symm.toRingHom) = MvPolynomial.map φ.hom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc1 : (projSpaceAwayEquiv R k i).symm (C c) =
            HomogeneousLocalization.Away.mk (projSpaceGraded R k) (X_mem_projSpaceGraded R k i)
              0 (C c) ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ c)) := by
          apply (projSpaceAwayEquiv R k i).injective
          rw [AlgEquiv.apply_symm_apply, projSpaceAwayEquiv_mk]
          simp_rw [← MvPolynomial.algebraMap_eq]; exact ((dehomogenize i).commutes c).symm
        change projSpaceAwayEquiv S k i (e_c (HomogeneousLocalization.Away.map
          (mvPolyBaseChangeGradedHom φ k) (X i) ((projSpaceAwayEquiv R k i).symm (C c)))) =
            MvPolynomial.map φ.hom (C c)
        rw [hc1, HomogeneousLocalization.Away.map_mk, he_mk, projSpaceAwayEquiv_mk]
        change dehomogenize i (MvPolynomial.map φ.hom (C c)) = _
        rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, (dehomogenize i).commutes,
          MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
      · intro a
        have hx1 : (projSpaceAwayEquiv R k i).symm (X a) =
            HomogeneousLocalization.Away.mk (projSpaceGraded R k) (X_mem_projSpaceGraded R k i)
              1 (X (i.succAbove a)) (by simpa using X_mem_projSpaceGraded R k (i.succAbove a)) :=
          (projSpaceAwayEquiv_symm_X R k i a).trans (projSpaceAwayCoord_def R k i (i.succAbove a))
        change projSpaceAwayEquiv S k i (e_c (HomogeneousLocalization.Away.map
          (mvPolyBaseChangeGradedHom φ k) (X i) ((projSpaceAwayEquiv R k i).symm (X a)))) =
            MvPolynomial.map φ.hom (X a)
        rw [hx1, HomogeneousLocalization.Away.map_mk, he_mk, projSpaceAwayEquiv_mk]
        change dehomogenize i (MvPolynomial.map φ.hom (X (i.succAbove a))) = _
        rw [MvPolynomial.map_X, MvPolynomial.map_X]; simp [TauCeti.dehomogenize_X]
    exact fun p ↦ RingHom.congr_fun hcomp p

/-- Composition compatibility of `baseChangeProjEmb` along `f : R ⟶ R'`, `g : R' ⟶ S`. -/
theorem baseChangeProjEmb_comp_iso {R R' S : CommRingCat.{0}} (f : R ⟶ R') (g : R' ⟶ S)
    {fg : R ⟶ S} (hfg : f ≫ g = fg) {M : ℕ} {Y : Over (Spec R)}
    (i : Y.left ⟶ Proj (projSpaceGraded R M))
    (hi : i ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom) :
    ∃ e : pullback (baseChangeOver f Y).hom (Spec.map g) ≅ pullback Y.hom (Spec.map fg),
      e.hom ≫ pullback.snd Y.hom (Spec.map fg) =
        pullback.snd (baseChangeOver f Y).hom (Spec.map g) ∧
      e.hom ≫ baseChangeProjEmb fg i hi =
        baseChangeProjEmb g (Y := baseChangeOver f Y) (baseChangeProjEmb f i hi)
          (baseChangeProjEmb_toSpecCoeff f i hi) := by
  have hpb0 := (IsPullback.of_hasPullback (baseChangeOver f Y).hom (Spec.map g)).paste_horiz
    (IsPullback.of_hasPullback Y.hom (Spec.map f))
  have hspec : Spec.map g ≫ Spec.map f = Spec.map fg := by rw [← Spec.map_comp, hfg]
  have hpb : IsPullback (pullback.fst (baseChangeOver f Y).hom (Spec.map g) ≫
        pullback.fst Y.hom (Spec.map f))
      (pullback.snd (baseChangeOver f Y).hom (Spec.map g)) Y.hom (Spec.map fg) := hspec ▸ hpb0
  refine ⟨hpb.isoPullback, hpb.isoPullback_hom_snd, ?_⟩
  apply (isPullback_mvPolyBaseChange fg M).hom_ext
  · have hmv := mvPolyBaseChangeProj_comp f g hfg M
    have hpb_g := (isPullback_baseChangeProjEmb g (Y := baseChangeOver f Y)
      (baseChangeProjEmb f i hi) (baseChangeProjEmb_toSpecCoeff f i hi)).w
    have hpb_f := (isPullback_baseChangeProjEmb f i hi).w
    have hpb_fg := (isPullback_baseChangeProjEmb fg i hi).w
    exact (Category.assoc _ _ _).trans <|
      (congrArg (hpb.isoPullback.hom ≫ ·) hpb_fg.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ i) hpb.isoPullback_hom_fst).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (pullback.fst (baseChangeOver f Y).hom (Spec.map g) ≫ ·) hpb_f).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ mvPolyBaseChangeProj f M) hpb_g).trans <|
      (Category.assoc _ _ _).trans (congrArg _ hmv)
  · rw [Category.assoc, baseChangeProjEmb_toSpecCoeff, hpb.isoPullback_hom_snd]
    exact (baseChangeProjEmb_toSpecCoeff g (Y := baseChangeOver f Y) (baseChangeProjEmb f i hi)
      (baseChangeProjEmb_toSpecCoeff f i hi)).symm

/-- Base change of a homogeneous ideal slice `homogSliceRing i_Y I` along any `φ : R ⟶ S`. -/
theorem homogSliceRing_baseChange_iso {R S : CommRingCat.{0}} (φ : R ⟶ S) {N : ℕ}
    {Y : Over (Spec R)} (i_Y : Y.left ⟶ Proj (projSpaceGraded R N))
    (hi_Y : i_Y ≫ Proj.toSpecCoeff (projSpaceGraded R N) = Y.hom)
    (I : HomogeneousIdeal (projSpaceGraded R N)) (J : HomogeneousIdeal (projSpaceGraded S N))
    (hJ : J.toIdeal = I.toIdeal.map (MvPolynomial.map φ.hom)) :
    ∃ e : pullback (homogSliceProjRing i_Y I ≫ Y.hom) (Spec.map φ) ≅
        homogSliceRing (baseChangeProjEmb φ i_Y hi_Y) J,
      e.hom ≫ homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J ≫
          pullback.snd Y.hom (Spec.map φ) =
        pullback.snd (homogSliceProjRing i_Y I ≫ Y.hom) (Spec.map φ) ∧
      e.hom ≫ homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J ≫
          pullback.fst Y.hom (Spec.map φ) =
        pullback.fst (homogSliceProjRing i_Y I ≫ Y.hom) (Spec.map φ) ≫
          homogSliceProjRing i_Y I := by
  let _ : Algebra R S := φ.hom.toAlgebra
  let A_R := MvPolynomial (Fin (N + 1)) R; let A_S := MvPolynomial (Fin (N + 1)) S
  let g_quot : I.quotientGrading →+*ᵍ J.quotientGrading :=
    { toRingHom := Ideal.Quotient.lift I.toIdeal
        ((Ideal.Quotient.mk J.toIdeal).comp (MvPolynomial.map φ.hom)) fun p hp ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ▸ Ideal.mem_map_of_mem _ hp)
      map_mem := fun {d x} hx ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
          ⟨MvPolynomial.map φ.hom p, (mvPolyBaseChangeGradedHom φ N).map_mem hp, rfl⟩ }
  let e_poly : S ⊗[R] A_R ≃ₐ[S] A_S := MvPolynomial.algebraTensorAlgEquiv R S
  have he_tmul (p : A_R) : e_poly ((1 : S) ⊗ₜ[R] p) = MvPolynomial.map φ.hom p := by
    change MvPolynomial.algebraTensorAlgEquiv R S ((1 : S) ⊗ₜ[R] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]; rfl
  have he_poly_map : J.toIdeal = (I.toIdeal.map (Algebra.TensorProduct.includeRight (R := R)
      (A := S) (B := A_R)).toRingHom).map e_poly.toRingHom := by
    rw [Ideal.map_map, hJ]; congr 1
    exact RingHom.ext fun p ↦ (he_tmul p).symm
  let e_quot : S ⊗[R] (A_R ⧸ I.toIdeal) ≃ₐ[S] (A_S ⧸ J.toIdeal) :=
    (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S A_R S I.toIdeal).trans
      (Ideal.quotientEquivAlg _ J.toIdeal e_poly he_poly_map)
  have hg_comm (r : R) : g_quot (algebraMap R (A_R ⧸ I.toIdeal) r) =
      algebraMap S (A_S ⧸ J.toIdeal) (φ.hom r) := by
    change Ideal.Quotient.mk J.toIdeal (MvPolynomial.map φ.hom (C r)) =
      Ideal.Quotient.mk J.toIdeal (C (φ.hom r))
    rw [MvPolynomial.map_C]
  have hbc_q : IsBaseChange S (AlgHom.mk (R := R) g_quot.toRingHom hg_comm).toLinearMap :=
    IsBaseChange.of_equiv e_quot.toLinearEquiv fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J.toIdeal (e_poly ((1 : S) ⊗ₜ[R] p)) = _; rw [he_tmul]; rfl
  have hIrr := HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (S := S) _ g_quot hg_comm hbc_q
  have hpb_top : IsPullback (Proj.map g_quot hIrr) (homogClosedInclRing J) (homogClosedInclRing I)
      (mvPolyBaseChangeProj φ N) := by
    have hpb_out := Proj.isPullback_map_of_isBaseChange (S := S) _ g_quot hg_comm hbc_q
    have hsq : Proj.map g_quot hIrr ≫ homogClosedInclRing I =
        homogClosedInclRing J ≫ mvPolyBaseChangeProj φ N := by
      dsimp only [homogClosedInclRing, mvPolyBaseChangeProj]
      rw [← Proj.map_comp, ← Proj.map_comp]; exact Proj.map_congr (DFunLike.ext _ _ fun _ ↦ rfl) _ _
    have htot : IsPullback (Proj.map g_quot hIrr)
        (homogClosedInclRing J ≫ Proj.toSpecCoeff (projSpaceGraded S N))
        (homogClosedInclRing I ≫ Proj.toSpecCoeff (projSpaceGraded R N)) (Spec.map φ) := by
      rw [homogClosedInclRing_toSpecCoeff, homogClosedInclRing_toSpecCoeff]; exact hpb_out
    exact (IsPullback.of_right htot.flip hsq.symm (isPullback_mvPolyBaseChange φ N).flip).flip
  have hpb_slice := (IsPullback.of_hasPullback (baseChangeProjEmb φ i_Y hi_Y)
    (homogClosedInclRing J)).flip.paste_horiz hpb_top
  let toZ : homogSliceRing (baseChangeProjEmb φ i_Y hi_Y) J ⟶ homogSliceRing i_Y I :=
    pullback.lift (homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J ≫
        pullback.fst Y.hom (Spec.map φ))
      (pullback.snd (baseChangeProjEmb φ i_Y hi_Y) (homogClosedInclRing J) ≫ Proj.map g_quot hIrr)
      (by rw [Category.assoc, (isPullback_baseChangeProjEmb φ i_Y hi_Y).w, ← Category.assoc,
            pullback.condition, Category.assoc, ← hpb_top.w, Category.assoc])
  have hpb_Z : IsPullback toZ (homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J)
      (homogSliceProjRing i_Y I) (pullback.fst Y.hom (Spec.map φ)) := by
    have h1 : IsPullback (toZ ≫ pullback.snd i_Y (homogClosedInclRing I))
        (homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J)
        (homogClosedInclRing I) (pullback.fst Y.hom (Spec.map φ) ≫ i_Y) := by
      rw [pullback.lift_snd, (isPullback_baseChangeProjEmb φ i_Y hi_Y).w]; exact hpb_slice
    exact IsPullback.of_right h1 (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback i_Y (homogClosedInclRing I)).flip
  have hpb_final : IsPullback toZ
      (homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J ≫ pullback.snd Y.hom (Spec.map φ))
      (homogSliceProjRing i_Y I ≫ Y.hom) (Spec.map φ) :=
    hpb_Z.paste_vert (IsPullback.of_hasPullback Y.hom (Spec.map φ))
  refine ⟨hpb_final.isoPullback.symm,
    (Iso.inv_comp_eq _).mpr hpb_final.isoPullback_hom_snd.symm, ?_⟩
  have hfst : hpb_final.isoPullback.inv ≫ toZ =
      pullback.fst (homogSliceProjRing i_Y I ≫ Y.hom) (Spec.map φ) :=
    (Iso.inv_comp_eq _).mpr hpb_final.isoPullback_hom_fst.symm
  have htoZ_fst : toZ ≫ homogSliceProjRing i_Y I =
      homogSliceProjRing (baseChangeProjEmb φ i_Y hi_Y) J ≫ pullback.fst Y.hom (Spec.map φ) :=
    pullback.lift_fst _ _ _
  change hpb_final.isoPullback.inv ≫ _ = _; rw [← htoZ_fst, ← Category.assoc, hfst]

/-- Functorial isomorphism of hyperplane slices induced by an isomorphism `e : X₁ ≅ X₂`
intertwining projective embeddings `i₁, i₂`. -/
@[expose] def hyperplaneSliceIsoOfIso {R : CommRingCat.{0}} {M : ℕ} {X₁ X₂ : Scheme.{0}}
    (i₁ : X₁ ⟶ Proj (projSpaceGraded R M)) (i₂ : X₂ ⟶ Proj (projSpaceGraded R M))
    (e : X₁ ≅ X₂) (he : e.hom ≫ i₂ = i₁) (H : Fin (M + 1) → R) :
    hyperplaneSlice i₁ H ≅ hyperplaneSlice i₂ H where
  hom := pullback.lift (hyperplaneSliceProj i₁ H ≫ e.hom) (pullback.snd _ _)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (hyperplaneSliceProj i₂ H ≫ e.inv) (pullback.snd _ _)
    (by rw [Category.assoc, (Iso.inv_comp_eq _).mpr he.symm, pullback.condition])
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])
  inv_hom_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp])

@[simp] theorem hyperplaneSliceIsoOfIso_hom_proj {R : CommRingCat.{0}} {M : ℕ}
    {X₁ X₂ : Scheme.{0}} (i₁ : X₁ ⟶ Proj (projSpaceGraded R M))
    (i₂ : X₂ ⟶ Proj (projSpaceGraded R M)) (e : X₁ ≅ X₂) (he : e.hom ≫ i₂ = i₁)
    (H : Fin (M + 1) → R) :
    (hyperplaneSliceIsoOfIso i₁ i₂ e he H).hom ≫ hyperplaneSliceProj i₂ H =
      hyperplaneSliceProj i₁ H ≫ e.hom := pullback.lift_fst _ _ _

/-- Compatibility of `eqToIso` on `hyperplaneSlice` with `hyperplaneSliceProj`. -/
theorem eqToIso_hyperplaneSliceProj {R : CommRingCat.{0}} {M : ℕ} {X : Scheme.{0}}
    (i : X ⟶ Proj (projSpaceGraded R M)) {H₁ H₂ : Fin (M + 1) → R} (hH : H₁ = H₂) :
    (eqToIso (by rw [hH]) : hyperplaneSlice i H₁ ≅ hyperplaneSlice i H₂).hom ≫
        hyperplaneSliceProj i H₂ = hyperplaneSliceProj i H₁ := by subst hH; simp

/-- Transport `hyperplaneSlice (baseChangeProjEmb f₁ i_Y _) (f₁ H)` along `ψ : R₁ ⟶ S`. -/
theorem hyperplaneSlice_baseChange_comp_iso {R R₁ S : CommRingCat.{0}} (f₁ : R ⟶ R₁)
    (ψ : R₁ ⟶ S) {fg : R ⟶ S} (hfg : f₁ ≫ ψ = fg) {M : ℕ} {Y : Over (Spec R)}
    (i_Y : Y.left ⟶ Proj (projSpaceGraded R M))
    (hi_Y : i_Y ≫ Proj.toSpecCoeff (projSpaceGraded R M) = Y.hom) (H : Fin (M + 1) → R) :
    let Y₁ := baseChangeOver f₁ Y
    let i₁ : Y₁.left ⟶ Proj (projSpaceGraded R₁ M) := baseChangeProjEmb f₁ i_Y hi_Y
    let hi₁ : i₁ ≫ Proj.toSpecCoeff (projSpaceGraded R₁ M) = Y₁.hom :=
      baseChangeProjEmb_toSpecCoeff f₁ i_Y hi_Y
    let j₁ := hyperplaneSliceProj i₁ (fun r ↦ f₁.hom (H r))
    let Y_t1 : Over (Spec R₁) := Over.mk (j₁ ≫ Y₁.hom)
    have hi_t1 : (j₁ ≫ i₁) ≫ Proj.toSpecCoeff (projSpaceGraded R₁ M) = Y_t1.hom := by
      rw [Category.assoc, hi₁]; rfl
    ∃ e : pullback Y_t1.hom (Spec.map ψ) ≅
        hyperplaneSlice (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)),
      e.hom ≫ hyperplaneSliceProj (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)) ≫
          baseChangeProjEmb fg i_Y hi_Y = baseChangeProjEmb ψ (j₁ ≫ i₁) hi_t1 ∧
      e.hom ≫ hyperplaneSliceProj (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)) ≫
          pullback.snd Y.hom (Spec.map fg) = pullback.snd Y_t1.hom (Spec.map ψ) := by
  intro Y₁ i₁ hi₁ j₁ Y_t1 hi_t1
  have hmap_lin : (linearHomogIdeal (fun r ↦ ψ.hom (f₁.hom (H r)))).toIdeal =
      (linearHomogIdeal (fun r ↦ f₁.hom (H r))).toIdeal.map (MvPolynomial.map ψ.hom) := by
    simp only [linearHomogIdeal_toIdeal, Ideal.map_span, Set.image_singleton, linearFormPoly_eq]
    congr 2; rw [map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  obtain ⟨e_bc, hebc_snd, hebc_emb⟩ := baseChangeProjEmb_comp_iso f₁ ψ hfg i_Y hi_Y
  obtain ⟨e_sl, hesl_snd, hesl_fst⟩ := homogSliceRing_baseChange_iso ψ (Y := Y₁) i₁ hi₁
    (linearHomogIdeal (fun r ↦ f₁.hom (H r)))
    (linearHomogIdeal (fun r ↦ ψ.hom (f₁.hom (H r)))) hmap_lin
  have hH_eq : (fun r ↦ ψ.hom (f₁.hom (H r))) = (fun r ↦ fg.hom (H r)) :=
    funext fun r ↦ ConcreteCategory.congr_hom hfg (H r)
  let e_eq : hyperplaneSlice (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ ψ.hom (f₁.hom (H r))) ≅
      hyperplaneSlice (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ fg.hom (H r)) :=
    eqToIso (by rw [hH_eq])
  have heq_proj := eqToIso_hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) hH_eq
  have hebc_emb' : e_bc.hom ≫ baseChangeProjEmb fg i_Y hi_Y =
      baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁ := hebc_emb
  let e_lift := hyperplaneSliceIsoOfIso _ _ e_bc hebc_emb' (fun r ↦ fg.hom (H r))
  let e := e_sl ≪≫ e_eq ≪≫ e_lift
  have h1 := hyperplaneSliceIsoOfIso_hom_proj _ _ e_bc hebc_emb' (fun r ↦ fg.hom (H r))
  have he_snd : e.hom ≫ hyperplaneSliceProj (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)) ≫
        pullback.snd Y.hom (Spec.map fg) = pullback.snd Y_t1.hom (Spec.map ψ) := by
    have hA : e_lift.hom ≫
          hyperplaneSliceProj (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)) ≫
            pullback.snd Y.hom (Spec.map fg) =
        hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ fg.hom (H r)) ≫
          pullback.snd Y₁.hom (Spec.map ψ) := by
      rw [← Category.assoc, h1, Category.assoc, hebc_snd]
    have hB : e_eq.hom ≫
          hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ fg.hom (H r)) ≫
            pullback.snd Y₁.hom (Spec.map ψ) =
        hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁)
            (fun r ↦ ψ.hom (f₁.hom (H r))) ≫ pullback.snd Y₁.hom (Spec.map ψ) := by
      rw [← Category.assoc, heq_proj]
    change (e_sl.hom ≫ e_eq.hom ≫ e_lift.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, hA, hB]; exact hesl_snd
  refine ⟨e, ?_, he_snd⟩
  apply (isPullback_mvPolyBaseChange ψ M).hom_ext
  · have hw1 := (isPullback_baseChangeProjEmb ψ (Y := Y_t1) (j₁ ≫ i₁) hi_t1).w
    have hw2 := (isPullback_baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁).w
    have hA : e_lift.hom ≫
          hyperplaneSliceProj (baseChangeProjEmb fg i_Y hi_Y) (fun r ↦ fg.hom (H r)) ≫
            baseChangeProjEmb fg i_Y hi_Y ≫ mvPolyBaseChangeProj ψ M =
        hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ fg.hom (H r)) ≫
          pullback.fst Y₁.hom (Spec.map ψ) ≫ i₁ := by
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc e_bc.hom, hebc_emb', ← hw2]
    have hB : e_eq.hom ≫
          hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁) (fun r ↦ fg.hom (H r)) ≫
            pullback.fst Y₁.hom (Spec.map ψ) ≫ i₁ =
        hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁)
            (fun r ↦ ψ.hom (f₁.hom (H r))) ≫ pullback.fst Y₁.hom (Spec.map ψ) ≫ i₁ := by
      rw [← Category.assoc, heq_proj]
    have hC : e_sl.hom ≫
          hyperplaneSliceProj (baseChangeProjEmb ψ (Y := Y₁) i₁ hi₁)
              (fun r ↦ ψ.hom (f₁.hom (H r))) ≫ pullback.fst Y₁.hom (Spec.map ψ) ≫ i₁ =
        pullback.fst Y_t1.hom (Spec.map ψ) ≫ j₁ ≫ i₁ := by
      rw [← Category.assoc (hyperplaneSliceProj _ _), ← Category.assoc e_sl.hom, hesl_fst,
        Category.assoc]; rfl
    change ((e_sl.hom ≫ e_eq.hom ≫ e_lift.hom) ≫ _) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hA, hB, hC]; exact hw1
  · rw [Category.assoc, Category.assoc, baseChangeProjEmb_toSpecCoeff,
      baseChangeProjEmb_toSpecCoeff]; exact he_snd

/-- Transport `SmoothOfRelativeDimension d` of a hyperplane slice across `e : X₁ ≅ X₂`. -/
theorem smooth_hyperplaneSlice_of_iso {R : CommRingCat.{0}} {M d : ℕ} {X₁ X₂ : Over (Spec R)}
    (i₁ : X₁.left ⟶ Proj (projSpaceGraded R M)) (i₂ : X₂.left ⟶ Proj (projSpaceGraded R M))
    (e : X₁.left ≅ X₂.left) (he_emb : e.hom ≫ i₂ = i₁) (he_hom : e.hom ≫ X₂.hom = X₁.hom)
    (H₁ H₂ : Fin (M + 1) → R) (hH : H₁ = H₂)
    (hsm : SmoothOfRelativeDimension d (hyperplaneSliceProj i₂ H₂ ≫ X₂.hom)) :
    SmoothOfRelativeDimension d (hyperplaneSliceProj i₁ H₁ ≫ X₁.hom) := by
  subst hH
  let e_sl := hyperplaneSliceIsoOfIso i₁ i₂ e he_emb H₁
  have hcomm : e_sl.hom ≫ hyperplaneSliceProj i₂ H₁ ≫ X₂.hom =
      hyperplaneSliceProj i₁ H₁ ≫ X₁.hom := by
    rw [← Category.assoc, hyperplaneSliceIsoOfIso_hom_proj, Category.assoc, he_hom]
  rw [← hcomm]; simpa using smoothOfRelativeDimension_comp 0 d e_sl.hom _

end ProjEmbeddingAndHyperplane

/-! ### Section 2: Regular-Local Quotient Smoothness and Degree-`1` Bertini -/
section RegularityAndBertini

/-- Zariski's lemma: every maximal ideal of a finite-type `K`-algebra is `ker ev` for `ev : A →ₐ K`.
-/
theorem exists_algHom_ker_eq_of_isMaximal {K A : Type} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    ∃ ev : A →ₐ[K] K, RingHom.ker ev.toRingHom = m := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have _ : Algebra.FiniteType K (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have _ : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let e : K ≃ₐ[K] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m), by
    ext a; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]⟩

/-- Canonical `A`-algebra equivalence `A_Q / (f) ≃ₐ[A] (A / (f))_P` for `Q = P.comap mk`. -/
theorem locQuotientEquivAtPrime {A : Type} [CommRing A] (f : A)
    (P : Ideal (A ⧸ Ideal.span {f})) [P.IsPrime] :
    let Q := P.comap (Ideal.Quotient.mk (Ideal.span {f}))
    Nonempty ((Localization.AtPrime Q ⧸ Ideal.span {algebraMap A (Localization.AtPrime Q) f}) ≃ₐ[A]
      Localization.AtPrime P) := by
  intro Q
  have hspan : (Ideal.span {f}).map (algebraMap A (Localization.AtPrime Q)) =
      Ideal.span {algebraMap A (Localization.AtPrime Q) f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {f}) Q.primeCompl = P.primeCompl := by
    ext a; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨fun ⟨_, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have _ : IsLocalization P.primeCompl
      (Localization.AtPrime Q ⧸ (Ideal.span {f}).map (algebraMap A (Localization.AtPrime Q))) :=
    hsub ▸ inferInstance
  exact ⟨(Ideal.quotientEquivAlgOfEq A hspan).symm.trans
    ((IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).restrictScalars A)⟩

/-- Krull dimension of `Localization.AtPrime m` equals `n` for smooth `n`-dimensional `K`-algebras.
-/
theorem ringKrullDim_atPrime_of_smooth {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} [Algebra.SmoothOfRelativeDimension n K A] (m : Ideal A) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = (n : WithBot ℕ∞) := by
  have hst := (TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (Spec.map (ofHom (algebraMap K A))) n).mp (specSmoothOfAlg n) |>.2 ⟨m, inferInstance⟩
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr inferInstance)
  exact (ringKrullDim_eq_of_ringEquiv
    ((Spec.stalkIso (.of A) ⟨m, inferInstance⟩).symm.commRingCatIsoToRingEquiv)).trans hst

/-- Smooth codimension-`1` quotient regularity: `b` is a nonzerodivisor in `B`. -/
theorem isSMulRegular_of_smoothOfRelativeDimension_quotient {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] {d : ℕ} (b : B) [Algebra.SmoothOfRelativeDimension (d + 1) R B]
    [Algebra.SmoothOfRelativeDimension d R (B ⧸ Ideal.span {b})] : IsSMulRegular B b := by
  have _ : Algebra.Smooth R B := Algebra.SmoothOfRelativeDimension.smooth (R := R) (S := B) (d + 1)
  refine @Algebra.Smooth.isSMulRegular_of_forall_isSMulRegular_fiber R B _ _ _ _ b fun p _ ↦ ?_
  let K := p.ResidueField; let A := p.Fiber B; let a : A := (1 : K) ⊗ₜ[R] b
  have _ : Algebra.SmoothOfRelativeDimension (d + 1) K A := inferInstance
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth (R := K) (S := A) (d + 1)
  have _ : Algebra.SmoothOfRelativeDimension d K (A ⧸ Ideal.span {a}) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv <|
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) K B K (Ideal.span {b})).trans
        (Ideal.quotientEquivAlgOfEq K (by rw [Ideal.map_span, Set.image_singleton]; rfl))
  have _ : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := K) (S := A)
  intro x₁ x₂ hx; suffices h0 : x₁ - x₂ = 0 from sub_eq_zero.mp h0
  set y := x₁ - x₂
  have hay : a * y = 0 := by
    change a • x₁ = a • x₂ at hx; rw [smul_eq_mul, smul_eq_mul] at hx; rw [mul_sub, hx, sub_self]
  by_contra hy0
  let J : Ideal A := Submodule.colon (⊥ : Ideal A) {y}
  have hmemJ (s : A) : s ∈ J ↔ s * y = 0 := by simp [J, Submodule.mem_colon_singleton, smul_eq_mul]
  obtain ⟨q, hq_max, hJq⟩ := Ideal.exists_le_maximal J fun htop ↦ hy0 <| by
    simpa [hmemJ] using (htop ▸ Submodule.mem_top : (1 : A) ∈ J)
  have _ : q.IsPrime := hq_max.isPrime
  have _ : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  have _ : IsDomain (Localization.AtPrime q) := TauCeti.IsRegularLocalRing.isDomain
  rcases mul_eq_zero.mp (by rw [← map_mul, hay, map_zero] :
      algebraMap A (Localization.AtPrime q) a * algebraMap A _ y = 0) with ha0 | hy0'
  · have haq : a ∈ q := by
      by_contra hna
      exact (IsLocalization.map_units (M := q.primeCompl) (Localization.AtPrime q)
        ⟨a, hna⟩).ne_zero ha0
    have hker_le : RingHom.ker (Ideal.Quotient.mk (Ideal.span {a})) ≤ q := by
      rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact haq
    let M : Ideal (A ⧸ Ideal.span {a}) := q.map (Ideal.Quotient.mk (Ideal.span {a}))
    have hM_comap : M.comap (Ideal.Quotient.mk (Ideal.span {a})) = q :=
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
        (sup_eq_left.mpr hker_le)
    have _ : M.IsMaximal := isMaximal_map_mk haq
    have _ : (M.comap (Ideal.Quotient.mk (Ideal.span {a}))).IsMaximal := hM_comap.symm ▸ hq_max
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).mp ha0
    have hs' : s ∈ (M.comap (Ideal.Quotient.mk (Ideal.span {a}))).primeCompl :=
      fun hm ↦ hs (hM_comap ▸ hm)
    have ha0' : algebraMap A (Localization.AtPrime
        (M.comap (Ideal.Quotient.mk (Ideal.span {a})))) a = 0 :=
      (IsLocalization.map_eq_zero_iff (M.comap (Ideal.Quotient.mk (Ideal.span {a}))).primeCompl
        _ _).mpr ⟨⟨s, hs'⟩, hsa⟩
    obtain ⟨e⟩ := locQuotientEquivAtPrime a M
    have hspan_bot : Ideal.span {algebraMap A (Localization.AtPrime
        (M.comap (Ideal.Quotient.mk (Ideal.span {a})))) a} = ⊥ := by
      rw [Ideal.span_singleton_eq_bot]; exact ha0'
    have h1 := (ringKrullDim_eq_of_ringEquiv ((RingEquiv.quotientBot _).symm.trans <|
      (Ideal.quotEquivOfEq hspan_bot.symm).trans e.toRingEquiv)).trans
      (ringKrullDim_atPrime_of_smooth (K := K) (n := d) M)
    rw [ringKrullDim_atPrime_of_smooth (K := K) (n := d + 1) (M.comap _)] at h1
    have := Nat.cast_injective (WithBot.coe_injective h1 : ((d + 1 : ℕ) : ℕ∞) = d); omega
  · obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).mp hy0'
    exact hs (hJq ((hmemJ s).mpr hsy))

/-- Maximal-ideal criterion for smoothness of `A / (f)` over an algebraically closed field `K`. -/
theorem smoothOfRelativeDimension_quotient_of_forall_maximal_notMem_sq {K A : Type} [Field K]
    [IsAlgClosed K] [CommRing A] [Algebra K A] {d : ℕ}
    [Algebra.SmoothOfRelativeDimension (d + 1) K A] (f : A)
    (hmax : ∀ (m : Ideal A) [m.IsMaximal], f ∈ m →
      algebraMap A (Localization.AtPrime m) f ∉ maximalIdeal (Localization.AtPrime m) ^ 2) :
    Algebra.SmoothOfRelativeDimension d K (A ⧸ Ideal.span {f}) := by
  let Q := A ⧸ Ideal.span {f}
  have _ : Algebra.Smooth K A := Algebra.SmoothOfRelativeDimension.smooth (d + 1) (R := K)
  have _ : Algebra.FiniteType K A := inferInstance
  have _ : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := K) (S := A)
  have _ : Algebra.FiniteType K Q :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing Q := Algebra.FiniteType.isNoetherianRing K Q
  have hloc (M : Ideal Q) [M.IsMaximal] :
      IsRegularLocalRing (Localization.AtPrime M) ∧
        ringKrullDim (Localization.AtPrime M) = (d : WithBot ℕ∞) := by
    let m : Ideal A := M.comap (Ideal.Quotient.mk (Ideal.span {f}))
    have _ : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hfm : f ∈ m := by
      change Ideal.Quotient.mk (Ideal.span {f}) f ∈ M
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]; exact M.zero_mem
    let B := Localization.AtPrime m
    have _ : IsRegularLocalRing B := IsRegularRing.isRegularLocalRing_localization m
    have _ : IsDomain B := TauCeti.IsRegularLocalRing.isDomain
    have hfB_m : algebraMap A B f ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B m f).mpr hfm
    have hfB_nsq := hmax m hfm
    have hfB_ne : algebraMap A B f ≠ 0 := fun h0 ↦ hfB_nsq (h0 ▸ Ideal.zero_mem _)
    have _ : IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A B f}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hfB_m hfB_nsq
    obtain ⟨e⟩ := locQuotientEquivAtPrime f M
    refine ⟨IsRegularLocalRing.of_ringEquiv e.toRingEquiv, ?_⟩
    have hdrop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hfB_ne) hfB_m
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    rw [ringKrullDim_atPrime_of_smooth (K := K) (n := d + 1) m] at hdrop
    cases hq : ringKrullDim (B ⧸ Ideal.span {algebraMap A B f}) with
    | bot => rw [hq, WithBot.bot_add] at hdrop; exact absurd hdrop WithBot.bot_ne_coe
    | coe v =>
      rw [hq] at hdrop; cases v with
      | top =>
        have htop : (⊤ : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_injective hdrop
        exact absurd htop WithTop.top_ne_coe
      | coe k =>
        have h1 : ((k + 1 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by
          simpa [Nat.cast_add] using WithBot.coe_injective hdrop
        have hkd : k = d := by have := Nat.cast_injective h1; omega
        simp [hkd]
  have _ : IsRegularRing Q :=
    (TauCeti.isRegularRing_iff_localization_maximal Q).mpr fun M _ ↦ (hloc M).1
  let X := Spec (.of Q)
  let _ : X.Over (Spec (.of K)) := ⟨Spec.map (ofHom (algebraMap K Q))⟩
  have _ : LocallyOfFiniteType (X ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (Spec.map (ofHom (algebraMap K Q)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hsm_top : SmoothOfRelativeDimension d ((⊤ : X.Opens).ι ≫ (X ↘ Spec (.of K))) :=
    smoothOfRelativeDimension_of_open_subset_smoothLocus ⊤ (fun x _ ↦ by
      rw [mem_smoothLocus_iff_isRegularLocalRing_stalk x]
      exact IsRegularLocalRing.of_ringEquiv
        (Spec.stalkIso (.of Q) x).symm.commRingCatIsoToRingEquiv)
      d fun x _ hx_cl ↦ by
        have _ : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx_cl
        exact (ringKrullDim_eq_of_ringEquiv
          (Spec.stalkIso (.of Q) x).commRingCatIsoToRingEquiv).trans (hloc x.asIdeal).2
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers Unit (fun _ ↦ ((⊤ : X.Opens) : Scheme.{0}))
    (fun _ ↦ (⊤ : X.Opens).ι) fun x ↦ ⟨(), ⟨x, trivial⟩, rfl⟩
  have _ (i : 𝒰.I₀) : IsAffine (𝒰.X i) := isAffineOpen_top X
  exact algSmoothOfSpec d <| HasRingHomProperty.of_source_openCover
    (P := @SmoothOfRelativeDimension d) 𝒰 fun _ ↦
      (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)).mp hsm_top

/-- Affine chart identification for `homogSliceRing i_Y I` over any commutative ring `R` on an
affine open `U ≤ i_Y⁻¹ D₊(X_l)`. -/
theorem homogSliceRing_chart_iso {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (i_Y : Y ⟶ Proj (homogeneousSubmodule (Fin (N + 1)) R))
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) R)) (l : Fin (N + 1))
    (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) R) (X l)) :
    let J : Ideal Γ(Y, U) := (I.toIdeal.map (dehomogenize l)).map (ringChartCoordHom i_Y l U hUle)
    ∃ e : (homogSliceProjRing i_Y I ⁻¹ᵁ U : Scheme.{0}) ≅ Spec (.of (Γ(Y, U) ⧸ J)),
      e.hom ≫ Spec.map (ofHom (Ideal.Quotient.mk J)) =
        (homogSliceProjRing i_Y I ∣_ U) ≫ hUaff.isoSpec.hom := by
  let φ := ringChartCoordHom i_Y l U hUle; let I_l := I.toIdeal.map (dehomogenize l)
  let J : Ideal Γ(Y, U) := I_l.map φ; let j := homogSliceProjRing i_Y I
  let iI := homogClosedInclRing I; let W_l := Proj.basicOpen (projSpaceGraded R N) (X l)
  let V_l := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l))
  have hpre_I : iI ⁻¹ᵁ W_l = V_l := Proj.map_preimage_basicOpen (gradedQuotientMkRing I) _ (X l)
  let e_V : (V_l : Scheme.{0}) ≅ Spec (.of (MvPolynomial (Fin N) R ⧸ I_l)) :=
    Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading l) one_pos ≪≫
      Scheme.Spec.mapIso (I.awayEquivDehomogenize l).symm.toRingEquiv.toCommRingCatIso.op
  have hiI_chart : e_V.inv ≫ iI.resLE W_l V_l hpre_I.ge ≫ (projSpaceChartIso R N l).hom =
      Spec.map (ofHom (Ideal.Quotient.mk I_l)) := by
    have hkey : (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading l)
          one_pos).inv ≫ iI.resLE W_l V_l hpre_I.ge ≫ (Proj.basicOpenIsoSpec (projSpaceGraded R N)
          (X l) (X_mem_projSpaceGraded R N l) one_pos).hom =
        Spec.map (ofHom (Away.map (gradedQuotientMkRing I) (X l))) :=
      (cancel_mono (Proj.awayι (projSpaceGraded R N) (X l) (X_mem_projSpaceGraded R N l)
          one_pos)).mp <| by
        rw [Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc,
          Scheme.Hom.resLE_comp_ι, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
        exact (Proj.awayι_comp_map (gradedQuotientMkRing I) _ one_pos (X l)
          (X_mem_projSpaceGraded R N l)).trans (by rw [Proj.basicOpenIsoSpec_inv_ι]; rfl)
    rw [← Category.assoc, ← Iso.eq_comp_inv, projSpaceChartIso_inv_eq]
    dsimp only [e_V]; rw [Iso.trans_inv, Category.assoc]
    apply (cancel_mono (Proj.basicOpenIsoSpec (projSpaceGraded R N) (X l)
      (X_mem_projSpaceGraded R N l) one_pos).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rw [hkey]
    simp only [Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op]
    rw [← Spec.map_comp]
    refine (Spec.map_comp (ofHom (Away.map (gradedQuotientMkRing I) (X l)))
      (ofHom (I.awayEquivDehomogenize l).toRingEquiv.toRingHom)).symm.trans ?_
    congr 1; apply CommRingCat.hom_ext; ext z
    obtain ⟨m, p, hp, hmk⟩ := Away.mk_surjective (projSpaceGraded R N)
      (X_mem_projSpaceGraded R N l) z
    change I.awayEquivDehomogenize l (Away.map (gradedQuotientMkRing I) (X l) z) =
      Ideal.Quotient.mk I_l (projSpaceAwayEquiv R N l z)
    rw [← hmk, Away.map_mk]
    exact (I.awayEquivDehomogenize_mk l (p := p) ((gradedQuotientMkRing I).map_mem hp)).trans
      (congrArg (Ideal.Quotient.mk I_l) (projSpaceAwayEquiv_mk R N l hp).symm)
  have hSpec_φ : hUaff.isoSpec.hom ≫ Spec.map (ofHom φ) =
      i_Y.resLE W_l U hUle ≫ (projSpaceChartIso R N l).hom := by
    rw [hUaff.isoSpec_hom]; exact toSpecΓ_comp_SpecMap_ringChartCoordHom i_Y l U hUle
  have hfst_le : j ⁻¹ᵁ U ≤ (pullback.snd i_Y iI) ⁻¹ᵁ V_l := fun x hx ↦ by
    change pullback.snd i_Y iI x ∈ V_l; rw [← hpre_I, Scheme.Hom.mem_preimage,
      ← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]; exact hUle hx
  let q_V := (pullback.snd i_Y iI).resLE V_l (j ⁻¹ᵁ U) hfst_le
  have hpb_open : IsPullback (j ∣_ U) q_V (i_Y.resLE W_l U hUle) (iI.resLE W_l V_l hpre_I.ge) := by
    have hcomm : (j ∣_ U) ≫ i_Y.resLE W_l U hUle = q_V ≫ iI.resLE W_l V_l hpre_I.ge := by
      rw [← cancel_mono W_l.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc]
      dsimp only [q_V, j]; rw [Scheme.Hom.resLE_comp_ι_assoc, pullback.condition]
    have houter : IsPullback (j ∣_ U) (q_V ≫ V_l.ι) (i_Y.resLE W_l U hUle ≫ W_l.ι) iI := by
      rw [Scheme.Hom.resLE_comp_ι (pullback.snd i_Y iI) hfst_le, Scheme.Hom.resLE_comp_ι i_Y hUle]
      exact (isPullback_morphismRestrict j U).paste_vert (IsPullback.of_hasPullback i_Y iI)
    exact IsPullback.of_bot houter hcomm <| (isPullback_morphismRestrict iI W_l).of_iso
      { hom := (Proj I.quotientGrading).homOfLE hpre_I.le
        inv := (Proj I.quotientGrading).homOfLE hpre_I.ge
        hom_inv_id := by rw [← cancel_mono (iI ⁻¹ᵁ W_l).ι]; simp
        inv_hom_id := by rw [← cancel_mono V_l.ι]; simp } (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [← cancel_mono W_l.ι]; simp [Scheme.Hom.resLE_comp_ι]) (by simp) (by simp) (by simp)
  have hpb_spec : IsPullback ((j ∣_ U) ≫ hUaff.isoSpec.hom) (q_V ≫ e_V.hom)
      (Spec.map (ofHom φ)) (Spec.map (ofHom (Ideal.Quotient.mk I_l))) :=
    hpb_open.of_iso (Iso.refl _) hUaff.isoSpec e_V (projSpaceChartIso R N l) (by simp) (by simp)
      hSpec_φ.symm (by rw [← hiI_chart, Iso.hom_inv_id_assoc])
  let _ : Algebra (MvPolynomial (Fin N) R) Γ(Y, U) := φ.toAlgebra
  let htensor := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(Y, U)
    I_l).toRingEquiv.toCommRingCatIso
  refine ⟨hpb_spec.isoPullback ≪≫
    pullbackSpecIso (MvPolynomial (Fin N) R) Γ(Y, U) (MvPolynomial (Fin N) R ⧸ I_l) ≪≫
    Scheme.Spec.mapIso htensor.op, ?_⟩
  change (hpb_spec.isoPullback.hom ≫ (pullbackSpecIso _ _ _).hom ≫ Spec.map htensor.hom) ≫
    Spec.map (ofHom (Ideal.Quotient.mk J)) = (j ∣_ U) ≫ hUaff.isoSpec.hom
  simp only [Category.assoc]; rw [← Spec.map_comp,
    show ofHom (Ideal.Quotient.mk J) ≫ htensor.hom = ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := MvPolynomial (Fin N) R) (A := Γ(Y, U))
        (B := MvPolynomial (Fin N) R ⧸ I_l)) from by ext b; rfl,
    pullbackSpecIso_hom_fst]; exact hpb_spec.isoPullback_hom_fst

/-- Fiberwise quotient smoothness spreads to a principal open: if `B` is smooth of dim `d + 1`
over Noetherian `R` and the fiber `κ(p) ⊗_R (B / (h))` is smooth of dim `d` over `κ(p)`, then
every prime `q` of `B / (h)` over `p` has a principal open `Localization.Away s` (`s ∉ q`) smooth
of relative dimension `d` over `R`. -/
theorem exists_notMem_smoothOfRelativeDimension_quotient_of_fiber {R B : Type} [CommRing R]
    [IsNoetherianRing R] [CommRing B] [Algebra R B] {d : ℕ}
    [Algebra.SmoothOfRelativeDimension (d + 1) R B] (h : B) (p : Ideal R) [p.IsPrime]
    [Algebra.SmoothOfRelativeDimension d p.ResidueField
      (p.Fiber B ⧸ Ideal.span {(1 : p.ResidueField) ⊗ₜ[R] h})]
    (q : Ideal (B ⧸ Ideal.span {h})) [q.IsPrime]
    (hqp : q.comap (algebraMap R (B ⧸ Ideal.span {h})) = p) :
    ∃ s : B ⧸ Ideal.span {h}, s ∉ q ∧
      Algebra.SmoothOfRelativeDimension d R (Localization.Away s) := by
  let S := B ⧸ Ideal.span {h}; let r : Ideal B := q.comap (Ideal.Quotient.mk (Ideal.span {h}))
  have _ : r.IsPrime := Ideal.IsPrime.comap _; have hrp : r.comap (algebraMap R B) = p := hqp
  have _ := Algebra.SmoothOfRelativeDimension.smooth (d + 1) (R := R) (S := B)
  have _ : Algebra.FinitePresentation R B := inferInstance
  have _ : Module.Flat R B := inferInstance
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have _ : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton h)
  have hreg_fib : IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[R] h) :=
    isSMulRegular_of_smoothOfRelativeDimension_quotient (R := p.ResidueField) (d := d) _
  have _ := (Module.Flat.isSMulRegular_localization_of_isSMulRegular_fiber p hreg_fib r hrp).2
  obtain ⟨e_loc⟩ := locQuotientEquivAtPrime h q
  have _ : Module.Flat R (Localization.AtPrime q) :=
    Module.Flat.of_linearEquiv (e_loc.symm.toLinearEquiv.restrictScalars R)
  have _ : q.LiesOver p := ⟨hqp.symm⟩
  let Rp := Localization.AtPrime p; let Sq := Localization.AtPrime q
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let _ : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  have _ : IsLocalHom (algebraMap Rp Sq) := Localization.isLocalHom_localRingHom _ _ _ _
  have _ : IsLocalizedModule p.primeCompl (LinearMap.id : Sq →ₗ[R] Sq) :=
    { map_units := fun x ↦ by
        have hu := IsLocalization.map_units (M := q.primeCompl) Sq
          ⟨algebraMap R S x.1, fun hm ↦ x.2 (hqp ▸ hm)⟩
        convert hu.map (Algebra.lmul R Sq).toRingHom; ext z
        simp only [Module.algebraMap_end_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply R S Sq]; rfl
      surj := fun y ↦ ⟨⟨y, 1⟩, by simp⟩
      exists_of_eq := fun {x y} hxy ↦ ⟨1, by simpa using hxy⟩ }
  have _ : Module.Flat Rp Sq :=
    Module.Flat.of_isLocalizedModule (R := R) (Rp := Rp) (M := Sq) p.primeCompl LinearMap.id
  let f_Sp : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
    (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩; simpa [IsScalarTower.algebraMap_apply R S Sq] using
        IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap R S x, fun hm ↦ hx (hqp ▸ hm)⟩)
  let _ : Algebra Sp Sq := f_Sp.toRingHom.toAlgebra
  have _ : IsScalarTower R Sp Sq := IsScalarTower.to₁₃₄ R S Sp Sq
  have _ : IsScalarTower Rp Sp Sq := IsScalarTower.of_algebraMap_eq' <|
    IsLocalization.ringHom_ext p.primeCompl (by simp only [RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq])
  have _ : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    IsLocalization.isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; exact fun hm ↦ hx (hqp ▸ hm))
  have _ : Algebra.IsPushout R Rp S Sp :=
    (Algebra.isPushout_of_isLocalization p.primeCompl _ _ _).symm
  have _ : Algebra.FinitePresentation Rp Sp :=
    Algebra.FinitePresentation.equiv (Algebra.IsPushout.equiv R Rp S Sp)
  have _ : Algebra.SmoothOfRelativeDimension d p.ResidueField (p.Fiber S) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv <|
      ((Algebra.TensorProduct.tensorQuotientEquiv (R := R) p.ResidueField B p.ResidueField
        (Ideal.span {h})).trans (Ideal.quotientEquivAlgOfEq p.ResidueField
          (show (Ideal.span {h}).map Algebra.TensorProduct.includeRight =
              Ideal.span {(1 : p.ResidueField) ⊗ₜ[R] h} by
            rw [Ideal.map_span, Set.image_singleton]; rfl))).symm
  have _ : Algebra.FormallySmooth p.ResidueField (p.Fiber S) :=
    Algebra.SmoothOfRelativeDimension.formallySmooth d (R := p.ResidueField)
  have _ : Algebra.FormallySmooth (ResidueField Rp) (ResidueField Rp ⊗[Rp] Sq) := by
    let _ : Algebra S (ResidueField Rp ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
    have _ := Algebra.FormallySmooth.comp (ResidueField Rp) (ResidueField Rp ⊗[R] S)
      ((ResidueField Rp ⊗[R] S) ⊗[S] Sq)
    let e : ResidueField Rp ⊗[R] S ≃ₐ[S] S ⊗[R] ResidueField Rp :=
      { __ := Algebra.TensorProduct.comm _ _ _, commutes' := fun _ ↦ rfl }
    let e' : (ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[R] ResidueField Rp ⊗[Rp] Sq :=
      ((Algebra.TensorProduct.comm _ _ _).restrictScalars R).trans <|
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := S)) e).restrictScalars R).trans <|
      ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R).trans <|
      (Algebra.TensorProduct.comm _ _ _).trans (Algebra.TensorProduct.equivOfCompatibleSMul ..)
    let e'' : (ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[ResidueField Rp] ResidueField Rp ⊗[Rp] Sq :=
      { __ := e'
        commutes' := fun x ↦ AlgHom.congr_fun (show e'.toAlgHom.comp
          (IsScalarTower.toAlgHom R p.ResidueField _) = IsScalarTower.toAlgHom R p.ResidueField _
            by ext) x }
    exact Algebra.FormallySmooth.of_equiv e''
  have _ : Algebra.FormallySmooth Rp Sq :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (R := Rp) (S := Sq) (P := Sp)
      (Algebra.algebraMapSubmonoid Sp q.primeCompl)
  have _ : Algebra.IsSmoothAt R q := Algebra.FormallySmooth.comp R Rp Sq
  obtain ⟨s, hsq, ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  have hs_dim : Algebra.SmoothOfRelativeDimension P.dimension R (Localization.Away s) :=
    let _ : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R (Localization.Away s) :=
      ⟨ι, σ, inferInstance, inferInstance, P, rfl⟩
    inferInstance
  have _ : Algebra.SmoothOfRelativeDimension P.dimension p.ResidueField
      (p.Fiber (Localization.Away s)) := inferInstance
  let s_fib : p.Fiber S := (1 : p.ResidueField) ⊗ₜ[R] s
  let e_fib : p.Fiber (Localization.Away s) ≃ₐ[p.ResidueField] Localization.Away s_fib :=
    IsLocalization.Away.tensorProductEquivTMulRight R p.ResidueField s (Localization.Away s)
  have _ : Algebra.SmoothOfRelativeDimension d p.ResidueField (p.Fiber (Localization.Away s)) :=
    Algebra.SmoothOfRelativeDimension.of_algEquiv e_fib.symm
  have _ : Nontrivial (p.Fiber (Localization.Away s)) := by
    let Q := (PrimeSpectrum.preimageEquivFiber R S ⟨p, inferInstance⟩
      ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext hqp⟩).asIdeal
    have hQ_comap : Q.comap (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField)
        (B := S)) = q := congrArg PrimeSpectrum.asIdeal (congrArg Subtype.val
      ((PrimeSpectrum.preimageEquivFiber R S ⟨p, inferInstance⟩).symm_apply_apply
        ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext hqp⟩))
    exact e_fib.toRingEquiv.nontrivial_congr.mpr <| nontrivial_of_ne 0 1 fun h01 ↦ by
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
        (Submonoid.powers s_fib) (Localization.Away s_fib) 1).mp (by rw [map_one]; exact h01.symm)
      rw [mul_one] at hn
      refine hsq (hQ_comap ▸ Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_)
      change Algebra.TensorProduct.includeRight (s ^ n) ∈ Q
      rw [map_pow]; exact (show s_fib ^ n = 0 from hn) ▸ Q.zero_mem
  have hPd : P.dimension = d := Algebra.SmoothOfRelativeDimension.eq_of_nontrivial
    (R := p.ResidueField) (S := p.Fiber (Localization.Away s))
  exact ⟨s, hsq, hPd ▸ hs_dim⟩

end RegularityAndBertini

end PaperLib.AlgebraicGeometry.Cohomology.Etale
