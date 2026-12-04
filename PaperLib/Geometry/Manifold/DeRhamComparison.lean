/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.SmoothMayerVietoris
public import PaperLib.Geometry.Manifold.WhiteheadCover
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# De Rham's Theorem: Comparison Between De Rham and Singular Cohomology

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of de
Rham's comparison theorem on compact Hausdorff boundaryless smooth manifolds modeled on
finite-dimensional real normed spaces, via Mayer–Vietoris induction on finite geodesically convex
Whitehead good covers (`WhiteheadCover.exists_finite_whiteheadCover`) and the Poincaré lemma on
Euclidean spaces (`TauCeti.subsingleton_deRhamCohomology_normedSpace`).

1. **Point base case (`DeRhamComparison.quasiIso_smoothSingular_ι_point`,
   `DeRhamComparison.finite_deRhamCohomology_point`,
   `DeRhamComparison.quasiIso_deRhamIntegration_point`)**:
   On `EuclideanSpace ℝ (Fin 0)`, every singular simplex is constant and hence smooth, de Rham
   cohomology has dimension `1` in degree `0` and vanishes in positive degrees, and
   `TauCeti.deRhamIntegration` is a quasi-isomorphism matching evaluation at `1` on `0`-forms.
2. **Empty and smoothly contractible open subsets
   (`DeRhamComparison.quasiIso_smoothSingular_ι_of_isEmpty`,
   `DeRhamComparison.finite_deRhamCohomology_of_isEmpty`,
   `DeRhamComparison.quasiIso_deRhamIntegration_of_isEmpty`,
   `DeRhamComparison.quasiIso_smoothSingular_ι_of_isSmoothlyContractible`,
   `DeRhamComparison.finite_deRhamCohomology_of_isSmoothlyContractible`,
   `DeRhamComparison.quasiIso_deRhamIntegration_of_isSmoothlyContractible`)**:
   Comparison holds trivially on empty manifolds and transfers across smooth homotopy equivalences
   to the point for every smoothly contractible open subset
   (`WhiteheadCover.IsSmoothlyContractible`).
3. **Model and general de Rham comparison (`DeRhamComparison.deRham_comparison_model`,
   `DeRhamComparison.deRham_comparison`)**:
   On a compact Hausdorff boundaryless smooth manifold `M` modeled on `EuclideanSpace ℝ (Fin m)`,
   equipping `M` with a smooth Riemannian metric produces a finite Whitehead good cover, and a
   Mayer–Vietoris induction using `SmoothSingular.quasiIso_deRhamIntegration_sup`,
   `SmoothSingular.quasiIso_cochainComplexMap_smoothSingular_ι_sup`, and
   `SmoothSingular.finite_deRhamCohomology_sup` establishes finite-dimensionality and
   quasi-isomorphisms on `⊤`, hence `H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ H_k(M; ℝ)` via Kronecker
   pairing and universal coefficients. Model reduction transfers the result to arbitrary compact
   Hausdorff boundaryless $C^\infty$ manifolds modeled on finite-dimensional real normed spaces.

## Main declarations

* `DeRhamComparison.quasiIso_smoothSingular_ι_point`
* `DeRhamComparison.finite_deRhamCohomology_point`
* `DeRhamComparison.quasiIso_deRhamIntegration_point`
* `DeRhamComparison.quasiIso_smoothSingular_ι_of_isEmpty`
* `DeRhamComparison.finite_deRhamCohomology_of_isEmpty`
* `DeRhamComparison.quasiIso_deRhamIntegration_of_isEmpty`
* `DeRhamComparison.quasiIso_smoothSingular_ι_of_isSmoothlyContractible`
* `DeRhamComparison.finite_deRhamCohomology_of_isSmoothlyContractible`
* `DeRhamComparison.quasiIso_deRhamIntegration_of_isSmoothlyContractible`
* `DeRhamComparison.deRham_comparison_model`
* `DeRhamComparison.finite_deRhamCohomology_of_compact`
* `DeRhamComparison.deRham_comparison`
-/

public section

noncomputable section

open Bundle CategoryTheory Manifold Opposite Set Simplicial TopologicalSpace Topology
open scoped ContDiff Manifold

namespace DeRhamComparison

/-! ### 1. Generic Categorical and Homological Helpers -/

section Helpers

private lemma subsingleton_of_isZero_moduleCat {X : ModuleCat.{0} ℝ}
    (hX : Limits.IsZero X) : Subsingleton X := by
  have hid : (𝟙 X : X ⟶ X) = 0 := hX.eq_of_src (𝟙 X) 0
  refine ⟨fun a b ↦ ?_⟩
  have hzero : ∀ x : X, x = 0 := fun x ↦ by
    calc x = (𝟙 X : X ⟶ X) x := rfl
      _ = (0 : X ⟶ X) x := congrArg (fun φ : X ⟶ X ↦ φ x) hid
      _ = 0 := rfl
  exact (hzero a).trans (hzero b).symm

private lemma bijective_of_subsingleton_linearMap
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [Subsingleton V] [Subsingleton W] (f : V →ₗ[ℝ] W) : Function.Bijective f :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private lemma isIso_moduleCat_of_bijective
    {V W : ModuleCat.{0} ℝ} (f : V ⟶ W) (hf : Function.Bijective f.hom) : IsIso f := by
  let e : V ≃ₗ[ℝ] W := LinearEquiv.ofBijective f.hom hf
  exact ⟨⟨ModuleCat.ofHom e.symm.toLinearMap,
    by ext x; exact e.symm_apply_apply x,
    by ext x; exact e.apply_symm_apply x⟩⟩

private lemma isIso_of_top_subcomplex {X : SSet.{0}} (S : X.Subcomplex) (hS : S = ⊤) :
    IsIso S.ι := by
  have heq : S.ι = (SSet.Subcomplex.eqToIso hS).hom ≫ (SSet.Subcomplex.topIso X).hom := by
    rw [SSet.Subcomplex.topIso_hom]
    simp [SSet.Subcomplex.eqToIso]
  rw [heq]
  exact IsIso.comp_isIso

private lemma quasiIso_of_isIso_chain
    {X Y : SSet.{0}} (φ : X ⟶ Y) [IsIso φ] :
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) φ) := by
  have _ : IsIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ)
      (M := ModuleCat.of ℝ ℝ) φ) :=
    ⟨⟨SSet.cochainComplexMap (inv φ),
      by rw [← SSet.cochainComplexMap_comp, IsIso.inv_hom_id, SSet.cochainComplexMap_id],
      by rw [← SSet.cochainComplexMap_comp, IsIso.hom_inv_id, SSet.cochainComplexMap_id]⟩⟩
  exact inferInstance

private lemma bijective_homologyMap_of_quasiIso
    {K L : CochainComplex (ModuleCat.{0} ℝ) ℕ} (f : K ⟶ L) (hf : QuasiIso f) (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap f k).hom := by
  rw [quasiIso_iff] at hf
  have _ : IsIso (HomologicalComplex.homologyMap f k) :=
    (quasiIsoAt_iff_isIso_homologyMap f k).mp (hf k)
  exact ((asIso (HomologicalComplex.homologyMap f k)).toLinearEquiv).bijective

end Helpers

/-! ### 2. Point Base Case (`EuclideanSpace ℝ (Fin 0)`) -/

section PointCase

private lemma subsingleton_eucl0 : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩

private lemma isIso_smoothSingular_ι_point :
    IsIso (TauCeti.smoothSingularSubcomplex (𝓡 0) (EuclideanSpace ℝ (Fin 0))).ι := by
  have _ := subsingleton_eucl0
  refine isIso_of_top_subcomplex _ ?_
  rw [eq_top_iff]
  intro k σ _
  refine TauCeti.mem_smoothSingularSubcomplex_of_contMDiffOn σ
    (U := Set.univ) (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)))
    contMDiffOn_const Filter.univ_mem fun _ ↦ Subsingleton.elim _ _

/-- On the 0-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)`, inclusion of the smooth
singular subcomplex induces a cochain quasi-isomorphism. -/
theorem quasiIso_smoothSingular_ι_point :
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TauCeti.smoothSingularSubcomplex (𝓡 0) (EuclideanSpace ℝ (Fin 0))).ι) := by
  have _ := isIso_smoothSingular_ι_point
  exact quasiIso_of_isIso_chain _

/-- De Rham cohomology of `EuclideanSpace ℝ (Fin 0)` is finite-dimensional over `ℝ` in every
degree. -/
theorem finite_deRhamCohomology_point (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) k) := by
  have _ := subsingleton_eucl0
  cases k with
  | zero =>
    let e : ℝ ≃ₗ[ℝ] TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 :=
      LinearEquiv.ofBijective (TauCeti.deRhamCohomology.const (𝓡 0) (EuclideanSpace ℝ (Fin 0)))
        ⟨TauCeti.deRhamCohomology.const_injective, fun c ↦
          let ⟨r, hr⟩ := TauCeti.deRhamCohomology.exists_eq_const c
          ⟨r, hr.symm⟩⟩
    exact Module.Finite.equiv e
  | succ n =>
    have _ : Subsingleton (TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (n + 1)) :=
      TauCeti.subsingleton_deRhamCohomology_normedSpace (E := EuclideanSpace ℝ (Fin 0)) n
    have _ : Finite (TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (n + 1)) :=
      Finite.of_subsingleton
    exact Module.Finite.of_finite

private lemma bijective_integration_point_succ (n : ℕ) :
    Function.Bijective
      (TauCeti.deRhamCohomology.integration (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (n + 1)) := by
  let Pt := EuclideanSpace ℝ (Fin 0)
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let ιPt := (TauCeti.smoothSingularSubcomplex (𝓡 0) Pt).ι
  have _ := subsingleton_eucl0
  have _ : Unique Pt := ⟨⟨0⟩, fun x ↦ Subsingleton.elim x 0⟩
  have _ := isIso_smoothSingular_ι_point
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀) ιPt) (n + 1)) := by
    have hq := quasiIso_smoothSingular_ι_point
    rw [quasiIso_iff] at hq
    exact (quasiIsoAt_iff_isIso_homologyMap _ (n + 1)).mp (hq (n + 1))
  have _ : Subsingleton (TauCeti.deRhamCohomology (𝓡 0) Pt (n + 1)) :=
    TauCeti.subsingleton_deRhamCohomology_normedSpace (E := Pt) n
  have hz_sing : Limits.IsZero ((TopCat.of Pt).singularCohomology R₀ ℝ R₀ (n + 1)) :=
    TauCeti.isZero_singularCohomology_point R₀ ℝ R₀ (TopCat.of Pt) (Nat.succ_ne_zero n)
  have hz_sm : Limits.IsZero
      ((((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀
        ).linearYonedaObj ℝ R₀).homology (n + 1)) :=
    Limits.IsZero.of_iso hz_sing
      (asIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀) ιPt) (n + 1))).symm
  have _ := subsingleton_of_isZero_moduleCat hz_sm
  exact bijective_of_subsingleton_linearMap _

private lemma bijective_integration_point_zero :
    Function.Bijective
      (TauCeti.deRhamCohomology.integration (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0) := by
  let Pt := EuclideanSpace ℝ (Fin 0)
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let ιPt := (TauCeti.smoothSingularSubcomplex (𝓡 0) Pt).ι
  have _ := subsingleton_eucl0
  have _ : Unique Pt := ⟨⟨0⟩, fun x ↦ Subsingleton.elim x 0⟩
  have _ := isIso_smoothSingular_ι_point
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀) ιPt) 0) := by
    have hq := quasiIso_smoothSingular_ι_point
    rw [quasiIso_iff] at hq
    exact (quasiIsoAt_iff_isIso_homologyMap _ 0).mp (hq 0)
  let eConst : ℝ ≃ₗ[ℝ] TauCeti.deRhamCohomology (𝓡 0) Pt 0 :=
    LinearEquiv.ofBijective (TauCeti.deRhamCohomology.const (𝓡 0) Pt)
      ⟨TauCeti.deRhamCohomology.const_injective, fun c ↦
        let ⟨r, hr⟩ := TauCeti.deRhamCohomology.exists_eq_const c
        ⟨r, hr.symm⟩⟩
  let i₀ := TauCeti.deRhamCohomology.integration (𝓡 0) Pt 0
  let fMap := SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀) ιPt
  let eι : (TopCat.of Pt).singularCohomology R₀ ℝ R₀ 0 ≃ₗ[ℝ]
      ((((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀
        ).linearYonedaObj ℝ R₀).homology 0) :=
    (asIso (HomologicalComplex.homologyMap fMap 0)).toLinearEquiv
  let ePt : (TopCat.of Pt).singularCohomology R₀ ℝ R₀ 0 ≃ₗ[ℝ] (R₀ ⟶ R₀) :=
    (TauCeti.singularCohomologyPointZeroIso R₀ ℝ R₀ (TopCat.of Pt)).toLinearEquiv
  let eHom : (R₀ ⟶ R₀) ≃ₗ[ℝ] (ℝ →ₗ[ℝ] ℝ) := ModuleCat.homLinearEquiv
  let eRing : (ℝ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] ℝ := LinearMap.ringLmapEquivSelf ℝ ℝ ℝ
  let Φ : ℝ →ₗ[ℝ] ℝ :=
    eRing.toLinearMap.comp (eHom.toLinearMap.comp
      (ePt.toLinearMap.comp (eι.symm.toLinearMap.comp (i₀.comp eConst.toLinearMap))))
  have hΦ1 : Φ 1 = 1 := by
    let φ₁ : TauCeti.closedForms (𝓡 0) Pt 0 :=
      (TauCeti.closedFormsZeroEquiv (𝓡 0) Pt).symm (LocallyConstant.const Pt 1)
    have hc1 : eConst 1 = TauCeti.deRhamCohomology.mk (𝓡 0) 0 φ₁ :=
      TauCeti.deRhamCohomology.const_eq_mk (M := Pt) 1
    have hi1 : i₀ (eConst 1) =
        (((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀
          ).linearYonedaObj ℝ R₀).homologyπ 0
          (TauCeti.integrationCocycle (𝓡 0) Pt 0 φ₁) := by
      rw [hc1]
      exact TauCeti.deRhamCohomology.integration_mk (𝓡 0) Pt 0 φ₁
    have hcyc_eq :
        (HomologicalComplex.cyclesMap fMap 0)
            ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀)) =
          TauCeti.integrationCocycle (𝓡 0) Pt 0 φ₁ := by
      have hinj : Function.Injective
          ((((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀
            ).linearYonedaObj ℝ R₀).iCycles 0) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hinj
      have hcyci :
          (((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀
            ).linearYonedaObj ℝ R₀).iCycles 0
              ((HomologicalComplex.cyclesMap fMap 0)
                ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀))) =
          (fMap.f 0)
            (((TopCat.of Pt).singularCochainComplex R₀ ℝ R₀).iCycles 0
              ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀))) :=
        congrArg
          (fun ψ ↦ (ConcreteCategory.hom ψ) ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀)))
          (HomologicalComplex.cyclesMap_i fMap 0)
      have hφ_eq : φ₁.1 = TauCeti.SmoothForm.ofFunction
          (ContMDiffMap.const (I := 𝓡 0) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ)) := by
        apply Subtype.ext
        rw [TauCeti.SmoothForm.coe_ofFunction]
        exact (TauCeti.coe_closedFormsZeroEquiv_symm_apply (𝓡 0)
          (LocallyConstant.const Pt (1 : ℝ))).trans rfl
      rw [hcyci]
      dsimp only [fMap]
      rw [SSet.cochainComplexMap_f_apply, TopCat.iCycles_constSingularCocycle,
        TauCeti.iCycles_integrationCocycle, hφ_eq,
        ← TauCeti.deRhamIntegration_f_inv_apply (𝓡 0) Pt 0
          (TauCeti.SmoothForm.ofFunction
            (ContMDiffMap.const (I := 𝓡 0) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ)))]
      let lhsCoh : ((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀).X 0 ⟶
          R₀ :=
        (SSet.chainComplexMap ιPt R₀).f 0 ≫ (TopCat.toSSet.obj (TopCat.of Pt)).constCochain (𝟙 R₀)
      let rhsCoh : ((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).chainComplex R₀).X 0 ⟶
          R₀ :=
        (TauCeti.deRhamIntegration (𝓡 0) Pt).f 0
          ((TauCeti.deRhamComplexXIso (𝓡 0) 0).inv
            (TauCeti.SmoothForm.ofFunction
              (ContMDiffMap.const (I := 𝓡 0) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ))))
      change lhsCoh = rhsCoh
      apply SSet.chainComplex_hom_ext
      intro σ
      dsimp only [lhsCoh, rhsCoh]
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ιChainComplex_constCochain]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (1 : ℝ) =
        (((TauCeti.deRhamIntegration (𝓡 0) Pt).f 0
          ((TauCeti.deRhamComplexXIso (𝓡 0) 0).inv
            (TauCeti.SmoothForm.ofFunction
              (ContMDiffMap.const (I := 𝓡 0) (I' := 𝓘(ℝ, ℝ)) 1)))).hom
            (((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet).ιChainComplex
              (R := R₀) σ).hom 1))
      exact (TauCeti.deRhamIntegration_f_inv_apply_one (𝓡 0) Pt σ).symm
    have heq_hom : i₀ (eConst 1) = eι (ePt.symm (𝟙 R₀)) := by
      have hinv : ePt.symm (𝟙 R₀) =
          ((TopCat.of Pt).singularCochainComplex R₀ ℝ R₀).homologyπ 0
            ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀)) :=
        TauCeti.singularCohomologyPointZeroIso_inv_apply R₀ ℝ R₀ (TopCat.of Pt) (𝟙 R₀)
      rw [hi1, hinv]
      change _ = (HomologicalComplex.homologyMap fMap 0)
        (((TopCat.of Pt).singularCochainComplex R₀ ℝ R₀).homologyπ 0
          ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀)))
      have hnat := congrArg
        (fun g ↦ (ConcreteCategory.hom g) ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀)))
        (HomologicalComplex.homologyπ_naturality fMap 0)
      change (ConcreteCategory.hom (HomologicalComplex.homologyMap fMap 0))
          ((ConcreteCategory.hom (((TopCat.of Pt).singularCochainComplex R₀ ℝ R₀).homologyπ 0))
            ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀))) =
        (ConcreteCategory.hom ((((TauCeti.smoothSingularSubcomplex (𝓡 0) Pt : SSet
          ).chainComplex R₀).linearYonedaObj ℝ R₀).homologyπ 0))
          ((ConcreteCategory.hom (HomologicalComplex.cyclesMap fMap 0))
            ((TopCat.of Pt).constSingularCocycle ℝ (𝟙 R₀))) at hnat
      rw [hnat, hcyc_eq]
    dsimp only [Φ, LinearMap.comp_apply]
    change eRing (eHom (ePt (eι.symm (i₀ (eConst 1))))) = 1
    rw [heq_hom, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hΦ_bij : Function.Bijective Φ := by
    have hΦ_id : Φ = LinearMap.id := LinearMap.ext_ring hΦ1
    rw [hΦ_id]
    exact Function.bijective_id
  have h1 := eRing.bijective
  have h2 := eHom.bijective
  have h3 := ePt.bijective
  have h4 := eι.symm.bijective
  have h4321 : Function.Bijective (eRing.toLinearMap.comp
      (eHom.toLinearMap.comp (ePt.toLinearMap.comp eι.symm.toLinearMap))) :=
    h1.comp (h2.comp (h3.comp h4))
  have h_comp : Function.Bijective ((eRing.toLinearMap.comp
      (eHom.toLinearMap.comp (ePt.toLinearMap.comp eι.symm.toLinearMap))).comp i₀) := by
    have heq : (eRing.toLinearMap.comp
        (eHom.toLinearMap.comp (ePt.toLinearMap.comp eι.symm.toLinearMap))).comp i₀ =
        Φ.comp eConst.symm.toLinearMap := by
      ext x
      simp [Φ]
    rw [heq]
    exact hΦ_bij.comp eConst.symm.bijective
  exact (Function.Bijective.of_comp_iff' h4321 i₀).mp h_comp

/-- On `EuclideanSpace ℝ (Fin 0)`, `TauCeti.deRhamIntegration` is a cochain quasi-isomorphism. -/
theorem quasiIso_deRhamIntegration_point :
    QuasiIso (TauCeti.deRhamIntegration (𝓡 0) (EuclideanSpace ℝ (Fin 0))) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, TauCeti.deRhamCohomology.homologyMap_deRhamIntegration]
  refine isIso_moduleCat_of_bijective _ ?_
  cases k with
  | zero => exact bijective_integration_point_zero
  | succ n => exact bijective_integration_point_succ n

end PointCase

/-! ### 3. Empty Manifolds and Smoothly Contractible Open Subsets -/

section EmptyAndContractible

private lemma subsingleton_deRhamCohomology_of_isEmpty
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] (k : ℕ) :
    Subsingleton (TauCeti.deRhamCohomology I M k) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I k a
  obtain ⟨ψ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I k b
  exact congrArg (TauCeti.deRhamCohomology.mk I k)
    (Subtype.ext (Subtype.ext (funext isEmptyElim)))

private lemma hasDimensionLT_toSSet_of_isEmpty (M : Type) [TopologicalSpace M] [IsEmpty M] :
    (TopCat.toSSet.obj (TopCat.of M)).HasDimensionLT 0 :=
  (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ ↦
    isEmptyElim (TopCat.toSSetObj₀Equiv σ)

private lemma isIso_smoothSingular_ι_of_isEmpty
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] :
    IsIso (TauCeti.smoothSingularSubcomplex I M).ι := by
  refine isIso_of_top_subcomplex _ ?_
  rw [eq_top_iff]
  intro k σ _
  exact isEmptyElim ((TopCat.of M).toSSetObj₀Equiv
    ((TopCat.toSSet.obj (TopCat.of M)).map (SimplexCategory.const ⦋0⦌ k.unop 0).op σ))

/-- On an empty manifold `M`, inclusion of the smooth singular subcomplex induces a cochain
quasi-isomorphism. -/
theorem quasiIso_smoothSingular_ι_of_isEmpty
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] :
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TauCeti.smoothSingularSubcomplex I M).ι) := by
  have _ := isIso_smoothSingular_ι_of_isEmpty I M
  exact quasiIso_of_isIso_chain _

/-- De Rham cohomology of an empty manifold is finite-dimensional (`Subsingleton`) in every
degree. -/
theorem finite_deRhamCohomology_of_isEmpty
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology I M k) := by
  have _ := subsingleton_deRhamCohomology_of_isEmpty I M k
  have _ : Finite (TauCeti.deRhamCohomology I M k) := Finite.of_subsingleton
  exact Module.Finite.of_finite

/-- On an empty manifold `M`, `TauCeti.deRhamIntegration` is a cochain quasi-isomorphism. -/
theorem quasiIso_deRhamIntegration_of_isEmpty
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsEmpty M] :
    QuasiIso (TauCeti.deRhamIntegration I M) := by
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  have _ := isIso_smoothSingular_ι_of_isEmpty I M
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, TauCeti.deRhamCohomology.homologyMap_deRhamIntegration]
  refine isIso_moduleCat_of_bijective _ ?_
  have _ := subsingleton_deRhamCohomology_of_isEmpty I M k
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplex I M).ι) k) := by
    have hq := quasiIso_smoothSingular_ι_of_isEmpty I M
    rw [quasiIso_iff] at hq
    exact (quasiIsoAt_iff_isIso_homologyMap _ k).mp (hq k)
  have hz_sing : Limits.IsZero ((TopCat.of M).singularCohomology R₀ ℝ R₀ k) :=
    TauCeti.isZero_singularCohomology_of_isEmpty R₀ ℝ R₀ (TopCat.of M) k
  have hz_sm : Limits.IsZero
      ((((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex R₀
        ).linearYonedaObj ℝ R₀).homology k) :=
    Limits.IsZero.of_iso hz_sing
      (asIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex I M).ι) k)).symm
  have _ := subsingleton_of_isZero_moduleCat hz_sm
  exact bijective_of_subsingleton_linearMap _

private noncomputable def deRhamEquivPointOfHomotopy
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (p₀ : U)
    {Φ : U × Icc (0 : ℝ) 1 → U} (hΦ : ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ)
    (h0 : ∀ x, Φ (x, 0) = p₀) (h1 : ∀ x, Φ (x, 1) = x) (k : ℕ) :
    TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology I U k :=
  let _ := subsingleton_eucl0
  let f : U → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 0) → U := fun _ ↦ p₀
  let hf : ContMDiff I (𝓡 0) ∞ f := contMDiff_const
  let hg : ContMDiff (𝓡 0) I ∞ g := contMDiff_const
  let hH₂ : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡 0) ∞
      (fun _ : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 ↦ (0 : EuclideanSpace ℝ (Fin 0))) :=
    contMDiff_const
  TauCeti.deRhamCohomology.equivOfHomotopy hf hg hΦ h0 h1 hH₂
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) k

private lemma deRhamEquivPointOfHomotopy_symm_eq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (p₀ : U)
    {Φ : U × Icc (0 : ℝ) 1 → U} (hΦ : ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ)
    (h0 : ∀ x, Φ (x, 0) = p₀) (h1 : ∀ x, Φ (x, 1) = x) (k : ℕ)
    (hg : ContMDiff (𝓡 0) I ∞ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ p₀)) :
    (TauCeti.deRhamCohomology.map (fun _ : EuclideanSpace ℝ (Fin 0) ↦ p₀) hg k :
      TauCeti.deRhamCohomology I U k →
        TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) k) =
      (deRhamEquivPointOfHomotopy I p₀ hΦ h0 h1 k).symm := by
  let _ := subsingleton_eucl0
  let hf : ContMDiff I (𝓡 0) ∞ (fun _ : U ↦ (0 : EuclideanSpace ℝ (Fin 0))) := contMDiff_const
  let hH₂ : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡 0) ∞
      (fun _ : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 ↦ (0 : EuclideanSpace ℝ (Fin 0))) :=
    contMDiff_const
  funext c
  exact (TauCeti.deRhamCohomology.equivOfHomotopy_symm_apply hf hg hΦ h0 h1 hH₂
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) k c).symm

private lemma isIso_smoothSingularMap_const_of_homotopy
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens M} (p₀ : U)
    {Φ : U × Icc (0 : ℝ) 1 → U} (hΦ : ContMDiff (I.prod (𝓡∂ 1)) I ∞ Φ)
    (h0 : ∀ x, Φ (x, 0) = p₀) (h1 : ∀ x, Φ (x, 1) = x)
    (hg : ContMDiff (𝓡 0) I ∞ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ p₀)) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TauCeti.smoothSingularSubcomplexMap (fun _ : EuclideanSpace ℝ (Fin 0) ↦ p₀) hg)) k) := by
  let _ := subsingleton_eucl0
  let hf : ContMDiff I (𝓡 0) ∞ (fun _ : U ↦ (0 : EuclideanSpace ℝ (Fin 0))) := contMDiff_const
  let H₂ : EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let hH₂ : ContMDiff ((𝓡 0).prod (𝓡∂ 1)) (𝓡 0) ∞ H₂ := contMDiff_const
  exact SmoothSingular.isIso_smoothSingularCohomologyMap_of_homotopyEquiv
    (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) hg hf
    H₂ hH₂ (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    Φ hΦ h0 h1 k

/-- On any smoothly contractible open subset `U` of a charted space `M`, inclusion of the smooth
singular subcomplex induces a cochain quasi-isomorphism. -/
theorem quasiIso_smoothSingular_ι_of_isSmoothlyContractible
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens M} (hU : WhiteheadCover.IsSmoothlyContractible I U) :
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TauCeti.smoothSingularSubcomplex I U).ι) := by
  let Pt := EuclideanSpace ℝ (Fin 0)
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  have _ := subsingleton_eucl0
  obtain ⟨p₀, Φ, hΦ, h0, h1⟩ := (WhiteheadCover.isSmoothlyContractible_def I U).mp hU
  let f : U → Pt := fun _ ↦ 0
  let g : Pt → U := fun _ ↦ p₀
  have hf : ContMDiff I (𝓡 0) ∞ f := contMDiff_const
  have hg : ContMDiff (𝓡 0) I ∞ g := contMDiff_const
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplexMap g hg)) k) :=
    isIso_smoothSingularMap_const_of_homotopy I p₀ hΦ h0 h1 hg k
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplex (𝓡 0) Pt).ι) k) := by
    have hq := quasiIso_smoothSingular_ι_point
    rw [quasiIso_iff] at hq
    exact (quasiIsoAt_iff_isIso_homologyMap _ k).mp (hq k)
  let gf : TopCat.of U ⟶ TopCat.of Pt := TopCat.ofHom ⟨f, hf.continuous⟩
  let gg : TopCat.of Pt ⟶ TopCat.of U := TopCat.ofHom ⟨g, hg.continuous⟩
  let HtU : TopCat.Homotopy (gf ≫ gg) (𝟙 (TopCat.of U)) :=
    { toFun := fun z ↦ Φ (z.2, ⟨z.1.1, z.1.2.1, z.1.2.2⟩)
      continuous_toFun := hΦ.continuous.comp
        (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
      map_zero_left := fun x ↦ h0 x
      map_one_left := fun x ↦ h1 x }
  let HtP : TopCat.Homotopy (gg ≫ gf) (𝟙 (TopCat.of Pt)) :=
    { toFun := fun _ ↦ 0
      continuous_toFun := continuous_const
      map_zero_left := fun _ ↦ Subsingleton.elim _ _
      map_one_left := fun _ ↦ Subsingleton.elim _ _ }
  have _ : IsIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀) gg k) :=
    TopCat.isIso_singularCohomologyMap gg gf HtP HtU R₀ ℝ R₀ k
  have hcomm :
      SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex I U).ι ≫
        SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap g hg) =
      SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀) (TopCat.toSSet.map gg) ≫
        SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex (𝓡 0) Pt).ι := by
    rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
      TauCeti.smoothSingularSubcomplexMap_ι hg]
  have _ : IsIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplex I U).ι) k ≫
      HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap g hg)) k) := by
    rw [← HomologicalComplex.homologyMap_comp, hcomm, HomologicalComplex.homologyMap_comp]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right
    (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplex I U).ι) k)
    (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplexMap g hg)) k)

/-- De Rham cohomology of a smoothly contractible open subset `U` of a smooth manifold is
finite-dimensional over `ℝ` in every degree. -/
theorem finite_deRhamCohomology_of_isSmoothlyContractible
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (hU : WhiteheadCover.IsSmoothlyContractible I U) (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology I U k) := by
  obtain ⟨p₀, _, hΦ, h0, h1⟩ := (WhiteheadCover.isSmoothlyContractible_def I U).mp hU
  have _ := finite_deRhamCohomology_point k
  exact Module.Finite.equiv (deRhamEquivPointOfHomotopy I p₀ hΦ h0 h1 k)

/-- On a smoothly contractible open subset `U` of a smooth manifold, `TauCeti.deRhamIntegration`
is a cochain quasi-isomorphism. -/
theorem quasiIso_deRhamIntegration_of_isSmoothlyContractible
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {U : Opens M} (hU : WhiteheadCover.IsSmoothlyContractible I U) :
    QuasiIso (TauCeti.deRhamIntegration I U) := by
  let Pt := EuclideanSpace ℝ (Fin 0)
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  obtain ⟨p₀, _, hΦ, h0, h1⟩ := (WhiteheadCover.isSmoothlyContractible_def I U).mp hU
  let g : Pt → U := fun _ ↦ p₀
  have hg : ContMDiff (𝓡 0) I ∞ g := contMDiff_const
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap, TauCeti.deRhamCohomology.homologyMap_deRhamIntegration]
  refine isIso_moduleCat_of_bijective _ ?_
  have hmap_bij : Function.Bijective (TauCeti.deRhamCohomology.map g hg k) := by
    rw [deRhamEquivPointOfHomotopy_symm_eq I p₀ hΦ h0 h1 k hg]
    exact (deRhamEquivPointOfHomotopy I p₀ hΦ h0 h1 k).symm.bijective
  have hint_pt : Function.Bijective (TauCeti.deRhamCohomology.integration (𝓡 0) Pt k) := by
    have hq := quasiIso_deRhamIntegration_point
    rw [quasiIso_iff] at hq
    have hpt_iso : IsIso (HomologicalComplex.homologyMap (TauCeti.deRhamIntegration (𝓡 0) Pt) k) :=
      (quasiIsoAt_iff_isIso_homologyMap _ k).mp (hq k)
    rw [TauCeti.deRhamCohomology.homologyMap_deRhamIntegration] at hpt_iso
    exact ((asIso (ModuleCat.ofHom
      (TauCeti.deRhamCohomology.integration (𝓡 0) Pt k))).toLinearEquiv).bijective
  have hsm_iso := isIso_smoothSingularMap_const_of_homotopy I p₀ hΦ h0 h1 hg k
  have hsm_bij : Function.Bijective (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplexMap g hg)) k).hom :=
    ((asIso (HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TauCeti.smoothSingularSubcomplexMap g hg)) k)).toLinearEquiv).bijective
  have hnat :
      (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap g hg)) k).hom.comp
        (TauCeti.deRhamCohomology.integration I U k) =
      (TauCeti.deRhamCohomology.integration (𝓡 0) Pt k).comp
        (TauCeti.deRhamCohomology.map g hg k) := by
    ext c
    exact (TauCeti.deRhamCohomology.integration_naturality (𝓡 0) Pt hg k c).symm
  have hcomp_bij : Function.Bijective
      ((HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap g hg)) k).hom.comp
        (TauCeti.deRhamCohomology.integration I U k)) := by
    rw [hnat]
    exact hint_pt.comp hmap_bij
  exact (Function.Bijective.of_comp_iff' hsm_bij _).mp hcomp_bij

end EmptyAndContractible

/-! ### 4. Mayer–Vietoris Cover Induction and Model Comparison -/

section ModelCase

private def GoodOpen
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (W : Opens M) : Prop :=
  (∀ k : ℕ, Module.Finite ℝ (TauCeti.deRhamCohomology I W k)) ∧
    QuasiIso (TauCeti.deRhamIntegration I W) ∧
    QuasiIso (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
      (TauCeti.smoothSingularSubcomplex I W).ι)

private lemma goodOpen_of_isEmpty
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (W : Opens M) [IsEmpty W] : GoodOpen I W :=
  ⟨finite_deRhamCohomology_of_isEmpty I W,
    quasiIso_deRhamIntegration_of_isEmpty I W,
    quasiIso_smoothSingular_ι_of_isEmpty I W⟩

private lemma goodOpen_of_isSmoothlyContractible
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (W : Opens M) (hW : WhiteheadCover.IsSmoothlyContractible I W) : GoodOpen I W :=
  ⟨finite_deRhamCohomology_of_isSmoothlyContractible I hW,
    quasiIso_deRhamIntegration_of_isSmoothlyContractible I hW,
    quasiIso_smoothSingular_ι_of_isSmoothlyContractible I hW⟩

private lemma goodOpen_sup
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {U V : Opens M} (hU : GoodOpen I U) (hV : GoodOpen I V) (hUV : GoodOpen I (U ⊓ V)) :
    GoodOpen I (U ⊔ V) :=
  ⟨SmoothSingular.finite_deRhamCohomology_sup I U V hU.1 hV.1 hUV.1,
    SmoothSingular.quasiIso_deRhamIntegration_sup I U V hU.2.1 hV.2.1 hUV.2.1,
    SmoothSingular.quasiIso_cochainComplexMap_smoothSingular_ι_sup I
      (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) U V hU.2.2 hV.2.2 hUV.2.2⟩

private lemma mem_opens_finset_sup {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → Opens α} {x : α} : x ∈ (s.sup f : Opens α) ↔ ∃ i ∈ s, x ∈ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sup_cons, ih]

private lemma mem_opens_list_foldr {ι α : Type*} [TopologicalSpace α] (l : List ι)
    (f : ι → Opens α) (x : α) :
    x ∈ ((l.map f).foldr (· ⊔ ·) ⊥ : Opens α) ↔ ∃ i ∈ l, x ∈ f i := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma goodOpen_acc_inf_foldr
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {N : ℕ} (U : Fin N → Opens M)
    (hgood : ∀ (S : Finset (Fin N)) (hS : S.Nonempty), GoodOpen I (S.inf' hS U)) :
    ∀ (l : List (Fin N)) (acc : Opens M),
      (acc = ⊤ ∨ ∃ (T : Finset (Fin N)) (hT : T.Nonempty), acc = T.inf' hT U) →
      GoodOpen I (acc ⊓ (l.map U).foldr (· ⊔ ·) ⊥) := by
  intro l
  induction l with
  | nil =>
    intro acc _
    have _ : IsEmpty (acc ⊓ (List.map U [] |>.foldr (· ⊔ ·) ⊥) : Opens M) :=
      ⟨fun x ↦ x.2.2⟩
    exact goodOpen_of_isEmpty I _
  | cons a l ih =>
    intro acc hacc
    let R : Opens M := (l.map U).foldr (· ⊔ ·) ⊥
    have heq_sup : acc ⊓ ((a :: l).map U).foldr (· ⊔ ·) ⊥ = (acc ⊓ U a) ⊔ (acc ⊓ R) :=
      inf_sup_left acc (U a) R
    rw [heq_sup]
    have hacc_Ua : ∃ (S' : Finset (Fin N)) (hS' : S'.Nonempty), acc ⊓ U a = S'.inf' hS' U := by
      rcases hacc with rfl | ⟨T, hT, rfl⟩
      · exact ⟨{a}, Finset.singleton_nonempty a, by simp⟩
      · refine ⟨insert a T, Finset.insert_nonempty a T, ?_⟩
        rw [Finset.inf'_insert hT, inf_comm]
    obtain ⟨S', hS', hS'_eq⟩ := hacc_Ua
    have h1 : GoodOpen I (acc ⊓ U a) := hS'_eq ▸ hgood S' hS'
    have h2 : GoodOpen I (acc ⊓ R) := ih acc hacc
    have h3 : GoodOpen I ((acc ⊓ U a) ⊓ (acc ⊓ R)) := by
      have hinter : (acc ⊓ U a) ⊓ (acc ⊓ R) = (acc ⊓ U a) ⊓ R := by
        ext x
        simp only [Opens.coe_inf, Set.mem_inter_iff]
        tauto
      rw [hinter]
      exact ih (acc ⊓ U a) (Or.inr ⟨S', hS', hS'_eq⟩)
    exact goodOpen_sup I h1 h2 h3

/-- **De Rham cohomology comparison theorem** for a compact Hausdorff boundaryless $C^\infty$
manifold `M : Type` modeled on `EuclideanSpace ℝ (Fin m)`. Both `TauCeti.deRhamCohomology (𝓡 m) M k`
and real singular homology $H_k(M; \mathbb{R})$ are finite-dimensional over `ℝ`, and
`deRhamCohomology (𝓡 m) M k` is `ℝ`-linearly isomorphic to the algebraic dual of
$H_k(M; \mathbb{R})$. -/
theorem deRham_comparison_model {m : ℕ}
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M] (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology (𝓡 m) M k) ∧
      Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) ∧
      Nonempty
        (TauCeti.deRhamCohomology (𝓡 m) M k ≃ₗ[ℝ]
          Module.Dual ℝ
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
              (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))) := by
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := 𝓡 m) (n := (⊤ : ℕ∞)) (B := M) (F := E) (E := fun x : M ↦ TangentSpace (𝓡 m) x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 m) x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ E (fun x : M ↦ TangentSpace (𝓡 m) x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : (𝓡 m).Boundaryless := inferInstance
  obtain ⟨N, U, hU_cov, hU_good⟩ := WhiteheadCover.exists_finite_whiteheadCover (𝓡 m) M
  have hgood_inter : ∀ (S : Finset (Fin N)) (hS : S.Nonempty), GoodOpen (𝓡 m) (S.inf' hS U) := by
    intro S hS
    rcases hU_good S hS with hEmp | hContr
    · have _ := hEmp
      exact goodOpen_of_isEmpty (𝓡 m) _
    · exact goodOpen_of_isSmoothlyContractible (𝓡 m) _ hContr
  have hfold_top : (⊤ : Opens M) ⊓ ((List.finRange N).map U).foldr (· ⊔ ·) ⊥ = ⊤ := by
    rw [top_inf_eq, ← hU_cov]
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_opens_list_foldr, mem_opens_finset_sup]
    simp
  have hgood_top : GoodOpen (𝓡 m) (⊤ : Opens M) := by
    rw [← hfold_top]
    exact goodOpen_acc_inf_foldr (𝓡 m) U hgood_inter (List.finRange N) ⊤ (Or.inl rfl)
  let Φ : (⊤ : Opens M) ≃ₘ⟮𝓡 m, 𝓡 m⟯ M := Diffeomorph.ofTop (I := 𝓡 m) (n := ∞) ⊤ rfl
  let edR : TauCeti.deRhamCohomology (𝓡 m) M k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology (𝓡 m) (⊤ : Opens M) k :=
    TauCeti.deRhamCohomology.equivOfDiffeomorph Φ k
  have hfin_dR : Module.Finite ℝ (TauCeti.deRhamCohomology (𝓡 m) M k) := by
    have _ := hgood_top.1 k
    exact Module.Finite.equiv edR.symm
  have hq_int_M : QuasiIso (TauCeti.deRhamIntegration (𝓡 m) M) := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let edRj := TauCeti.deRhamCohomology.equivOfDiffeomorph Φ j
    have hmap_bij : Function.Bijective
        (TauCeti.deRhamCohomology.map (I := 𝓡 m) (I' := 𝓡 m) Φ Φ.contMDiff j) := by
      have hfun : (TauCeti.deRhamCohomology.map (I := 𝓡 m) (I' := 𝓡 m) Φ Φ.contMDiff j :
          TauCeti.deRhamCohomology (𝓡 m) M j →
            TauCeti.deRhamCohomology (𝓡 m) ↥(⊤ : Opens M) j) = edRj := by
        funext c
        exact (TauCeti.deRhamCohomology.equivOfDiffeomorph_apply Φ j c).symm
      rw [hfun]
      exact edRj.bijective
    have hmap_iso : IsIso (HomologicalComplex.homologyMap
        (TauCeti.deRhamComplex.map (I := 𝓡 m) (I' := 𝓡 m) Φ Φ.contMDiff) j) := by
      rw [TauCeti.deRhamComplex.homologyMap_map]
      exact isIso_moduleCat_of_bijective _ hmap_bij
    have hsm_iso : IsIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap (I := 𝓡 m) (J := 𝓡 m) Φ Φ.contMDiff)) j) := by
      let H₁ : ↥(⊤ : Opens M) × Icc (0 : ℝ) 1 → ↥(⊤ : Opens M) := fun z ↦ z.1
      let H₂ : M × Icc (0 : ℝ) 1 → M := fun z ↦ z.1
      exact SmoothSingular.isIso_smoothSingularCohomologyMap_of_homotopyEquiv R₀ ℝ R₀
        Φ.contMDiff Φ.symm.contMDiff
        H₁ contMDiff_fst (fun x ↦ (Φ.symm_apply_apply x).symm) (fun _ ↦ rfl)
        H₂ contMDiff_fst (fun y ↦ (Φ.apply_symm_apply y).symm) (fun _ ↦ rfl) j
    have htop_iso : IsIso (HomologicalComplex.homologyMap
        (TauCeti.deRhamIntegration (𝓡 m) ↥(⊤ : Opens M)) j) := by
      have hq := hgood_top.2.1
      rw [quasiIso_iff] at hq
      exact (quasiIsoAt_iff_isIso_homologyMap _ j).mp (hq j)
    have hnat :
        TauCeti.deRhamComplex.map Φ Φ.contMDiff ≫
          TauCeti.deRhamIntegration (𝓡 m) ↥(⊤ : Opens M) =
        TauCeti.deRhamIntegration (𝓡 m) M ≫
          SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff) :=
      TauCeti.deRhamIntegration_naturality (𝓡 m) ↥(⊤ : Opens M) Φ.contMDiff
    have _ : IsIso (HomologicalComplex.homologyMap (TauCeti.deRhamIntegration (𝓡 m) M) j ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff)) j) := by
      rw [← HomologicalComplex.homologyMap_comp, ← hnat, HomologicalComplex.homologyMap_comp]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right
      (HomologicalComplex.homologyMap (TauCeti.deRhamIntegration (𝓡 m) M) j)
      (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff)) j)
  have hq_ι_M : QuasiIso (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
      (TauCeti.smoothSingularSubcomplex (𝓡 m) M).ι) := by
    rw [quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hsm_iso : IsIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap (I := 𝓡 m) (J := 𝓡 m) Φ Φ.contMDiff)) j) := by
      let H₁ : ↥(⊤ : Opens M) × Icc (0 : ℝ) 1 → ↥(⊤ : Opens M) := fun z ↦ z.1
      let H₂ : M × Icc (0 : ℝ) 1 → M := fun z ↦ z.1
      exact SmoothSingular.isIso_smoothSingularCohomologyMap_of_homotopyEquiv R₀ ℝ R₀
        Φ.contMDiff Φ.symm.contMDiff
        H₁ contMDiff_fst (fun x ↦ (Φ.symm_apply_apply x).symm) (fun _ ↦ rfl)
        H₂ contMDiff_fst (fun y ↦ (Φ.apply_symm_apply y).symm) (fun _ ↦ rfl) j
    have htop_iso : IsIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex (𝓡 m) ↥(⊤ : Opens M)).ι) j) := by
      have hq := hgood_top.2.2
      rw [quasiIso_iff] at hq
      exact (quasiIsoAt_iff_isIso_homologyMap _ j).mp (hq j)
    let hΦ_iso : TopCat.of ↥(⊤ : Opens M) ≅ TopCat.of M :=
      TopCat.isoOfHomeo Φ.toHomeomorph
    have hsing_iso : IsIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
        hΦ_iso.hom j) :=
      ⟨⟨TopCat.singularCohomologyMap hΦ_iso.inv j,
        by rw [← TopCat.singularCohomologyMap_comp, hΦ_iso.inv_hom_id,
          TopCat.singularCohomologyMap_id],
        by rw [← TopCat.singularCohomologyMap_comp, hΦ_iso.hom_inv_id,
          TopCat.singularCohomologyMap_id]⟩⟩
    have hnat :
        SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TopCat.toSSet.map hΦ_iso.hom) ≫
          SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplex (𝓡 m) ↥(⊤ : Opens M)).ι =
        SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplex (𝓡 m) M).ι ≫
          SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff) := by
      rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
        TauCeti.smoothSingularSubcomplexMap_ι Φ.contMDiff]
      rfl
    have _ : IsIso (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex (𝓡 m) M).ι) j ≫
        HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
            (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff)) j) := by
      rw [← HomologicalComplex.homologyMap_comp, ← hnat, HomologicalComplex.homologyMap_comp]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right
      (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplex (𝓡 m) M).ι) j)
      (HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
          (TauCeti.smoothSingularSubcomplexMap Φ Φ.contMDiff)) j)
  let e_int : TauCeti.deRhamCohomology (𝓡 m) M k ≃ₗ[ℝ]
      ((((TauCeti.smoothSingularSubcomplex (𝓡 m) M : SSet).chainComplex R₀
        ).linearYonedaObj ℝ R₀).homology k) :=
    LinearEquiv.ofBijective (TauCeti.deRhamCohomology.integration (𝓡 m) M k)
      (by
        have hbij := bijective_homologyMap_of_quasiIso _ hq_int_M k
        simpa [TauCeti.deRhamCohomology.homologyMap_deRhamIntegration] using hbij)
  let e_ι : (TopCat.of M).singularCohomology R₀ ℝ R₀ k ≃ₗ[ℝ]
      ((((TauCeti.smoothSingularSubcomplex (𝓡 m) M : SSet).chainComplex R₀
        ).linearYonedaObj ℝ R₀).homology k) :=
    LinearEquiv.ofBijective _ (bijective_homologyMap_of_quasiIso _ hq_ι_M k)
  let e_kr : (TopCat.of M).singularCohomology R₀ ℝ R₀ k ≃ₗ[ℝ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
        (TopCat.of M) ⟶ R₀) :=
    (TopCat.of M).singularKroneckerEquivOfProjectiveHomology R₀ R₀ k
  let e_hom : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
        (TopCat.of M) ⟶ R₀) ≃ₗ[ℝ]
      Module.Dual ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) :=
    ModuleCat.homLinearEquiv
  let e_total : TauCeti.deRhamCohomology (𝓡 m) M k ≃ₗ[ℝ]
      Module.Dual ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) :=
    (e_int.trans e_ι.symm).trans (e_kr.trans e_hom)
  have hfin_dual : Module.Finite ℝ
      (Module.Dual ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M))) :=
    Module.Finite.equiv e_total
  have hfin_hom : Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
        (TopCat.of M)) :=
    (Module.finite_dual_iff ℝ).mp hfin_dual
  exact ⟨hfin_dR, hfin_hom, ⟨e_total⟩⟩

end ModelCase

/-! ### 5. General De Rham Comparison Theorem -/

section GeneralCase

private lemma exists_shrink_euclideanModel
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M₀),
      IsManifold (𝓡 (Module.finrank ℝ E)) ∞ M₀ ∧ CompactSpace M₀ ∧ T2Space M₀ ∧
        Nonempty (M ≃ₘ⟮I, 𝓡 (Module.finrank ℝ E)⟯ M₀) := by
  let m := Module.finrank ℝ E
  let F₀ := EuclideanSpace ℝ (Fin m)
  have hchart_ex : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ Nonempty (U ≃ₘ⟮I, 𝓡 m⟯ F₀) := fun x ↦ by
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      TauCeti.exists_opens_diffeomorph_euclideanSpace (I := I) (n := (⊤ : ℕ∞))
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    exact ⟨U, hxU, ⟨e⟩⟩
  let U : M → Opens M := fun x ↦ (hchart_ex x).choose
  have hxU : ∀ x : M, x ∈ U x := fun x ↦ (hchart_ex x).choose_spec.1
  let ψ : ∀ x : M, U x ≃ₘ⟮I, 𝓡 m⟯ F₀ := fun x ↦ (hchart_ex x).choose_spec.2.some
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, (U x : Set M) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (U x : Set M))
    (fun x ↦ (U x).isOpen) hcover
  have hsmall : Small.{0} M := by
    have hsurj : Function.Surjective
        (fun p : (x : s) × F₀ ↦ ((ψ p.1.1).symm p.2 : M)) := fun y ↦ by
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact ⟨⟨⟨x, hxs⟩, ψ x ⟨y, hyx⟩⟩,
        congrArg Subtype.val ((ψ x).symm_apply_apply ⟨y, hyx⟩)⟩
    exact small_of_surjective hsurj
  let _ : Small.{0} M := hsmall
  let M₀ : Type := Shrink.{0} M
  let eqM : M ≃ M₀ := equivShrink M
  let tM₀ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let hHomeo : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun := continuous_induced_rng.mpr (by
        have hcomp : eqM.symm ∘ eqM.toFun = id := funext eqM.symm_apply_apply
        rw [hcomp]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  let hCM₀ : CompactSpace M₀ := hHomeo.compactSpace
  let hTM₀ : T2Space M₀ := hHomeo.symm.isClosedEmbedding.t2Space
  let c : M → OpenPartialHomeomorph M₀ F₀ := fun x ↦
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    let emb : OpenPartialHomeomorph (U x) M :=
      (U x).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    (hHomeo.symm.toOpenPartialHomeomorph.trans emb.symm).trans
      (ψ x).toHomeomorph.toOpenPartialHomeomorph
  have hc_src (x : M) : (c x).source = hHomeo.symm ⁻¹' (U x : Set M) := by
    ext y
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_tgt (x : M) : (c x).target = Set.univ := by
    ext z
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_apply (x : M) (y : M₀) (hy : hHomeo.symm y ∈ U x) :
      c x y = ψ x ⟨hHomeo.symm y, hy⟩ := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp only [c, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      Diffeomorph.coe_toHomeomorph]
    congr 1
    apply Subtype.ext
    have hmem : hHomeo.symm y ∈ Set.range (Subtype.val : U x → M) :=
      ⟨(⟨hHomeo.symm y, hy⟩ : U x), rfl⟩
    simpa using IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (Subtype.val : U x → M) (U x).isOpen.isOpenEmbedding_subtypeVal hmem
  have hc_symm_apply (x : M) (z : F₀) :
      (c x).symm z = hHomeo ((ψ x).symm z : M) := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
  let cM₀ : ChartedSpace F₀ M₀ :=
    { atlas := Set.range c
      chartAt := fun y ↦ c (hHomeo.symm y)
      mem_chart_source := fun y ↦ by rw [hc_src]; exact hxU (hHomeo.symm y)
      chart_mem_atlas := fun y ↦ ⟨hHomeo.symm y, rfl⟩ }
  have htrans_smooth (x₁ x₂ : M) :
      ContDiffOn ℝ ∞ ((c x₁).symm.trans (c x₂)) ((c x₁).symm.trans (c x₂)).source := by
    intro z hz
    have hopen : IsOpen ((c x₁).symm.trans (c x₂)).source :=
      ((c x₁).symm.trans (c x₂)).open_source
    let V : Opens F₀ := ⟨((c x₁).symm.trans (c x₂)).source, hopen⟩
    have hsrc_mem : ∀ w ∈ V, ((ψ x₁).symm w : M) ∈ U x₂ := fun w hw ↦ by
      change w ∈ ((c x₁).symm.trans (c x₂)).source at hw
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hc_tgt,
        Set.univ_inter, Set.mem_preimage, hc_symm_apply, hc_src, Set.mem_preimage,
        hHomeo.symm_apply_apply] at hw
      exact hw
    have h1 : ContMDiffAt (𝓡 m) I ∞ (fun w : F₀ ↦ ((ψ x₁).symm w : M)) z :=
      (contMDiff_subtype_val.comp (ψ x₁).symm.contMDiff) z
    let fLift : V → U x₂ := fun w ↦ ⟨((ψ x₁).symm w.1 : M), hsrc_mem w.1 w.2⟩
    have hlift : ContMDiffAt (𝓡 m) I ∞ fLift (⟨z, hz⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff (U x₂) fLift (⟨z, hz⟩ : V)).mp
        ((contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)).mpr h1)
    have hcomp : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : V ↦ ψ x₂ (fLift w)) (⟨z, hz⟩ : V) :=
      (ψ x₂).contMDiff.contMDiffAt.comp (⟨z, hz⟩ : V) hlift
    have hsub_eq : (fun w : V ↦ c x₂ ((c x₁).symm w.1)) =
        (fun w : V ↦ ψ x₂ (fLift w)) := by
      funext w
      rw [hc_symm_apply, hc_apply x₂ _ (by simpa using hsrc_mem w.1 w.2)]
      simp [fLift]
    have hcont_at : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : F₀ ↦ c x₂ ((c x₁).symm w)) z :=
      contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) |>.mp (hsub_eq ▸ hcomp)
    exact (contMDiffAt_iff_contDiffAt.mp hcont_at).contDiffWithinAt
  have hIM₀ : IsManifold (𝓡 m) ∞ M₀ :=
    { compatible := by
        rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
        simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
          Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
        exact ⟨htrans_smooth x₁ x₂, htrans_smooth x₂ x₁⟩ }
  have hΦ_smooth : ContMDiff I (𝓡 m) ∞ hHomeo := by
    intro x
    have hchart : ContMDiffAt I (𝓡 m) ∞ (c x ∘ hHomeo) x := by
      have hψ_at : ContMDiffAt I (𝓡 m) ∞ (ψ x) ⟨x, hxU x⟩ := (ψ x).contMDiff _
      have hsub_eq : (fun p : U x ↦ (c x ∘ hHomeo) p.1) = ψ x := by
        funext p
        simp only [Function.comp_apply, hc_apply x (hHomeo p.1) (by simp)]
        congr 1
        exact Subtype.ext (hHomeo.symm_apply_apply p.1)
      exact contMDiffAt_subtype_iff (U := U x) (x := ⟨x, hxU x⟩) |>.mp (hsub_eq ▸ hψ_at)
    have hch_eq : chartAt F₀ (hHomeo x) = c x := by
      change c (hHomeo.symm (hHomeo x)) = c x
      rw [hHomeo.symm_apply_apply]
    exact (contMDiffAt_iff_target (x := x)).mpr
      ⟨hHomeo.continuous.continuousAt, by
        have heq : (extChartAt (𝓡 m) (hHomeo x) ∘ hHomeo) = c x ∘ hHomeo := by
          funext y; simp [extChartAt, hch_eq]
        rw [heq]; exact hchart⟩
  have hΦ_symm_smooth : ContMDiff (𝓡 m) I ∞ hHomeo.symm := by
    intro y
    set x := hHomeo.symm y
    have hmem : y ∈ (c x).source := by rw [hc_src]; exact hxU x
    have h1 : ContMDiffAt (𝓡 m) I ∞ (hHomeo.symm ∘ (c x).symm) (c x y) := by
      have heq : hHomeo.symm ∘ (c x).symm = fun z : F₀ ↦ ((ψ x).symm z : M) := by
        funext z; simp [hc_symm_apply]
      rw [heq]
      exact (contMDiff_subtype_val.comp (ψ x).symm.contMDiff) _
    have h2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (c x) y :=
      (contMDiffOn_chart (I := 𝓡 m) (x := y)).contMDiffAt ((c x).open_source.mem_nhds hmem)
    exact (h1.comp y h2).congr_of_eventuallyEq (by
      filter_upwards [(c x).open_source.mem_nhds hmem] with w hw
      simp only [Function.comp_apply, (c x).left_inv hw])
  let Φ_diff : M ≃ₘ⟮I, 𝓡 m⟯ M₀ :=
    { toEquiv := hHomeo.toEquiv
      contMDiff_toFun := hΦ_smooth
      contMDiff_invFun := hΦ_symm_smooth }
  exact ⟨M₀, tM₀, cM₀, hIM₀, hCM₀, hTM₀, ⟨Φ_diff⟩⟩

/-- De Rham cohomology of a compact Hausdorff boundaryless $C^\infty$ manifold modeled on a
finite-dimensional real normed space is finite-dimensional over `ℝ` in every degree, in any
universe. -/
theorem finite_deRhamCohomology_of_compact
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology I M k) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact finite_deRhamCohomology_of_isEmpty I M k
  · obtain ⟨M₀, _, _, _, _, _, ⟨Φ_diff⟩⟩ := exists_shrink_euclideanModel I M
    have _ : Module.Finite ℝ (TauCeti.deRhamCohomology (𝓡 (Module.finrank ℝ E)) M₀ k) :=
      (deRham_comparison_model (m := Module.finrank ℝ E) M₀ k).1
    exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph Φ_diff k)

/-- **De Rham cohomology comparison theorem** (G. de Rham 1931, *J. Math. Pures Appl.* 10,
115–200; F. W. Warner 1983, *Foundations of Differentiable Manifolds and Lie Groups*, Theorem 4.17).

On a compact Hausdorff boundaryless $C^\infty$ manifold `M` modeled on a finite-dimensional real
normed space `E`, in every degree `k : ℕ` both the de Rham cohomology `deRhamCohomology I M k` and
the real singular homology $H_k(M; \mathbb{R})$ are finite-dimensional over $\mathbb{R}$, and
`deRhamCohomology I M k` is $\mathbb{R}$-linearly isomorphic to the algebraic dual of
$H_k(M; \mathbb{R})$. -/
theorem deRham_comparison
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology I M k) ∧
      Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) ∧
      Nonempty
        (TauCeti.deRhamCohomology I M k ≃ₗ[ℝ]
          Module.Dual ℝ
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
              (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))) := by
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  rcases isEmpty_or_nonempty M with _ | _
  · have hfin_dR := finite_deRhamCohomology_of_isEmpty I M k
    have _ : (TopCat.toSSet.obj (TopCat.of M)).HasDimensionLT 0 :=
      hasDimensionLT_toSSet_of_isEmpty M
    have hz_hom : Limits.IsZero
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) k).map_isZero
        ((TopCat.toSSet.obj (TopCat.of M)).isZero_chainComplex R₀)
    have _ := subsingleton_of_isZero_moduleCat hz_hom
    have _ : Finite
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) := Finite.of_subsingleton
    have hfin_hom : Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) := Module.Finite.of_finite
    have _ := subsingleton_deRhamCohomology_of_isEmpty I M k
    let e : TauCeti.deRhamCohomology I M k ≃ₗ[ℝ]
        Module.Dual ℝ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
            (TopCat.of M)) :=
      LinearEquiv.ofBijective 0 (bijective_of_subsingleton_linearMap 0)
    exact ⟨hfin_dR, hfin_hom, ⟨e⟩⟩
  · obtain ⟨M₀, _, _, _, _, _, ⟨Φ_diff⟩⟩ := exists_shrink_euclideanModel I M
    let m := Module.finrank ℝ E
    obtain ⟨hfin_dR₀, hfin_hom₀, ⟨e₀⟩⟩ := deRham_comparison_model (m := m) M₀ k
    let edR : TauCeti.deRhamCohomology I M k ≃ₗ[ℝ] TauCeti.deRhamCohomology (𝓡 m) M₀ k :=
      TauCeti.deRhamCohomology.equivOfDiffeomorph Φ_diff.symm k
    let eH :
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) ≃ₗ[ℝ]
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M₀)) :=
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).mapIso
        (TopCat.isoOfHomeo Φ_diff.toHomeomorph)).toLinearEquiv
    have hfin_dR : Module.Finite ℝ (TauCeti.deRhamCohomology I M k) :=
      Module.Finite.equiv edR.symm
    have hfin_hom : Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
          (TopCat.of M)) :=
      Module.Finite.equiv eH.symm
    let e_dual :
        Module.Dual ℝ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
            (TopCat.of M₀)) ≃ₗ[ℝ]
        Module.Dual ℝ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj R₀).obj
            (TopCat.of M)) :=
      eH.dualMap
    exact ⟨hfin_dR, hfin_hom, ⟨(edR.trans e₀).trans e_dual⟩⟩

end GeneralCase

end DeRhamComparison
