/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.HyperboloidManifold
public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus
public import PaperLib.Geometry.PseudoRiemannian.ConformalRescale
public import PaperLib.Geometry.PseudoRiemannian.HypersurfaceConstraints.Basic
public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Geometry.PseudoRiemannian.BilinearDivergence
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformal Transformation of Hypersurface Curvature and Minkowski Constraints

Conformal transformation laws under `g ↦ φ² g` for smooth codimension-one pseudo-Riemannian
hypersurfaces (normal projections, unit normals, vector-valued and scalar second fundamental forms,
shape operator, unnormalized scalar mean curvature, traceless second fundamental form, and total
umbilicality), together with concrete 4-dimensional Minkowski hypersurface constraint realizations
(`ℍ³`, `𝕊₁³`, and conformally rescaled flat slices), formalized under standard Lean axioms.

## Main definitions

- `PaperLib.PseudoRiemannian.lorentzProductMetric`: flat Minkowski metric `-dt² + ⟪dx, dy⟫` on
  `ℝ × E`.
- `PaperLib.PseudoRiemannian.hyperboloidEmbedding`: smooth embedding `ℍ³ ↪ ℝ × ℝ³`.
- `PaperLib.PseudoRiemannian.deSitterWarpedMetric`: warped-product Lorentzian metric
  `-dt² + cosh² t g_{S²}` on `ℝ × S²`.
- `PaperLib.PseudoRiemannian.deSitterEmbedding`: isometric timelike embedding `ℝ × S² → ℝ × ℝ³`.
- `PaperLib.PseudoRiemannian.euclideanModelMetric`: flat Euclidean metric on a real inner product
  space.
- `PaperLib.PseudoRiemannian.flatSliceEmbedding`: totally geodesic spacelike slice `x ↦ (0, x)`.

## Main results

- `PaperLib.PseudoRiemannian.conformal_immersion_normal_splitting`: preservation of isometric
  immersions, normal spaces, tangential/normal projections, and rescaled unit normals under
  `g ↦ φ² g`.
- `PaperLib.PseudoRiemannian.secondFundForm_rescaleSq`,
  `PaperLib.PseudoRiemannian.scalarSecondFundForm_rescaleSq`,
  `PaperLib.PseudoRiemannian.submanifoldShapeOp_rescaleSq`,
  `PaperLib.PseudoRiemannian.scalarMeanCurvature_rescaleSq`,
  `PaperLib.PseudoRiemannian.scalarMeanCurvature_rescaleSq_log`,
  `PaperLib.PseudoRiemannian.tracelessSecondFundForm_rescaleSq`,
  `PaperLib.PseudoRiemannian.frobeniusNormSq_tracelessSecondFundForm_rescaleSq`,
  `PaperLib.PseudoRiemannian.meanCurvature_rescaleSq`,
  `PaperLib.PseudoRiemannian.isTotallyUmbilicalAt_rescaleSq_iff`,
  `PaperLib.PseudoRiemannian.isTotallyUmbilical_rescaleSq_iff`:
  conformal transformation laws and conformal invariance of total umbilicality.
- `PaperLib.PseudoRiemannian.hyperboloid3_minkowski_constraints`,
  `PaperLib.PseudoRiemannian.deSitter3_minkowski_constraints`,
  `PaperLib.PseudoRiemannian.conformal_flatSlice_minkowski_constraints`:
  concrete spacelike, timelike, and conformal Minkowski hypersurface constraint realizations.

## References

- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 10 and Appendix D.
- B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.PseudoRiemannian

open TauCeti.Manifold

/-! ### 1. Conformal Rescaling of Hypersurface Immersions and Extrinsic Curvature -/

section ConformalTransformation

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (f : C^∞⟮I, M; J, N⟯)
  {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ) ∞ φ) (hφ₀ : ∀ y, φ y ≠ 0)

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
/-- Conformal rescaling `(gM, gN) ↦ ((φ ∘ f)² gM, φ² gN)` preserves pseudo-Riemannian isometric
immersions. -/
theorem isPseudoIsometricImmersion_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f) :
    IsPseudoIsometricImmersion (gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun x ↦ hφ₀ (f x))
      (gN.rescaleSq φ hφ hφ₀) f := by
  rw [isPseudoIsometricImmersion_iff]
  intro x u v
  simp only [ContMDiffNondegenerateMetric.rescaleSq_apply, Function.comp_apply,
    (isPseudoIsometricImmersion_iff gM gN f).mp hf x u v]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- Conformal rescaling preserves the normal space at every point `x : M`. -/
theorem isNormalAt_rescaleSq_iff (x : M) (w : TangentSpace J (f x)) :
    IsNormalAt (gN.rescaleSq φ hφ hφ₀) f x w ↔ IsNormalAt gN f x w := by
  simp only [isNormalAt_iff, ContMDiffNondegenerateMetric.rescaleSq_apply, mul_eq_zero,
    pow_ne_zero 2 (hφ₀ (f x)), false_or]

omit [FiniteDimensional ℝ EN] in
/-- Conformal rescaling preserves the tangential pullback `tanPull`. -/
theorem tanPull_rescaleSq (x : M) (w : TangentSpace J (f x)) :
    tanPull (gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun x ↦ hφ₀ (f x))
        (gN.rescaleSq φ hφ hφ₀) f x w =
      tanPull gM gN f x w := by
  rw [tanPull_eq_iff]
  intro v
  simp only [ContMDiffNondegenerateMetric.rescaleSq_apply, Function.comp_apply, gM_tanPull]

omit [FiniteDimensional ℝ EN] in
/-- Conformal rescaling preserves the tangential projection `tanProj`. -/
theorem tanProj_rescaleSq (x : M) (w : TangentSpace J (f x)) :
    tanProj (gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun x ↦ hφ₀ (f x))
        (gN.rescaleSq φ hφ hφ₀) f x w =
      tanProj gM gN f x w := by
  rw [tanProj_def, tanProj_def, tanPull_rescaleSq]

omit [FiniteDimensional ℝ EN] in
/-- Conformal rescaling preserves the normal projection `norProj`. -/
theorem norProj_rescaleSq (x : M) (w : TangentSpace J (f x)) :
    norProj (gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun x ↦ hφ₀ (f x))
        (gN.rescaleSq φ hφ hφ₀) f x w =
      norProj gM gN f x w := by
  rw [norProj_def, norProj_def, tanProj_rescaleSq]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
/-- Rescaling a unit normal `ν` by `φ(f x)⁻¹` yields a `φ² gN`-unit normal of the same norm
sign. -/
theorem conformal_unit_normal (x : M) {ν : TangentSpace J (f x)} {ε : ℝ}
    (hν : IsNormalAt gN f x ν) (hgν : gN (f x) ν ν = ε) :
    let ν' : TangentSpace J (f x) := (φ (f x))⁻¹ • ν
    IsNormalAt (gN.rescaleSq φ hφ hφ₀) f x ν' ∧
      (gN.rescaleSq φ hφ hφ₀) (f x) ν' ν' = ε := by
  intro ν'
  refine ⟨(isNormalAt_rescaleSq_iff gN f hφ hφ₀ x ν').mpr (isNormalAt_smul gN f _ hν), ?_⟩
  simp only [ν', ContMDiffNondegenerateMetric.rescaleSq_apply, map_smul, smul_apply, smul_eq_mul,
    hgν]
  have hne : φ (f x) ≠ 0 := hφ₀ (f x)
  field_simp

omit [FiniteDimensional ℝ EN] in
/-- **Conformally rescaled immersion and normal space** (combined summary): `φ² gN` and
`(φ ∘ f)² gM` preserve signatures, isometric immersions, normal spaces, `tanPull`/`tanProj`/
`norProj`, and rescaled unit normals. -/
theorem conformal_immersion_normal_splitting (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) (y : N) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    gN'.signature y = gN.signature y ∧
      gM'.signature x = gM.signature x ∧
      IsPseudoIsometricImmersion gM' gN' f ∧
      (∀ w, IsNormalAt gN' f x w ↔ IsNormalAt gN f x w) ∧
      (∀ w, tanPull gM' gN' f x w = tanPull gM gN f x w) ∧
      (∀ w, tanProj gM' gN' f x w = tanProj gM gN f x w) ∧
      (∀ w, norProj gM' gN' f x w = norProj gM gN f x w) :=
  ⟨gN.signature_rescaleSq hφ hφ₀ y,
   gM.signature_rescaleSq (hφ.comp f.contMDiff) (fun z ↦ hφ₀ (f z)) x,
   isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf,
   isNormalAt_rescaleSq_iff gN f hφ hφ₀ x,
   tanPull_rescaleSq gM gN f hφ hφ₀ x,
   tanProj_rescaleSq gM gN f hφ hφ₀ x,
   norProj_rescaleSq gM gN f hφ hφ₀ x⟩

private theorem lorentzGrad_eq_grad (y : N) :
    TauCeti.Manifold.lorentzGrad gN φ y = _root_.PseudoRiemannian.grad gN φ y :=
  (_root_.PseudoRiemannian.eq_grad_iff gN φ y _).2 fun v ↦ apply_lorentzGrad_apply gN φ y v

/-- **Conformal transformation of the vector-valued second fundamental form** under `g ↦ φ² g`:
`σ̂_x(u, v) = σ_x(u, v) - φ(f x)⁻¹ g_M(x)(u, v) • nor_x(grad_{g_N} φ (f x))`. -/
theorem secondFundForm_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) (u v : TangentSpace I x) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    secondFundForm gN'.leviCivitaConnection gM' gN' f x u v =
      secondFundForm gN.leviCivitaConnection gM gN f x u v -
        ((φ (f x))⁻¹ * gM x u v) •
          norProj gM gN f x (_root_.PseudoRiemannian.grad gN φ (f x)) := by
  intro gN' gM'
  let A := gN.conformalConnectionTensor φ
  let covAdd := gN.leviCivitaConnection.addOneForm A
  let V : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y :=
    pushforwardVec f (FiberBundle.extend EM v)
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, EN))
      (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (V y)) x :=
    mdifferentiableAt_pushforwardVec f (mdifferentiableAt_extend I EM v)
  have hcomp : ∀ (σ : Π z : N, TangentSpace J z), MDiffAt (T% σ) (f x) →
      (gN'.leviCivitaConnection.pullback I f) (fun y ↦ σ (f y)) x =
        (covAdd σ (f x)).comp (mfderiv I J f x) := fun σ hσ ↦ by
    ext w
    rw [CovariantDerivative.pullback_comp_apply gN'.leviCivitaConnection f
      (f.contMDiff.mdifferentiable (by simp) x) hσ w]
    exact gN'.isLeviCivitaConnection_leviCivitaConnection.uniqueness
      (gN.isLeviCivitaConnection_rescaleSq_addOneForm hφ hφ₀) hσ (mfderiv I J f x w)
  have huniq : gN'.leviCivitaConnection.pullback I f V x u = covAdd.pullback I f V x u :=
    congrArg (fun L ↦ L u) (CovariantDerivative.eq_pullback_of_comp_eq covAdd f
      (f.contMDiff.mdifferentiable (by simp) x) hcomp hV)
  have hsub := pullback_addOneForm_sub gN.leviCivitaConnection f A hV u
  let pb' : TangentSpace J (f x) := gN'.leviCivitaConnection.pullback I f V x u
  let pb : TangentSpace J (f x) := gN.leviCivitaConnection.pullback I f V x u
  let covpb : TangentSpace J (f x) := covAdd.pullback I f V x u
  have hVx : V x = mfderiv I J f x v := by
    dsimp [V]
    rw [pushforwardVec_apply, FiberBundle.extend_apply_self]
  have hpb : pb' = pb + A (f x) (mfderiv I J f x v) (mfderiv I J f x u) := by
    have hu : pb' = covpb := huniq
    have hs : covpb - pb = A (f x) (mfderiv I J f x v) (mfderiv I J f x u) := by
      change (covAdd.pullback I f V x u : ((f : M → N) *ᵖ (TangentSpace J)) x) -
          gN.leviCivitaConnection.pullback I f V x u = _
      rw [← hVx]
      exact hsub
    rw [hu, ← hs]
    abel
  have hnor_pb : norProj gM' gN' f x pb' = norProj gM gN f x pb' :=
    norProj_rescaleSq gM gN f hφ hφ₀ x pb'
  rw [secondFundForm_def]
  change norProj gM' gN' f x pb' = _
  rw [hnor_pb, hpb, norProj_add, secondFundForm_def]
  have hA : norProj gM gN f x (A (f x) (mfderiv I J f x v) (mfderiv I J f x u)) =
      -(((φ (f x))⁻¹ * gM x u v) •
        norProj gM gN f x (_root_.PseudoRiemannian.grad gN φ (f x))) := by
    simp only [A, ContMDiffNondegenerateMetric.conformalConnectionTensor_apply, norProj_smul,
      norProj_sub, norProj_add, norProj_mfderiv hf, smul_zero, add_zero, zero_sub,
      lorentzGrad_eq_grad, (isPseudoIsometricImmersion_iff gM gN f).mp hf x v u,
      gM.apply_comm x v u]
    rw [smul_neg, smul_smul]
  rw [hA, sub_eq_add_neg]

/-- **Conformal transformation of the scalar second fundamental form**: relative to the rescaled
unit normal `ν̂ = φ(f x)⁻¹ ν`,
`K̂_{ν̂}(x)(u, v) = φ(f x) * K_ν(x)(u, v) + dφ_{f x}(ν) * g_M(x)(u, v)`. -/
theorem scalarSecondFundForm_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) {ν : TangentSpace J (f x)} (hν : IsNormalAt gN f x ν)
    (u v : TangentSpace I x) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    scalarSecondFundForm gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν) u v =
      φ (f x) * scalarSecondFundForm gN.leviCivitaConnection gM gN f hf x ν u v +
        mvfderiv J φ (f x) ν * gM x u v := by
  intro gN' gM' hf'
  have hnor_grad :
      gN (f x) (norProj gM gN f x (_root_.PseudoRiemannian.grad gN φ (f x))) ν =
        mvfderiv J φ (f x) ν := by
    rw [norProj_def, tanProj_def, map_sub, sub_apply]
    have htan : gN (f x) (mfderiv I J f x (tanPull gM gN f x
        (_root_.PseudoRiemannian.grad gN φ (f x)))) ν = 0 := by
      rw [gN.apply_comm]
      exact (isNormalAt_iff gN f x ν).mp hν _
    rw [htan, sub_zero, _root_.PseudoRiemannian.apply_grad_apply]
  dsimp only [gN', gM']
  rw [scalarSecondFundForm_apply, gN.rescaleSq_apply, map_smul, smul_eq_mul,
    secondFundForm_rescaleSq gM gN f hφ hφ₀ hf x u v, map_sub, sub_apply, map_smul, smul_apply,
    smul_eq_mul, hnor_grad, scalarSecondFundForm_apply]
  have hne : φ (f x) ≠ 0 := hφ₀ (f x)
  field_simp
  ring

/-- **Conformal transformation of the shape operator**:
`Â_{ν̂}(x)(u) = φ(f x)⁻¹ • A_ν(x)(u) - φ(f x)⁻² dφ_{f x}(ν) • u`. -/
theorem submanifoldShapeOp_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) {ν : TangentSpace J (f x)} (hν : IsNormalAt gN f x ν) (u : TangentSpace I x) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    TauCeti.Manifold.submanifoldShapeOp gN'.leviCivitaConnection gM' gN' f hf' x
        ((φ (f x))⁻¹ • ν) u =
      (φ (f x))⁻¹ • TauCeti.Manifold.submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x ν u -
        ((φ (f x) ^ 2)⁻¹ * mvfderiv J φ (f x) ν) • u := by
  intro gN' gM' hf'
  rw [submanifoldShapeOp_eq_iff]
  intro w
  have hsff := scalarSecondFundForm_rescaleSq gM gN f hφ hφ₀ hf x hν u w
  dsimp only [gN', gM', hf'] at hsff ⊢
  simp only [scalarSecondFundForm_apply] at hsff
  have hLHS : gN.rescaleSq φ hφ hφ₀ (f x)
      (secondFundForm (gN.rescaleSq φ hφ hφ₀).leviCivitaConnection
        (gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z))
        (gN.rescaleSq φ hφ hφ₀) f x u w) ((φ (f x))⁻¹ • ν) =
      -(φ (f x) * scalarSecondFundForm gN.leviCivitaConnection gM gN f hf x ν u w +
        mvfderiv J φ (f x) ν * gM x u w) := by
    simp only [scalarSecondFundForm_apply]
    linarith [hsff]
  rw [hLHS, scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp]
  simp only [gM.rescaleSq_apply, Function.comp_apply, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul]
  have hne : φ (f x) ≠ 0 := hφ₀ (f x)
  field_simp
  ring

/-- **Conformal transformation of the scalar mean curvature**:
`Ĥ_{ν̂}(x) = φ(f x)⁻¹ H_ν(x) + m φ(f x)⁻² dφ_{f x}(ν)`. -/
theorem scalarMeanCurvature_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (x : M) {ν : TangentSpace J (f x)} (hν : IsNormalAt gN f x ν) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    scalarMeanCurvature gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν) =
      (φ (f x))⁻¹ * scalarMeanCurvature gN.leviCivitaConnection gM gN f hf x ν +
        (Module.finrank ℝ EM : ℝ) * (φ (f x) ^ 2)⁻¹ * mvfderiv J φ (f x) ν := by
  intro gN' gM' hf'
  let A' : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := TauCeti.Manifold.submanifoldShapeOp gN'.leviCivitaConnection gM' gN' f hf' x
        ((φ (f x))⁻¹ • ν)
      map_add' := submanifoldShapeOp_add_right _ _ _ _ hf' x _
      map_smul' := fun c u ↦ submanifoldShapeOp_smul_right _ _ _ _ hf' x c _ u }
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := TauCeti.Manifold.submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x ν
      map_add' := submanifoldShapeOp_add_right _ _ _ _ hf x ν
      map_smul' := fun c u ↦ submanifoldShapeOp_smul_right _ _ _ _ hf x c ν u }
  have hA : A' = (φ (f x))⁻¹ • A - ((φ (f x) ^ 2)⁻¹ * mvfderiv J φ (f x) ν) • LinearMap.id := by
    ext u
    exact submanifoldShapeOp_rescaleSq gM gN f hφ hφ₀ hf x hν u
  have htr : -(LinearMap.trace ℝ (TangentSpace I x) A) =
      scalarMeanCurvature gN.leviCivitaConnection gM gN f hf x ν :=
    (scalarMeanCurvature_eq_neg_trace_submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x
      ν).symm
  rw [scalarMeanCurvature_eq_neg_trace_submanifoldShapeOp gN'.leviCivitaConnection gM' gN' f hf' x
      ((φ (f x))⁻¹ • ν)]
  change -(LinearMap.trace ℝ (TangentSpace I x) A') = _
  rw [hA, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, LinearMap.trace_id,
    show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ EM from rfl]
  linear_combination htr * (φ (f x))⁻¹

/-- **Logarithmic form of the conformal mean curvature transformation** when `φ > 0` everywhere on
`N`: `Ĥ_{ν̂}(x) = φ(f x)⁻¹ * (H_ν(x) + m * d(log φ)_{f x}(ν))`. -/
theorem scalarMeanCurvature_rescaleSq_log (hf : IsPseudoIsometricImmersion gM gN f)
    (hφ_pos : ∀ y, 0 < φ y) (x : M) {ν : TangentSpace J (f x)} (hν : IsNormalAt gN f x ν) :
    let hφ₀' : ∀ y, φ y ≠ 0 := fun y ↦ (hφ_pos y).ne'
    let gN' := gN.rescaleSq φ hφ hφ₀'
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀' (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀' hf
    scalarMeanCurvature gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν) =
      (φ (f x))⁻¹ * (scalarMeanCurvature gN.leviCivitaConnection gM gN f hf x ν +
        (Module.finrank ℝ EM : ℝ) * mvfderiv J (fun y ↦ Real.log (φ y)) (f x) ν) := by
  intro hφ₀' gN' gM' hf'
  have hlog : mvfderiv J (fun y ↦ Real.log (φ y)) (f x) ν =
      (φ (f x))⁻¹ * mvfderiv J φ (f x) ν := by
    have hcomp := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp ((hφ (f x)).mdifferentiableAt (by simp))
        (Real.differentiableAt_log (hφ₀' (f x))))
      ν
    simpa only [Function.comp_def, Real.deriv_log, smul_apply, smul_eq_mul] using hcomp
  rw [scalarMeanCurvature_rescaleSq gM gN f hφ hφ₀' hf x hν, hlog]
  ring

/-- **Conformal covariance of the traceless second fundamental form** for `m ≥ 1`:
`K̂°_{ν̂}(x) = φ(f x) • K°_ν(x)`. -/
theorem tracelessSecondFundForm_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (hm : 0 < Module.finrank ℝ EM) (x : M) {ν : TangentSpace J (f x)}
    (hν : IsNormalAt gN f x ν) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    tracelessSecondFundForm gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν) =
      φ (f x) • tracelessSecondFundForm gN.leviCivitaConnection gM gN f hf x ν := by
  intro gN' gM' hf'
  ext u v
  dsimp only [gN', gM', hf']
  rw [tracelessSecondFundForm_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    tracelessSecondFundForm_apply, scalarSecondFundForm_rescaleSq gM gN f hφ hφ₀ hf x hν,
    scalarMeanCurvature_rescaleSq gM gN f hφ hφ₀ hf x hν, gM.rescaleSq_apply,
    Function.comp_apply, show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ EM from rfl]
  have hm' : (Module.finrank ℝ EM : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hne : φ (f x) ≠ 0 := hφ₀ (f x)
  field_simp
  ring

private theorem dualBasis_rescaleSq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g g' : _root_.LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate) (hnd' : g'.Nondegenerate)
    {c : ℝ} (hc : c ≠ 0) (hg' : ∀ u v, g' u v = c ^ 2 * g u v)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (i : ι) :
    g'.dualBasis hnd' b i = (c ^ 2)⁻¹ • g.dualBasis hnd b i := by
  have hfn : (g'.dualBasis hnd' b : ι → V) = fun j ↦ (c ^ 2)⁻¹ • g.dualBasis hnd b j := by
    refine (g'.dualBasis_eq_iff hnd' b _).2 fun j k ↦ ?_
    rw [hg', map_smul, LinearMap.smul_apply, smul_eq_mul, (g.dualBasis_eq_iff hnd b _).1 rfl j k]
    by_cases hjk : j = k <;> simp [hjk, hc]
  exact congrFun hfn i

/-- **Conformal scaling of the squared Frobenius norm of the traceless second fundamental form** for
`m ≥ 1`: `|K̂°_{ν̂}(x)|_{ĝ_M}² = φ(f x)⁻² |K°_ν(x)|_{g_M}²`. -/
theorem frobeniusNormSq_tracelessSecondFundForm_rescaleSq
    (hf : IsPseudoIsometricImmersion gM gN f) (hm : 0 < Module.finrank ℝ EM) (x : M)
    {ν : TangentSpace J (f x)} (hν : IsNormalAt gN f x ν) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM' x).toBilinForm (gM'.nondegenerate x)
        (tracelessSecondFundForm gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν)) =
      (φ (f x) ^ 2)⁻¹ *
        PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM x).toBilinForm (gM.nondegenerate x)
          (tracelessSecondFundForm gN.leviCivitaConnection gM gN f hf x ν) := by
  intro gN' gM' hf'
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hd' : ∀ i, (gM' x).toBilinForm.dualBasis (gM'.nondegenerate x) b i =
      (φ (f x) ^ 2)⁻¹ • (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b i := fun i ↦
    dualBasis_rescaleSq (gM.nondegenerate x) (gM'.nondegenerate x) (hφ₀ (f x))
      (fun u v ↦ gM.rescaleSq_apply (φ ∘ f) (hφ.comp f.contMDiff) (fun z ↦ hφ₀ (f z)) x u v)
      b i
  rw [frobeniusNormSq_eq_sum_dualBasis (gM'.symm x) (gM'.nondegenerate x) _ b,
    frobeniusNormSq_eq_sum_dualBasis (gM.symm x) (gM.nondegenerate x) _ b,
    tracelessSecondFundForm_rescaleSq gM gN f hφ hφ₀ hf hm x hν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hd', LinearMap.smul_apply, map_smul, smul_eq_mul]
  have hne : φ (f x) ≠ 0 := hφ₀ (f x)
  field_simp

/-- **Conformal transformation of the mean curvature vector** (`m ≥ 1`):
`Ĥ_x = φ(f x)⁻² (H_x - φ(f x)⁻¹ nor_x(grad_{g_N} φ (f x)))`. -/
theorem meanCurvature_rescaleSq (hf : IsPseudoIsometricImmersion gM gN f)
    (hm : 0 < Module.finrank ℝ EM) (x : M) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    TauCeti.Manifold.meanCurvature gN'.leviCivitaConnection gM' gN' f hf' x =
      (φ (f x) ^ 2)⁻¹ •
        (TauCeti.Manifold.meanCurvature gN.leviCivitaConnection gM gN f hf x -
          (φ (f x))⁻¹ • norProj gM gN f x (_root_.PseudoRiemannian.grad gN φ (f x))) := by
  intro gN' gM' hf'
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (gM x).toBilinForm.dualBasis (gM.nondegenerate x) b
  let d' := (gM' x).toBilinForm.dualBasis (gM'.nondegenerate x) b
  have hd' : ∀ i, d' i = (φ (f x) ^ 2)⁻¹ • d i := fun i ↦
    dualBasis_rescaleSq (gM.nondegenerate x) (gM'.nondegenerate x) (hφ₀ (f x))
      (fun u v ↦ gM.rescaleSq_apply (φ ∘ f) (hφ.comp f.contMDiff) (fun z ↦ hφ₀ (f z)) x u v)
      b i
  have hdb (i : Fin (Module.finrank ℝ (TangentSpace I x))) : gM x (d i) (b i) = 1 := by
    have h := ((gM x).toBilinForm.dualBasis_eq_iff (gM.nondegenerate x) b d).1 rfl i i
    simpa only [ContinuousLinearMap.toBilinForm_apply, ↓reduceIte] using h
  let W : TangentSpace J (f x) := norProj gM gN f x (_root_.PseudoRiemannian.grad gN φ (f x))
  have hsum :
      ∑ i, secondFundForm gN'.leviCivitaConnection gM' gN' f x (d' i) (b i) =
        (φ (f x) ^ 2)⁻¹ •
          ((∑ i, secondFundForm gN.leviCivitaConnection gM gN f x (d i) (b i)) -
            (Module.finrank ℝ EM : ℝ) • ((φ (f x))⁻¹ • W)) := by
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        secondFundForm gN'.leviCivitaConnection gM' gN' f x (d' i) (b i) =
          (φ (f x) ^ 2)⁻¹ •
            (secondFundForm gN.leviCivitaConnection gM gN f x (d i) (b i) -
              (φ (f x))⁻¹ • W) := by
      rw [hd' i, secondFundForm_smul_left,
        secondFundForm_rescaleSq gM gN f hφ hφ₀ hf x (d i) (b i), hdb i, mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ EM : ℝ) := rfl
    rw [hdim]
  rw [meanCurvature_def, _root_.LinearMap.BilinForm.metricContract_eq_sum_dualBasis _
      (gM'.nondegenerate x) _ b,
    meanCurvature_def, _root_.LinearMap.BilinForm.metricContract_eq_sum_dualBasis _
      (gM.nondegenerate x) _ b]
  simp only [secondFundFormBilin_apply] at hsum ⊢
  rw [hsum, smul_comm, smul_sub, smul_smul]
  have hm' : (Module.finrank ℝ EM : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [one_div, inv_mul_cancel₀ hm', one_smul]

/-- **Pointwise conformal invariance of umbilicality** (`m ≥ 0`): at `x : M`,
`σ_x(u, v) = g_M(x)(u, v) • H_x` for all `u, v` if and only if
`σ̂_x(u, v) = ĝ_M(x)(u, v) • Ĥ_x` for all `u, v`. -/
theorem isTotallyUmbilicalAt_rescaleSq_iff
    (hf : IsPseudoIsometricImmersion gM gN f) (x : M) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    (∀ u v : TangentSpace I x,
        secondFundForm gN.leviCivitaConnection gM gN f x u v =
          gM x u v • meanCurvature gN.leviCivitaConnection gM gN f hf x) ↔
      (∀ u v : TangentSpace I x,
        secondFundForm gN'.leviCivitaConnection gM' gN' f x u v =
          gM' x u v • meanCurvature gN'.leviCivitaConnection gM' gN' f hf' x) := by
  intro gN' gM' hf'
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ EM) with hm0 | hm_pos
  · have hsub : Subsingleton EM := Module.finrank_zero_iff.mp hm0
    have htriv : ∀ (gM₁ : ContMDiffNondegenerateMetric (I := I) (M := M))
        (gN₁ : ContMDiffNondegenerateMetric (I := J) (M := N))
        (hf₁ : IsPseudoIsometricImmersion gM₁ gN₁ f),
        ∀ u v : TangentSpace I x,
          secondFundForm gN₁.leviCivitaConnection gM₁ gN₁ f x u v =
            gM₁ x u v • meanCurvature gN₁.leviCivitaConnection gM₁ gN₁ f hf₁ x := by
      intro gM₁ gN₁ _ u v
      have hu0 : u = 0 := @Subsingleton.elim (TangentSpace I x) hsub u 0
      have hv0 : v = 0 := @Subsingleton.elim (TangentSpace I x) hsub v 0
      have h00 : secondFundForm gN₁.leviCivitaConnection gM₁ gN₁ f x 0 0 = 0 := by
        rw [← zero_smul ℝ (0 : TangentSpace I x), secondFundForm_smul_left, zero_smul]
      simp [hu0, hv0, h00]
    exact ⟨fun _ ↦ htriv gM' gN' hf', fun _ ↦ htriv gM gN hf⟩
  · have heq (u v : TangentSpace I x) :
        secondFundForm gN'.leviCivitaConnection gM' gN' f x u v -
            gM' x u v • meanCurvature gN'.leviCivitaConnection gM' gN' f hf' x =
          secondFundForm gN.leviCivitaConnection gM gN f x u v -
            gM x u v • meanCurvature gN.leviCivitaConnection gM gN f hf x := by
      rw [secondFundForm_rescaleSq gM gN f hφ hφ₀ hf x u v,
        meanCurvature_rescaleSq gM gN f hφ hφ₀ hf hm_pos x]
      have hne : φ (f x) ≠ 0 := hφ₀ (f x)
      have hgM' : gM' x u v = φ (f x) ^ 2 * gM x u v :=
        gM.rescaleSq_apply (φ ∘ f) (hφ.comp f.contMDiff) (fun z ↦ hφ₀ (f z)) x u v
      have hmul : φ (f x) ^ 2 * gM x u v * (φ (f x) ^ 2)⁻¹ = gM x u v := by field_simp
      rw [hgM', smul_smul, smul_sub, smul_smul, hmul, mul_comm (gM x u v) (φ (f x))⁻¹]
      abel
    refine forall₂_congr fun u v ↦ ?_
    rw [← sub_eq_zero (a := secondFundForm gN.leviCivitaConnection gM gN f x u v),
      ← sub_eq_zero (a := secondFundForm gN'.leviCivitaConnection gM' gN' f x u v), heq u v]

/-- **Conformal invariance of total umbilicality** (`m ≥ 0`): `f : (M, g_M) → (N, g_N)` is
totally umbilical if and only if `f : (M, ĝ_M) → (N, ĝ_N)` is totally umbilical. -/
theorem isTotallyUmbilical_rescaleSq_iff
    (hf : IsPseudoIsometricImmersion gM gN f) :
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun z ↦ hφ₀ (f z)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    IsTotallyUmbilical gN.leviCivitaConnection gM gN f hf ↔
      IsTotallyUmbilical gN'.leviCivitaConnection gM' gN' f hf' := by
  intro gN' gM' hf'
  rw [isTotallyUmbilical_iff, isTotallyUmbilical_iff]
  exact forall_congr' fun x ↦ isTotallyUmbilicalAt_rescaleSq_iff gM gN f hφ hφ₀ hf x

end ConformalTransformation

/-! ### 2. Concrete Spacelike, Timelike, and Conformal Minkowski Constraints -/

section MinkowskiConstraints

section ConstModelFlat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem contMDiff_constBilinSection (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) x B) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := F) (V := TangentSpace 𝓘(ℝ, F))
    (F₂ := F →L[ℝ] ℝ) (W := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ)
    (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
  ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := B u
  change ((trivializationAt (F →L[ℝ] ℝ)
      (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

omit [FiniteDimensional ℝ F] in
private theorem mdiffAt_vectorSpace_iff {V : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F} :
    MDiffAt (T% V) x ↔ DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) x :=
  TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt

omit [FiniteDimensional ℝ F] in
private theorem flatModelCovariantDerivative_mlieBracket
    {X Y : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F} :
    tangentSpaceCastModel 𝓘(ℝ, F) x (VectorField.mlieBracket 𝓘(ℝ, F) X Y x) =
      fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (Y y)) x
          (tangentSpaceCastModel 𝓘(ℝ, F) x (X x)) -
        fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (X y)) x
          (tangentSpaceCastModel 𝓘(ℝ, F) x (Y x)) := by
  rw [VectorField.mlieBracket_eq_lieBracket]
  dsimp only [VectorField.lieBracket]
  rfl

/-- Flat covariant derivative `(V, x) ↦ fderiv ℝ V x` on a normed vector space `F`. -/
private def flatModelCovariantDerivative :
    CovariantDerivative 𝓘(ℝ, F) F (TangentSpace 𝓘(ℝ, F) : F → Type _) where
  toFun V x :=
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) x).comp
        (tangentSpaceCastModel 𝓘(ℝ, F) x).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ ↦ by
        ext u
        simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearEquiv.coe_coe]
        have hf1 := mdiffAt_vectorSpace_iff.mp hσ
        have hf2 := mdiffAt_vectorSpace_iff.mp hσ'
        have hsum :
            (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y ((σ + σ') y)) =
              (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (σ y)) +
                fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (σ' y) := by
          funext y; simp [Pi.add_apply]
        change (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
            (fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y ((σ + σ') y)) x
              (tangentSpaceCastModel 𝓘(ℝ, F) x u)) = _
        rw [hsum, fderiv_add hf1 hf2, add_apply, map_add]
      leibniz := fun {σ g x} hσ hg _ ↦ by
        have hσd := mdiffAt_vectorSpace_iff.mp hσ
        have hgd : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
        ext u
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe]
        have hsm :
            (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y ((g • σ) y)) =
              g • fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (σ y) := by
          funext y; simp
        change (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
            (fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y ((g • σ) y)) x
              (tangentSpaceCastModel 𝓘(ℝ, F) x u)) = _
        rw [hsm, fderiv_smul hgd hσd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply, mvfderiv_eq_fderiv,
          ContinuousLinearMap.comp_apply]
        rfl }

private theorem isLeviCivita_flatModelCovariantDerivative
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F))
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ x u v, g x u v =
      B (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v)) :
    g.IsLeviCivitaConnection (flatModelCovariantDerivative (F := F)) := by
  refine ⟨?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro y Y₁ Z₁ hY₁ hZ₁ w
    let Y' : F → F := fun z ↦ tangentSpaceCastModel 𝓘(ℝ, F) z (Y₁ z)
    let Z' : F → F := fun z ↦ tangentSpaceCastModel 𝓘(ℝ, F) z (Z₁ z)
    have hfY : DifferentiableAt ℝ Y' y := mdiffAt_vectorSpace_iff.mp hY₁
    have hfZ : DifferentiableAt ℝ Z' y := mdiffAt_vectorSpace_iff.mp hZ₁
    have hd := (B.isBoundedBilinearMap.hasFDerivAt (p := (Y' y, Z' y))).comp y
      (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
    have hfun : (fun z ↦ g z (Y₁ z) (Z₁ z)) = (fun q : F × F ↦ B q.fst q.snd) ∘
        fun z ↦ (Y' z, Z' z) := funext fun z ↦ hg z (Y₁ z) (Z₁ z)
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    rw [hg y, hg y]
    change B (Y' y) (fderiv ℝ Z' y (tangentSpaceCastModel 𝓘(ℝ, F) y w)) +
        B (fderiv ℝ Y' y (tangentSpaceCastModel 𝓘(ℝ, F) y w)) (Z' y) =
      B (fderiv ℝ Y' y (tangentSpaceCastModel 𝓘(ℝ, F) y w)) (Z' y) +
        B (Y' y) (fderiv ℝ Z' y (tangentSpaceCastModel 𝓘(ℝ, F) y w))
    rw [add_comm]
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    apply (tangentSpaceCastModel 𝓘(ℝ, F) x).injective
    rw [map_sub, flatModelCovariantDerivative_mlieBracket]
    rfl

private theorem leviCivitaConnection_eq_flatModel_apply
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F))
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ x u v, g x u v =
      B (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v))
    {Y : Π x : F, TangentSpace 𝓘(ℝ, F) x} {x : F} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    g.leviCivitaConnection Y x v =
      (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
        (fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (Y y)) x
          (tangentSpaceCastModel 𝓘(ℝ, F) x v)) :=
  g.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivita_flatModelCovariantDerivative g B hg) hY v

private theorem curvatureTensor_eq_zero_of_const_metric
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F))
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ x u v, g x u v =
      B (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v)) (x : F) :
    g.leviCivitaConnection.curvatureTensor x = 0 := by
  let X (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm a
  have hX (a : F) : CMDiff ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hX₀ (v : TangentSpace 𝓘(ℝ, F) x) : X (tangentSpaceCastModel 𝓘(ℝ, F) x v) x = v :=
    (tangentSpaceCastModel 𝓘(ℝ, F) x).symm_apply_apply v
  have hpar (a : F) : g.leviCivitaConnection (X a) = 0 := by
    funext y
    ext w
    rw [leviCivitaConnection_eq_flatModel_apply g B hg ((hX a y).mdifferentiableAt (by simp)) w]
    have hconst : (fun z : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) z (X a z)) = fun _ ↦ a :=
      funext fun z ↦ (tangentSpaceCastModel 𝓘(ℝ, F) z).apply_symm_apply a
    rw [hconst, fderiv_const_apply]
    simp
  have h0 : (fun y : F ↦ (0 : TangentSpace 𝓘(ℝ, F) y)) = X 0 := by
    funext y; simp [X]
  ext u v w
  rw [← hX₀ u, ← hX₀ v, ← hX₀ w,
    g.leviCivitaConnection.curvatureTensor_apply x (hX _) (hX _) (hX _),
    CovariantDerivative.curvatureOperator_apply]
  simp only [hpar, Pi.zero_apply, zero_apply]
  rw [h0, hpar]
  simp

private theorem pullback_flatModel_comp_eq_fderiv {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F))
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hg : ∀ x u v, g x u v =
      B (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v))
    (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) {νN : F → F} (hνN : ContDiff ℝ ∞ νN)
    (x : M) (u : TangentSpace I x) :
    ((g.leviCivitaConnection.pullback I f)
        (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm (νN (f y))) x u :
        TangentSpace 𝓘(ℝ, F) (f x)) =
      (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (fderiv ℝ νN (f x) (mvfderiv I f x u)) := by
  let σ : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (νN y)
  have hσ : CMDiff ∞ (T% σ) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 hνN
  have hσx := (hσ (f x)).mdifferentiableAt (by simp)
  have hcomp := CovariantDerivative.pullback_comp_apply g.leviCivitaConnection f
    (f.contMDiff.mdifferentiable (by simp) x) hσx u
  have hfun : (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (σ y)) = νN :=
    funext fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).apply_symm_apply (νN y)
  change ((g.leviCivitaConnection.pullback I f) (fun y ↦ σ (f y)) x u :
      TangentSpace 𝓘(ℝ, F) (f x)) = _
  rw [hcomp, leviCivitaConnection_eq_flatModel_apply g B hg hσx, hfun]
  rfl

omit [FiniteDimensional ℝ F] in
private theorem mdifferentiableAt_pullback_flat {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    (f : C^∞⟮I, M; 𝓘(ℝ, F), F⟯) {νN : F → F} (hνN : ContDiff ℝ ∞ νN) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (f : M → F) *ᵖ (TangentSpace 𝓘(ℝ, F))) y
        ((tangentSpaceCastModel 𝓘(ℝ, F) (f y)).symm (νN (f y)))) x := by
  let σ : Π y : F, TangentSpace 𝓘(ℝ, F) y :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (νN y)
  have hσ : CMDiff ∞ (T% σ) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 hνN
  have hcomp : MDifferentiableAt I (𝓘(ℝ, F).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := TangentSpace 𝓘(ℝ, F)) (f y) (σ (f y))) x :=
    ((hσ (f x)).mdifferentiableAt (by simp)).comp x (f.contMDiff.mdifferentiable (by simp) x)
  let s : Π y : M, ((f : M → F) *ᵖ (TangentSpace 𝓘(ℝ, F))) y := fun y ↦ σ (f y)
  change MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x
  rw [mdifferentiableAt_section]
  exact ((mdifferentiableAt_totalSpace (IB := 𝓘(ℝ, F)) (F := F) (E := TangentSpace 𝓘(ℝ, F))
    (fun y ↦ TotalSpace.mk' F (E := TangentSpace 𝓘(ℝ, F)) (f y) (σ (f y)))).mp hcomp).2

end ConstModelFlat

private theorem lorentzForm_isSymm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (TauCeti.lorentzForm (E := E)).toBilinForm.IsSymm :=
  ⟨fun u v ↦ TauCeti.lorentzForm_comm u v⟩

private theorem lorentzForm_nondegenerate (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    (TauCeti.lorentzForm (E := E)).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : ℝ × E,
      (∀ v : ℝ × E, (TauCeti.lorentzForm (E := E)).toBilinForm u v = 0) → u = 0 := by
    intro ⟨t, x⟩ hu
    have ht : t = 0 := by
      have h1 := hu (1, 0)
      rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.lorentzForm_apply] at h1
      simpa using h1
    have hx : x = 0 := by
      have h2 := hu (0, x)
      rw [ContinuousLinearMap.toBilinForm_apply, TauCeti.lorentzForm_apply] at h2
      change ⟪x, x⟫_ℝ - t * 0 = 0 at h2
      rw [mul_zero, sub_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h2
      exact h2
    exact Prod.ext ht hx
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(lorentzForm_isSymm E).eq]; exact hv u⟩

/-- The flat Minkowski metric `g_N((t₁, x₁), (t₂, x₂)) = -t₁ t₂ + ⟪x₁, x₂⟫` on `ℝ × E` for a
real inner product space `E`. -/
def lorentzProductMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) where
  toContMDiffSection := ⟨fun _ ↦ TauCeti.lorentzForm, contMDiff_constBilinSection _⟩
  symm _ := lorentzForm_isSymm E
  nondegenerate _ := lorentzForm_nondegenerate E

@[simp, grind =]
theorem lorentzProductMetric_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) y) :
    lorentzProductMetric E y u v =
      TauCeti.lorentzForm (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) y u)
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) y v) := by
  rfl

/-- `lorentzProductMetric E` is flat: its Riemann, Ricci, scalar, and Einstein tensors vanish. -/
theorem lorentzProductMetric_flat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (y : ℝ × E) :
    (lorentzProductMetric E).leviCivitaConnection.curvatureTensor y = 0 ∧
      (lorentzProductMetric E).leviCivitaConnection.ricciTensor y = 0 ∧
      (lorentzProductMetric E).scalarCurvature (lorentzProductMetric E).leviCivitaConnection y =
        0 ∧
      PaperLib.PseudoRiemannian.einsteinTensor (lorentzProductMetric E)
        (lorentzProductMetric E).leviCivitaConnection y = 0 := by
  have hg : ∀ (z : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) z),
      lorentzProductMetric E z u v = TauCeti.lorentzForm
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) z v) :=
    lorentzProductMetric_apply E
  have hR := curvatureTensor_eq_zero_of_const_metric (lorentzProductMetric E)
    TauCeti.lorentzForm hg y
  have hRic := CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ y hR
  have hScal := (lorentzProductMetric E).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ y hR
  refine ⟨hR, hRic, hScal, ?_⟩
  ext u v
  rw [PaperLib.PseudoRiemannian.einsteinTensor_apply, hRic, hScal, zero_div, zero_mul, sub_zero]

/-- `lorentzProductMetric (EuclideanSpace ℝ (Fin 3))` has Lorentzian signature `(3, 1)`. -/
theorem signature_lorentzProductMetric3 (y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (lorentzProductMetric (EuclideanSpace ℝ (Fin 3))).signature y = (3, 1) := by
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := (-Qsq).prod (Qsq.prod (Qsq.prod Qsq))
  let φ : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (v.fst, v.snd 0, v.snd 1, v.snd 2)
      invFun := fun p ↦ match p with
        | (t, x₀, x₁, x₂) => (t, (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x₀, x₁, x₂])
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp)
      right_inv := fun ⟨_, _, _, _⟩ ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let e : ((lorentzProductMetric (EuclideanSpace ℝ (Fin 3)))
      y).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv :=
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : ℝ × EuclideanSpace ℝ (Fin 3) :=
          tangentSpaceCastModel 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) y v
        change -(w.fst * w.fst) +
            (w.snd 0 * w.snd 0 + (w.snd 1 * w.snd 1 + w.snd 2 * w.snd 2)) =
          lorentzProductMetric (EuclideanSpace ℝ (Fin 3)) y v v
        rw [lorentzProductMetric_apply, TauCeti.lorentzForm_apply, PiLp.inner_apply,
          Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial]
        ring }
  have hpd1 : Qsq.PosDef := fun _ hr ↦ mul_self_pos.mpr hr
  have hneg1 : _root_.sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : _root_.sigPos Qsq = 1 := by
    have hnd1 : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      _root_.sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      _root_.sigNeg_neg, hpos1, hneg1]

private theorem metricTrace_eq_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g x).toBilinForm =
      (Module.finrank ℝ E : ℝ) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [(g x).toBilinForm.metricTrace_eq_sum_dualBasis (g.nondegenerate x) _ b]
  have hdb (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (g x).toBilinForm (d i) (b i) = 1 := by
    have h := ((g x).toBilinForm.dualBasis_eq_iff (g.nondegenerate x) b d).1 rfl i i
    simpa only [↓reduceIte] using h
  rw [Finset.sum_congr rfl fun i _ ↦ hdb i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  rfl

private theorem frobeniusNormSq_metric_eq_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    PaperLib.LinearMap.BilinForm.frobeniusNormSq (g x).toBilinForm (g.nondegenerate x)
        (g x).toBilinForm = (Module.finrank ℝ E : ℝ) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [frobeniusNormSq_eq_sum_dualBasis (g.symm x) (g.nondegenerate x) _ b]
  have hdb (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      (g x).toBilinForm (d i) (b j) = if i = j then 1 else 0 := by
    have h := ((g x).toBilinForm.dualBasis_eq_iff (g.nondegenerate x) b d).1 rfl i j
    simpa only [eq_comm] using h
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ j, (g x).toBilinForm (b i) (d j) * (g x).toBilinForm (d i) (b j) = 1 := by
    have hinner (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
        (g x).toBilinForm (b i) (d j) * (g x).toBilinForm (d i) (b j) =
          if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ContinuousLinearMap.toBilinForm_apply]
        have hii := hdb i i
        simp only [↓reduceIte, ContinuousLinearMap.toBilinForm_apply] at hii
        rw [g.apply_comm, hii, mul_one]
      · have hij0 := hdb i j
        simp only [hij, ↓reduceIte] at hij0 ⊢
        rw [hij0, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  rfl

private theorem divBilin_const_smul_metric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) (x : M) (v : TangentSpace I x) :
    g.divBilin g.leviCivitaConnection (fun y ↦ c • g y) x v = 0 := by
  have hc : MDiffAt (fun _ : M ↦ c) x := mdifferentiableAt_const
  rw [_root_.PseudoRiemannian.divBilin_smul_metric
      (g.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible hc v,
    mvfderiv_const, zero_apply]

private theorem submanifoldShapeOp_lorentz_const {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ × E), ℝ × E⟯)
    (hf : IsPseudoIsometricImmersion gM (lorentzProductMetric E) f)
    (hcodim : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ EM + 1)
    {νN : ℝ × E → ℝ × E} (hνN : ContDiff ℝ ∞ νN) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hnor : ∀ y, IsNormalAt (lorentzProductMetric E) f y
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f y)).symm (νN (f y))))
    (hunit : ∀ y, lorentzProductMetric E (f y)
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f y)).symm (νN (f y)))
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f y)).symm (νN (f y))) = ε)
    (p : M) (u v : TangentSpace I p)
    (hderiv : tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f p) (mfderiv I 𝓘(ℝ, ℝ × E) f p (-v)) =
      fderiv ℝ νN (f p) (mvfderiv I f p u)) :
    TauCeti.Manifold.submanifoldShapeOp (lorentzProductMetric E).leviCivitaConnection gM
        (lorentzProductMetric E) f hf p
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f p)).symm (νN (f p))) u = v := by
  let gN := lorentzProductMetric E
  let ν : Π y : M, TangentSpace 𝓘(ℝ, ℝ × E) (f y) :=
    fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f y)).symm (νN (f y))
  have hν_diff := mdifferentiableAt_pullback_flat f hνN p
  have hnor' : IsNormalSection gN f ν := (isNormalSection_iff gN f ν).mpr hnor
  have hW := pullback_normal_eq_neg_submanifoldShapeOp_add_normalConn
    gN.leviCivitaConnection gM gN f
    (gN.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible hf (V := ν) hnor'
    hν_diff u
  have hnc := normalConn_unit_normal_eq_zero gM gN gN.leviCivitaConnection f hf hcodim
    (gN.isLeviCivitaConnection_leviCivitaConnection).isMetricCompatible isOpen_univ
    (Set.mem_univ p) hε hν_diff (fun y _ ↦ hnor y) (fun y _ ↦ hunit y) u
  have hpb := pullback_flatModel_comp_eq_fderiv gN TauCeti.lorentzForm
    (lorentzProductMetric_apply E) f hνN p u
  have hpb' : ((gN.leviCivitaConnection.pullback I f) ν p u : TangentSpace 𝓘(ℝ, ℝ × E) (f p)) =
      mfderiv I 𝓘(ℝ, ℝ × E) f p (-v) := by
    change ((gN.leviCivitaConnection.pullback I f)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (f y)).symm (νN (f y))) p u :
        TangentSpace 𝓘(ℝ, ℝ × E) (f p)) = _
    rw [hpb, ← hderiv, ContinuousLinearEquiv.symm_apply_apply]
  rw [hpb', hnc, add_zero, map_neg] at hW
  exact hf.injective_mfderiv p (neg_inj.mp hW.symm)

/-- Canonical smooth embedding of the hyperboloid `ℍ³` into `ℝ × ℝ³`. -/
def hyperboloidEmbedding :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin 3));
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)), ℝ × EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨HyperbolicGeometry.HyperboloidManifold.val, HyperbolicGeometry.HyperboloidManifold.contMDiff_val⟩

/-- `hyperboloidEmbedding` is a pseudo-Riemannian isometric immersion
`(ℍ³, g_{ℍ³}) ↪ (ℝ^{1,3}, g_N)`. -/
theorem isPseudoIsometricImmersion_hyperboloidEmbedding :
    let E3 := EuclideanSpace ℝ (Fin 3)
    IsPseudoIsometricImmersion
      (HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric E3).toNondegenerateMetric
      (lorentzProductMetric E3) hyperboloidEmbedding := by
  rw [isPseudoIsometricImmersion_iff]
  intro p u v
  rw [lorentzProductMetric_apply]
  have hval : (hyperboloidEmbedding :
      HyperbolicGeometry.HyperboloidManifold (EuclideanSpace ℝ (Fin 3)) →
        ℝ × EuclideanSpace ℝ (Fin 3)) = HyperbolicGeometry.HyperboloidManifold.val := rfl
  change TauCeti.lorentzForm
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) hyperboloidEmbedding p u)
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) hyperboloidEmbedding p v) =
    (HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric
      (EuclideanSpace ℝ (Fin 3))).toNondegenerateMetric p u v
  rw [hval, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric_inner]

/-- **Hyperboloid constraint realization (`ℍ³ ↪ ℝ^{1,3}`, `ε = -1`)**: with future-directed
timelike unit normal `ν(p) = p` (`g_N(ν, ν) = -1`), `f : ℍ³ ↪ ℝ^{1,3}` realizes the Hamiltonian
and momentum constraints with `K_ν = g_M`, `H_ν = 3`, `|K_ν|² = 3`, `Scal_{g_M} = -6`, and
`div_{g_M}(K_ν - H_ν g_M) = 0`. -/
theorem hyperboloid3_minkowski_constraints :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let M := HyperbolicGeometry.HyperboloidManifold E3
    let gM : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E3)) (M := M) :=
      (HyperbolicGeometry.HyperboloidManifold.hyperboloidMetric E3).toNondegenerateMetric
    let gN := lorentzProductMetric E3
    let f := hyperboloidEmbedding
    let hf := isPseudoIsometricImmersion_hyperboloidEmbedding
    let ν : Π p : M, TangentSpace 𝓘(ℝ, ℝ × E3) (f p) :=
      fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E3) (f p)).symm (f p)
    (∀ p, IsNormalAt gN f p (ν p) ∧ gN (f p) (ν p) (ν p) = -1) ∧
      (∀ p, scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p) =
        (gM p).toBilinForm) ∧
      (∀ p, scalarMeanCurvature gN.leviCivitaConnection gM gN f hf p (ν p) = 3) ∧
      (∀ p, PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM p).toBilinForm (gM.nondegenerate p)
          (scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p)) = 3) ∧
      (∀ p, gM.scalarCurvature gM.leviCivitaConnection p = -6) ∧
      (∀ p v,
        gM.divBilin gM.leviCivitaConnection
          (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
            (ν q)).toContinuousBilinearMap)
          p v = 0) := by
  intro E3 M gM gN f hf ν
  have hnor (p : M) : IsNormalAt gN f p (ν p) := by
    rw [isNormalAt_iff]
    intro v
    have hfp : f p = (p.toHyperboloid : ℝ × E3) :=
      HyperbolicGeometry.HyperboloidManifold.val_def p
    have htan := HyperbolicGeometry.HyperboloidManifold.mvfderiv_val_mem_tangent p v
    change TauCeti.lorentzForm (f p) (mvfderiv 𝓘(ℝ, E3) f p v) = 0
    have hval : (f : M → ℝ × E3) = HyperbolicGeometry.HyperboloidManifold.val := rfl
    rw [hfp, hval, TauCeti.lorentzForm_apply, sub_eq_zero]
    exact (TauCeti.Hyperboloid.mem_tangent p.toHyperboloid _).mp htan
  have hunit (p : M) : gN (f p) (ν p) (ν p) = -1 := by
    rw [lorentzProductMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact HyperbolicGeometry.HyperboloidManifold.lorentzForm_val_self p
  have hcodim : Module.finrank ℝ (ℝ × E3) = Module.finrank ℝ E3 + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
  have hA (p : M) (u : TangentSpace 𝓘(ℝ, E3) p) :
      TauCeti.Manifold.submanifoldShapeOp gN.leviCivitaConnection gM gN f hf p (ν p) u = -u := by
    refine submanifoldShapeOp_lorentz_const E3 gM f hf hcodim (νN := id) contDiff_id
      (ε := -1) (by norm_num) hnor hunit p u (-u) ?_
    rw [fderiv_id, ContinuousLinearMap.id_apply, neg_neg]
    rfl
  have hK (p : M) :
      scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p) = (gM p).toBilinForm := by
    ext u v
    rw [scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp, hA p u, map_neg, neg_apply, neg_neg]
    rfl
  have hH (p : M) : scalarMeanCurvature gN.leviCivitaConnection gM gN f hf p (ν p) = 3 := by
    rw [scalarMeanCurvature_def, hK p, metricTrace_eq_finrank gM p, finrank_euclideanSpace_fin]
    norm_num
  have hFrob (p : M) :
      PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM p).toBilinForm (gM.nondegenerate p)
        (scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p)) = 3 := by
    rw [hK p, frobeniusNormSq_metric_eq_finrank gM p, finrank_euclideanSpace_fin]
    norm_num
  have hScal (p : M) : gM.scalarCurvature gM.leviCivitaConnection p = -6 := by
    have hham := hamiltonian_constraint_lorentzian_spacelike gM gN gN.leviCivitaConnection f hf
      hcodim gN.isLeviCivitaConnection_leviCivitaConnection p (hnor p) (hunit p)
    have hflat := lorentzProductMetric_flat E3 (f p)
    rw [hflat.2.2.2, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, hH p, hFrob p] at hham
    linarith [hham.1]
  have hMom (p : M) (v : TangentSpace 𝓘(ℝ, E3) p) :
      gM.divBilin gM.leviCivitaConnection
        (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
          (ν q)).toContinuousBilinearMap)
        p v = 0 := by
    have hPeq :
        (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
          (ν q)).toContinuousBilinearMap) =
          fun q ↦ (-2 : ℝ) • gM q := by
      funext q; ext a b
      simp only [LinearMap.toContinuousBilinearMap_apply, momentumTensor_apply, hK q, hH q,
        ContinuousLinearMap.toBilinForm_apply, smul_apply, smul_eq_mul]
      ring
    rw [hPeq, divBilin_const_smul_metric gM (-2) p v]
  exact ⟨fun p ↦ ⟨hnor p, hunit p⟩, hK, hH, hFrob, hScal, hMom⟩

section DeSitterConstraints

local instance instFinrankEuclideanSpace3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Warped-product Lorentzian metric `-dt² + cosh² t g_{S²}` on `ℝ × S²`. -/
def deSitterWarpedMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod (𝓡 2))
      (M := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  warpedNondegenerateMetric realNegTimeMetric Real.cosh Real.contDiff_cosh.contMDiff
    (fun t ↦ (Real.cosh_pos t).ne')
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
      le_top).toNondegenerateMetric

/-- `deSitterWarpedMetric` has Lorentzian signature `(2, 1)` everywhere. -/
theorem signature_deSitterWarpedMetric
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    deSitterWarpedMetric.signature p = (2, 1) := by
  let gS := ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
    le_top).toNondegenerateMetric
  have hgS_pd : ((gS p.snd).toBilinForm).toQuadraticMap.PosDef := by
    intro v hv
    change 0 < (gS p.snd) v v
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    change 0 <
      (((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
        le_top).inner p.snd) v v
    rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
    exact (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).pos p.snd v hv
  have hneg : _root_.sigNeg ((gS p.snd).toBilinForm).toQuadraticMap = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hgS_pd).1
  have hpos : _root_.sigPos ((gS p.snd).toBilinForm).toQuadraticMap = 2 := by
    have hnd : (((gS p.snd).toBilinForm).toQuadraticMap).Nondegenerate :=
      QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hgS_pd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd
    rw [hneg, show Module.finrank ℝ (TangentSpace (𝓡 2) p.snd) = 2 from finrank_euclideanSpace_fin]
      at hsum
    omega
  rw [deSitterWarpedMetric, signature_warpedNondegenerateMetric, signature_realNegTimeMetric]
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, hpos]
  · rw [ContMDiffNondegenerateMetric.signature_snd, hneg]

/-- Canonical smooth timelike embedding `ℝ × S² ↪ ℝ × ℝ³`, `(t, θ) ↦ (sinh t, cosh t • θ)`. -/
def deSitterEmbedding :
    C^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1;
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)), ℝ × EuclideanSpace ℝ (Fin 3)⟯ :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let inl := ContinuousLinearMap.inl ℝ ℝ E3
  let inr := ContinuousLinearMap.inr ℝ ℝ E3
  ⟨fun p ↦ (Real.sinh p.fst, Real.cosh p.fst • Subtype.val p.snd), by
    have hfun : (fun p : ℝ × Metric.sphere (0 : E3) 1 ↦
          (Real.sinh p.fst, Real.cosh p.fst • Subtype.val p.snd)) =
        (fun p ↦ inl (Real.sinh p.fst)) + fun p ↦ inr (Real.cosh p.fst • Subtype.val p.snd) := by
      funext p; simp [inl, inr]
    rw [hfun]
    exact (inl.contDiff.contMDiff.comp ((Real.contDiff_sinh.contMDiff (n := ∞)).comp
      contMDiff_fst)).add (inr.contDiff.contMDiff.comp
        (((Real.contDiff_cosh.contMDiff (n := ∞)).comp contMDiff_fst).smul
          ((contMDiff_coe_sphere (E := E3) (n := 2) (m := ∞)).comp contMDiff_snd)))⟩

private theorem mvfderiv_deSitterEmbedding
    (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) deSitterEmbedding p u =
      (Real.cosh p.fst * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst,
        (Real.sinh p.fst * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst) • Subtype.val p.snd +
          Real.cosh p.fst •
            mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
              EuclideanSpace ℝ (Fin 3)) p.snd u.snd) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let S2 := Metric.sphere (0 : E3) 1
  let inl := ContinuousLinearMap.inl ℝ ℝ E3
  let inr := ContinuousLinearMap.inr ℝ ℝ E3
  have hfun : (deSitterEmbedding : ℝ × S2 → ℝ × E3) =
      (fun q ↦ inl (Real.sinh q.fst)) + fun q ↦ inr (Real.cosh q.fst • Subtype.val q.snd) := by
    funext q; simp [deSitterEmbedding, inl, inr]
  have hsinh : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × S2 ↦ Real.sinh q.fst) p :=
    ((Real.contDiff_sinh.contMDiff (n := ∞)).comp contMDiff_fst p).mdifferentiableAt (by simp)
  have hcosh : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × S2 ↦ Real.cosh q.fst) p :=
    ((Real.contDiff_cosh.contMDiff (n := ∞)).comp contMDiff_fst p).mdifferentiableAt (by simp)
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p.snd :=
    (contMDiff_coe_sphere (E := E3) (n := 2) (m := ∞) p.snd).mdifferentiableAt (by simp)
  have hcoeProd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3)
      (fun q : ℝ × S2 ↦ Subtype.val q.snd) p :=
    hcoe.comp p mdifferentiableAt_snd
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × E3)
      (fun q : ℝ × S2 ↦ inl (Real.sinh q.fst)) p :=
    ((inl.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp) _).comp p hsinh
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × E3)
      (fun q : ℝ × S2 ↦ inr (Real.cosh q.fst • Subtype.val q.snd)) p :=
    ((inr.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp) _).comp p (hcosh.smul hcoeProd)
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (Prod.fst : ℝ × S2 → ℝ) p u =
      tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst := by
    change tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) Prod.fst p u) = _
    rw [mfderiv_fst]; rfl
  have hd1 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : ℝ × S2 ↦ Real.sinh q.fst) p u =
      Real.cosh p.fst * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst := by
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (g := (Prod.fst : ℝ × S2 → ℝ))
        mdifferentiableAt_fst Real.differentiableAt_sinh) u
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (Real.sinh ∘ Prod.fst) p u = _
    rw [hc, smul_apply, smul_eq_mul, Real.deriv_sinh, hfst]
  have hd2_cosh : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : ℝ × S2 ↦ Real.cosh q.fst) p u =
      Real.sinh p.fst * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst := by
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (g := (Prod.fst : ℝ × S2 → ℝ))
        mdifferentiableAt_fst Real.differentiableAt_cosh) u
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (Real.cosh ∘ Prod.fst) p u = _
    rw [hc, smul_apply, smul_eq_mul, Real.deriv_cosh, hfst]
  have hd2_coe : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : ℝ × S2 ↦ Subtype.val q.snd) p u =
      mvfderiv (𝓡 2) (Subtype.val : S2 → E3) p.snd u.snd :=
    TauCeti.mvfderiv_comp_snd_apply (Subtype.val : S2 → E3) p u
  have hinl : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : ℝ × S2 ↦ inl (Real.sinh q.fst)) p u =
      inl (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : ℝ × S2 ↦ Real.sinh q.fst) p u) := by
    change mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (inl ∘ fun q : ℝ × S2 ↦ Real.sinh q.fst) p u = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt inl.differentiableAt hsinh]; simp [inl]
  have hinr : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun q : ℝ × S2 ↦ inr (Real.cosh q.fst • Subtype.val q.snd)) p u =
      inr (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun q : ℝ × S2 ↦ Real.cosh q.fst • Subtype.val q.snd) p u) := by
    have hsm : (fun q : ℝ × S2 ↦ inr (Real.cosh q.fst • Subtype.val q.snd)) =
        inr ∘ fun q : ℝ × S2 ↦ Real.cosh q.fst • Subtype.val q.snd := rfl
    have hc := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun q : ℝ × S2 ↦ Real.cosh q.fst • Subtype.val q.snd)
      inr.differentiableAt (hcosh.smul hcoeProd) u
    rw [hsm, hc]; simp [inr]
  rw [hfun, mvfderiv_add h1 h2, add_apply, hinl, hinr, mvfderiv_fun_smul hcosh hcoeProd, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, hd1, hd2_cosh, hd2_coe]
  refine Prod.ext (by simp [inl, inr]) ?_
  simp only [inl, inr, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.snd_add, zero_add]
  exact add_comm _ _

/-- `deSitterEmbedding` is a pseudo-Riemannian isometric immersion
`(ℝ × S², -dt² + cosh² t g_{S²}) ↪ (ℝ^{1,3}, g_N)`. -/
theorem isPseudoIsometricImmersion_deSitterEmbedding :
    IsPseudoIsometricImmersion deSitterWarpedMetric
      (lorentzProductMetric (EuclideanSpace ℝ (Fin 3))) deSitterEmbedding := by
  rw [isPseudoIsometricImmersion_iff]
  intro p u v
  have hnorm : ⟪(p.snd : EuclideanSpace ℝ (Fin 3)), (p.snd : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.snd.2, one_pow]
  have hortho (w : TangentSpace (𝓡 2) p.snd) :
      ⟪mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) p.snd w,
        (p.snd : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.snd w
  rw [lorentzProductMetric_apply]
  change TauCeti.lorentzForm (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) deSitterEmbedding p u)
      (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) deSitterEmbedding p v) =
    deSitterWarpedMetric p u v
  rw [mvfderiv_deSitterEmbedding p u, mvfderiv_deSitterEmbedding p v, TauCeti.lorentzForm_apply,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hnorm, hortho u.snd,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.snd v.snd, deSitterWarpedMetric,
    warpedNondegenerateMetric_apply, realNegTimeMetric_apply]
  dsimp only [Prod.fst]
  have hsphere :
      (((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
          le_top).toNondegenerateMetric p.snd)
          (tangentSpaceProdEquiv p u).snd (tangentSpaceProdEquiv p v).snd =
        ⟪mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) p.snd u.snd,
          mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) p.snd v.snd⟫_ℝ := by
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
    change (((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE
        le_top).inner p.snd) u.snd v.snd = _
    rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.sphereRoundMetric_inner p.snd u.snd v.snd]
  rw [hsphere]
  have hid : Real.cosh p.fst ^ 2 - Real.sinh p.fst ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq p.fst
  have hcast : ∀ w : TangentSpace 𝓘(ℝ, ℝ) p.fst,
      NormedSpace.fromTangentSpace p.fst w = tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst w := fun _ ↦ rfl
  rw [tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply, hcast, hcast]
  linear_combination
    -(tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst u.fst * tangentSpaceCastModel 𝓘(ℝ, ℝ) p.fst v.fst) * hid

/-- **de Sitter constraint realization (`𝕊₁³ ↪ ℝ^{1,3}`, `ε = +1`)**: with spacelike unit normal
`ν(p) = f(p)` (`g_N(ν, ν) = +1`), `deSitterEmbedding : ℝ × S² ↪ ℝ^{1,3}` is a timelike isometric
immersion of signature `(2, 1)` realizing the Hamiltonian and momentum constraints with `K_ν = g_M`,
`H_ν = 3`, `|K_ν|² = 3`, `Scal_{g_M} = +6`, and `div_{g_M}(K_ν - H_ν g_M) = 0`. -/
theorem deSitter3_minkowski_constraints :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let M := ℝ × Metric.sphere (0 : E3) 1
    let gM := deSitterWarpedMetric
    let gN := lorentzProductMetric E3
    let f := deSitterEmbedding
    let hf := isPseudoIsometricImmersion_deSitterEmbedding
    let ν : Π p : M, TangentSpace 𝓘(ℝ, ℝ × E3) (f p) :=
      fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E3) (f p)).symm (f p)
    (∀ p, gM.signature p = (2, 1)) ∧
      (∀ p, IsNormalAt gN f p (ν p) ∧ gN (f p) (ν p) (ν p) = 1) ∧
      (∀ p, scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p) =
        (gM p).toBilinForm) ∧
      (∀ p, scalarMeanCurvature gN.leviCivitaConnection gM gN f hf p (ν p) = 3) ∧
      (∀ p, PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM p).toBilinForm (gM.nondegenerate p)
          (scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p)) = 3) ∧
      (∀ p, gM.scalarCurvature gM.leviCivitaConnection p = 6) ∧
      (∀ p v,
        gM.divBilin gM.leviCivitaConnection
          (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
            (ν q)).toContinuousBilinearMap)
          p v = 0) := by
  intro E3 M gM gN f hf ν
  have hnorm (p : M) : ⟪(p.snd : E3), (p.snd : E3)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.snd.2, one_pow]
  have hnor (p : M) : IsNormalAt gN f p (ν p) := by
    rw [isNormalAt_iff]
    intro v
    rw [lorentzProductMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    change TauCeti.lorentzForm (f p) (mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) deSitterEmbedding p v) = 0
    rw [mvfderiv_deSitterEmbedding p v]
    change TauCeti.lorentzForm (Real.sinh p.fst, Real.cosh p.fst • Subtype.val p.snd) _ = 0
    rw [TauCeti.lorentzForm_apply, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hnorm p,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p.snd v.snd]
    ring
  have hunit (p : M) : gN (f p) (ν p) (ν p) = 1 := by
    rw [lorentzProductMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    change TauCeti.lorentzForm (Real.sinh p.fst, Real.cosh p.fst • Subtype.val p.snd)
      (Real.sinh p.fst, Real.cosh p.fst • Subtype.val p.snd) = 1
    rw [TauCeti.lorentzForm_apply, real_inner_smul_left, real_inner_smul_right, hnorm p]
    linarith [Real.cosh_sq_sub_sinh_sq p.fst]
  have hcodim :
      Module.finrank ℝ (ℝ × E3) = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) + 1 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hA (p : M) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
      TauCeti.Manifold.submanifoldShapeOp gN.leviCivitaConnection gM gN f hf p (ν p) u = -u := by
    refine submanifoldShapeOp_lorentz_const E3 gM f hf hcodim (νN := id) contDiff_id
      (ε := 1) (by norm_num) hnor hunit p u (-u) ?_
    rw [fderiv_id, ContinuousLinearMap.id_apply, neg_neg]
    rfl
  have hK (p : M) :
      scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p) = (gM p).toBilinForm := by
    ext u v
    rw [scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp, hA p u, map_neg, neg_apply, neg_neg]
    rfl
  have hH (p : M) : scalarMeanCurvature gN.leviCivitaConnection gM gN f hf p (ν p) = 3 := by
    rw [scalarMeanCurvature_def, hK p, metricTrace_eq_finrank gM p, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin]; norm_num
  have hFrob (p : M) :
      PaperLib.LinearMap.BilinForm.frobeniusNormSq (gM p).toBilinForm (gM.nondegenerate p)
        (scalarSecondFundForm gN.leviCivitaConnection gM gN f hf p (ν p)) = 3 := by
    rw [hK p, frobeniusNormSq_metric_eq_finrank gM p, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]; norm_num
  have hScal (p : M) : gM.scalarCurvature gM.leviCivitaConnection p = 6 := by
    have hham := hamiltonian_constraint_lorentzian_timelike gM gN gN.leviCivitaConnection f hf
      hcodim gN.isLeviCivitaConnection_leviCivitaConnection p (hnor p) (hunit p)
    have hflat := lorentzProductMetric_flat E3 (f p)
    rw [hflat.2.2.2, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, hH p, hFrob p] at hham
    linarith [hham.1]
  have hMom (p : M) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :
      gM.divBilin gM.leviCivitaConnection
        (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
          (ν q)).toContinuousBilinearMap)
        p v = 0 := by
    have hPeq :
        (fun q ↦ (momentumTensor gN.leviCivitaConnection gM gN f hf q
          (ν q)).toContinuousBilinearMap) =
          fun q ↦ (-2 : ℝ) • gM q := by
      funext q; ext a b
      simp only [LinearMap.toContinuousBilinearMap_apply, momentumTensor_apply, hK q, hH q,
        ContinuousLinearMap.toBilinForm_apply, smul_apply, smul_eq_mul]
      ring
    rw [hPeq, divBilin_const_smul_metric gM (-2) p v]
  exact ⟨signature_deSitterWarpedMetric, fun p ↦ ⟨hnor p, hunit p⟩, hK, hH, hFrob, hScal, hMom⟩

end DeSitterConstraints

private theorem innerSL_isSymm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (@innerSL ℝ E _ _ _).toBilinForm.IsSymm :=
  ⟨fun u v ↦ real_inner_comm v u⟩

private theorem innerSL_nondegenerate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (@innerSL ℝ E _ _ _).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E, (∀ v : E, (@innerSL ℝ E _ _ _).toBilinForm u v = 0) → u = 0 :=
    fun u hu ↦ by
      have h0 := hu u
      rw [ContinuousLinearMap.toBilinForm_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        sq_eq_zero_iff, norm_eq_zero] at h0
      exact h0
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(innerSL_isSymm E).eq]; exact hv u⟩

/-- The flat Euclidean metric `⟪u, v⟫` on a real inner product space `E`. -/
def euclideanModelMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) where
  toContMDiffSection := ⟨fun _ ↦ @innerSL ℝ E _ _ _, contMDiff_constBilinSection _⟩
  symm _ := innerSL_isSymm E
  nondegenerate _ := innerSL_nondegenerate E

@[simp, grind =]
theorem euclideanModelMetric_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    euclideanModelMetric E x u v =
      ⟪tangentSpaceCastModel 𝓘(ℝ, E) x u, tangentSpaceCastModel 𝓘(ℝ, E) x v⟫_ℝ := by
  simp only [euclideanModelMetric]
  rfl

/-- Smooth totally geodesic spacelike embedding `x ↦ (0, x)` of `E` into `ℝ × E`. -/
def flatSliceEmbedding (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ × E), ℝ × E⟯ :=
  ⟨fun x ↦ (0, x), (ContinuousLinearMap.inr ℝ ℝ E).contDiff.contMDiff⟩

/-- `flatSliceEmbedding E` is a pseudo-Riemannian isometric immersion. -/
theorem isPseudoIsometricImmersion_flatSliceEmbedding (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsPseudoIsometricImmersion (euclideanModelMetric E) (lorentzProductMetric E)
      (flatSliceEmbedding E) := by
  rw [isPseudoIsometricImmersion_iff]
  intro x u v
  have hd : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (flatSliceEmbedding E) x w =
        (0, tangentSpaceCastModel 𝓘(ℝ, E) x w) := fun w ↦ by
    change tangentSpaceCastModel 𝓘(ℝ, ℝ × E) (0, x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (ContinuousLinearMap.inr ℝ ℝ E) x w) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [lorentzProductMetric_apply, euclideanModelMetric_apply]
  change TauCeti.lorentzForm (mvfderiv 𝓘(ℝ, E) (flatSliceEmbedding E) x u)
      (mvfderiv 𝓘(ℝ, E) (flatSliceEmbedding E) x v) = _
  rw [hd u, hd v, TauCeti.lorentzForm_apply, zero_mul, sub_zero]

/-- **Conformal flat-slice constraint realization (`ℝ³ ↪ ℝ^{1,3}`)**: for `f(x) = (0, x)` with unit
timelike normal `ν = (1, 0)` and conformal factor `φ(t, x) = exp(c t)`, the unrescaled slice has
`K_ν = 0` and `H_ν = 0`, while the rescaled slice `(ℝ^{1,3}, φ² g_N)` has `K̂_{ν̂} = c g_M` and
`Ĥ_{ν̂} = 3 c`. -/
theorem conformal_flatSlice_minkowski_constraints (c : ℝ) :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let gM := euclideanModelMetric E3
    let gN := lorentzProductMetric E3
    let f := flatSliceEmbedding E3
    let hf := isPseudoIsometricImmersion_flatSliceEmbedding E3
    let ν : Π x : E3, TangentSpace 𝓘(ℝ, ℝ × E3) (f x) :=
      fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ × E3) (f x)).symm (1, 0)
    let φ : ℝ × E3 → ℝ := fun y ↦ Real.exp (c * y.fst)
    let hφ : ContMDiff 𝓘(ℝ, ℝ × E3) 𝓘(ℝ) ∞ φ :=
      Real.contDiff_exp.contMDiff.comp (contDiff_const.mul contDiff_fst).contMDiff
    let hφ₀ : ∀ y, φ y ≠ 0 := fun _ ↦ (Real.exp_pos _).ne'
    let gN' := gN.rescaleSq φ hφ hφ₀
    let gM' := gM.rescaleSq (φ ∘ f) (hφ.comp f.contMDiff) fun x ↦ hφ₀ (f x)
    let hf' := isPseudoIsometricImmersion_rescaleSq gM gN f hφ hφ₀ hf
    (∀ x, IsNormalAt gN f x (ν x) ∧ gN (f x) (ν x) (ν x) = -1) ∧
      (∀ x, scalarSecondFundForm gN.leviCivitaConnection gM gN f hf x (ν x) = 0) ∧
      (∀ x, scalarMeanCurvature gN.leviCivitaConnection gM gN f hf x (ν x) = 0) ∧
      (∀ x, scalarSecondFundForm gN'.leviCivitaConnection gM' gN' f hf' x
          ((φ (f x))⁻¹ • ν x) = c • (gM x).toBilinForm) ∧
      (∀ x, scalarMeanCurvature gN'.leviCivitaConnection gM' gN' f hf' x
          ((φ (f x))⁻¹ • ν x) = 3 * c) := by
  intro E3 gM gN f hf ν φ hφ hφ₀ gN' gM' hf'
  have hd (x : E3) (w : TangentSpace 𝓘(ℝ, E3) x) :
      mvfderiv 𝓘(ℝ, E3) f x w = (0, tangentSpaceCastModel 𝓘(ℝ, E3) x w) := by
    change tangentSpaceCastModel 𝓘(ℝ, ℝ × E3) (0, x)
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × E3) (ContinuousLinearMap.inr ℝ ℝ E3) x w) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  have hnor (x : E3) : IsNormalAt gN f x (ν x) := by
    rw [isNormalAt_iff]
    intro v
    rw [lorentzProductMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    change TauCeti.lorentzForm (1, 0) (mvfderiv 𝓘(ℝ, E3) f x v) = 0
    rw [hd x v, TauCeti.lorentzForm_apply, inner_zero_left, mul_zero, sub_zero]
  have hunit (x : E3) : gN (f x) (ν x) (ν x) = -1 := by
    rw [lorentzProductMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [TauCeti.lorentzForm_apply, inner_zero_left]; ring
  have hcodim : Module.finrank ℝ (ℝ × E3) = Module.finrank ℝ E3 + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
  have hA (x : E3) (u : TangentSpace 𝓘(ℝ, E3) x) :
      TauCeti.Manifold.submanifoldShapeOp gN.leviCivitaConnection gM gN f hf x (ν x) u = 0 := by
    refine submanifoldShapeOp_lorentz_const E3 gM f hf hcodim (νN := fun _ ↦ ((1 : ℝ), (0 : E3)))
      contDiff_const (ε := -1) (by norm_num) hnor hunit x u 0 ?_
    rw [neg_zero, map_zero, map_zero, fderiv_const_apply]
    rfl
  have hK (x : E3) : scalarSecondFundForm gN.leviCivitaConnection gM gN f hf x (ν x) = 0 := by
    ext u v
    rw [scalarSecondFundForm_eq_neg_gM_submanifoldShapeOp, hA x u, map_zero, zero_apply, neg_zero]
    rfl
  have hH (x : E3) : scalarMeanCurvature gN.leviCivitaConnection gM gN f hf x (ν x) = 0 := by
    rw [scalarMeanCurvature_def, hK x, LinearMap.BilinForm.metricTrace_zero]
  have hφ_fx (x : E3) : φ (f x) = 1 := by
    change Real.exp (c * 0) = 1
    simp
  have hdφ (x : E3) : mvfderiv 𝓘(ℝ, ℝ × E3) φ (f x) (ν x) = c := by
    have hl : (fun y : ℝ × E3 ↦ c * y.fst) = ⇑(c • ContinuousLinearMap.fst ℝ ℝ E3) := by
      ext y; simp
    have hlin : MDifferentiableAt 𝓘(ℝ, ℝ × E3) 𝓘(ℝ) (fun y : ℝ × E3 ↦ c * y.fst) (f x) :=
      ((contDiff_const (c := c).mul contDiff_fst).contMDiff (n := ∞)).mdifferentiable (by simp) _
    have hc := DFunLike.congr_fun
      (TauCeti.mvfderiv_scalar_comp (I := 𝓘(ℝ, ℝ × E3)) hlin Real.differentiableAt_exp) (ν x)
    change mvfderiv 𝓘(ℝ, ℝ × E3) (Real.exp ∘ fun y : ℝ × E3 ↦ c * y.fst) (f x) (ν x) = c
    rw [hc, smul_apply, smul_eq_mul, Real.deriv_exp, show (f x).fst = 0 from rfl, mul_zero,
      Real.exp_zero, one_mul, mvfderiv_eq_fderiv,
      show fderiv ℝ (fun y : ℝ × E3 ↦ c * y.fst) (f x) = c • ContinuousLinearMap.fst ℝ ℝ E3 from by
        rw [hl]; exact (c • ContinuousLinearMap.fst ℝ ℝ E3).hasFDerivAt.fderiv]
    change (c • ContinuousLinearMap.fst ℝ ℝ E3) (tangentSpaceCastModel 𝓘(ℝ, ℝ × E3) (f x) (ν x)) = c
    simp [ν]
  have hK' (x : E3) :
      scalarSecondFundForm gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν x) =
        c • (gM x).toBilinForm := by
    ext u v
    rw [scalarSecondFundForm_rescaleSq gM gN f hφ hφ₀ hf x (hnor x) u v, hφ_fx x, hK x, hdφ x]
    simp [LinearMap.smul_apply, smul_eq_mul]
  have hH' (x : E3) :
      scalarMeanCurvature gN'.leviCivitaConnection gM' gN' f hf' x ((φ (f x))⁻¹ • ν x) = 3 * c := by
    rw [scalarMeanCurvature_rescaleSq gM gN f hφ hφ₀ hf x (hnor x), hφ_fx x, hH x, hdφ x,
      finrank_euclideanSpace_fin]
    norm_num
  exact ⟨fun x ↦ ⟨hnor x, hunit x⟩, hK, hH, hK', hH'⟩

end MinkowskiConstraints

end PaperLib.PseudoRiemannian
