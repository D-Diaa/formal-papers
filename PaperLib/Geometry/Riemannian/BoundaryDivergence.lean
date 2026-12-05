/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryGeometry
public import PaperLib.Geometry.Riemannian.BoundaryGreenSobolev
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Boundary

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Orientation-Free Boundary Riemannian Divergence Theorem and Boundary Green Identities

Under standard Lean axioms, divergence theorem with nonzero boundary flux, Green's first and
second identities with
boundary flux, closed-manifold Green identities on `∂M`, gradient constancy criteria, and harmonic
Dirichlet uniqueness on compact smooth Riemannian `(n + 1)`-manifolds with boundary modeled on
`𝓡∂ (n + 1)`.

## Main declarations (in `TauCeti.Manifold`)

* `boundaryInclusion`, `boundaryRestrict`, `boundaryRiemannianMetric`,
  `instRiemannianBundleBoundary`, `instIsContMDiffRiemannianBundleBoundary`,
  `instIsContinuousRiemannianBundleBoundary`:
  smooth boundary inclusion and restriction, and canonical induced Riemannian metric and bundle
  instances on `∂M = (𝓡∂ (n + 1)).boundary M`.
* `exists_local_contMDiffOn_unitOutwardNormal`, `contMDiff_unitOutwardNormal`,
  `integral_divergence_eq_integral_boundary_inner`:
  smoothness of the outward unit normal along `∂M` and the orientation-free Riemannian divergence
  theorem with nonzero boundary flux.
* `apply_eq_of_mgradient_eq_zero`, `eq_const_of_mgradient_eq_zero`,
  `mgradient_eq_zero_of_integral_norm_sq_eq_zero`,
  `eq_const_of_integral_norm_sq_mgradient_eq_zero`:
  gradient constancy criteria on connected `C¹` Riemannian manifolds (with or without boundary).
* `integral_mul_divergence_add_mvfderiv_eq_boundary`,
  `integral_mul_laplaceBeltrami_add_inner_mgradient_eq_boundary`,
  `integral_mul_laplaceBeltrami_eq_boundary_sub`,
  `integral_mul_laplaceBeltrami_sub_eq_boundary`, `integral_laplaceBeltrami_eq_boundary`,
  `integral_boundary_laplaceBeltrami_eq_zero`, `integral_boundary_mul_laplaceBeltrami`,
  `integral_boundary_mul_laplaceBeltrami_right_eq_left`,
  `integral_boundary_rpow_mul_laplaceBeltrami`:
  Green's first and second identities with boundary flux, and closed-manifold Green identities
  (including the positive-power chain rule) on `∂M`.
* `eq_const_of_laplaceBeltrami_eq_zero_of_boundary_eq_const`,
  `eq_of_laplaceBeltrami_eq_zero_of_boundary_eq_const`, `eq_of_laplaceBeltrami_eq_of_boundary_eq`,
  `instNontrivialBoundaryFlatClosedBall`:
  harmonic Dirichlet constancy/uniqueness and `[Nontrivial]` witness on `∂(FlatClosedBall n)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module
  Riemannian.Tensor Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Canonical Induced Riemannian Structure on `∂M` -/

section BoundaryMetric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The boundary `∂M` of a `C^∞` manifold modeled on `𝓡∂ (n + 1)` is `C^∞` over `𝓡 n`. -/
instance instIsManifoldBoundaryInfty [IsManifold (𝓡∂ (n + 1)) ∞ M] :
    IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) :=
  TauCeti.isManifold_boundary (n := n) (k := ∞) M

/-- The boundary `∂M` of a compact `C¹` manifold modeled on `𝓡∂ (n + 1)` is compact. -/
instance instCompactSpaceBoundary [IsManifold (𝓡∂ (n + 1)) 1 M] [CompactSpace M] :
    CompactSpace ↥((𝓡∂ (n + 1)).boundary M) :=
  isCompact_iff_compactSpace.mp ((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).isCompact

/-- Canonical boundary inclusion `∂M → M` for a manifold modeled on `𝓡∂ (n + 1)`. -/
abbrev boundaryInclusion : ↥((𝓡∂ (n + 1)).boundary M) → M := Subtype.val

theorem boundaryInclusion_def : boundaryInclusion (n := n) (M := M) = Subtype.val := rfl

theorem boundaryInclusion_apply (y : ↥((𝓡∂ (n + 1)).boundary M)) : boundaryInclusion y = y.1 := rfl

/-- The canonical boundary inclusion `boundaryInclusion : ∂M → M` is `C^r` for every `r ≠ 0`. -/
theorem contMDiff_boundaryInclusion {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) r M] (hr : r ≠ 0) :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) r (boundaryInclusion (n := n) (M := M)) :=
  let _ := hr
  (TauCeti.isImmersion_subtypeVal_boundary (n := n) (k := r) M).contMDiff

/-- Restriction `u|_{∂M} : ∂M → α` of a function `u : M → α` to `∂M`. -/
abbrev boundaryRestrict {α : Type*} (u : M → α) : ↥((𝓡∂ (n + 1)).boundary M) → α :=
  fun y ↦ u y.1

theorem boundaryRestrict_def {α : Type*} (u : M → α) :
    boundaryRestrict (n := n) u = u ∘ boundaryInclusion := rfl

theorem boundaryRestrict_apply {α : Type*} (u : M → α) (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    boundaryRestrict u y = u y.1 := rfl

/-- Restricting a `C^r` map (`r ≠ 0`) from `M` to `∂M` yields a `C^r` map on `∂M`. -/
theorem _root_.ContMDiff.boundaryRestrict {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) r M]
    (hr : r ≠ 0) {u : M → N} (hu : ContMDiff (𝓡∂ (n + 1)) I' r u) :
    ContMDiff (𝓡 n) I' r (boundaryRestrict (n := n) u) :=
  hu.comp (contMDiff_boundaryInclusion hr)

/-- Pointwise `C^r` smoothness (`r ≠ 0`) of `boundaryRestrict u` at `y : ∂M`. -/
theorem _root_.ContMDiffAt.boundaryRestrict {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) r M]
    (hr : r ≠ 0) {u : M → N} {y : ↥((𝓡∂ (n + 1)).boundary M)}
    (hu : ContMDiffAt (𝓡∂ (n + 1)) I' r u y.1) :
    ContMDiffAt (𝓡 n) I' r (boundaryRestrict (n := n) u) y :=
  hu.comp y (contMDiff_boundaryInclusion hr y)

section InducedMetric

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The `C^∞` Riemannian metric on `∂M` induced from the ambient `C^∞` Riemannian metric on `M`. -/
def boundaryRiemannianMetric : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TangentSpace (𝓡 n) y) :=
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
    (F := EuclideanSpace ℝ (Fin (n + 1)))
    (V := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)).restrictBoundaryTangentSpace (n := n) (k := ∞)

/-- Canonical induced `RiemannianBundle` on `∂M`. -/
instance instRiemannianBundleBoundary :
    RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TangentSpace (𝓡 n) y) :=
  ⟨(boundaryRiemannianMetric (n := n) (M := M)).toRiemannianMetric⟩

/-- Smoothness (`C^∞`) of the canonical induced Riemannian bundle on `∂M`. -/
instance instIsContMDiffRiemannianBundleBoundary :
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TangentSpace (𝓡 n) y) :=
  Bundle.instIsContMDiffRiemannianBundle (boundaryRiemannianMetric (n := n) (M := M))

/-- Continuity of the canonical induced Riemannian bundle on `∂M`. -/
instance instIsContinuousRiemannianBundleBoundary :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ TangentSpace (𝓡 n) y) :=
  Bundle.instIsContinuousRiemannianBundle
    (boundaryRiemannianMetric (n := n) (M := M)).toContinuousRiemannianMetric

/-- The induced inner product on `T_y ∂M` evaluates the ambient inner product along
`Subtype.val`. -/
@[simp]
theorem inner_tangentSpace_boundary (y : ↥((𝓡∂ (n + 1)).boundary M)) (v w : TangentSpace (𝓡 n) y) :
    inner ℝ v w =
      inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) y v)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) y w) := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  rw [(boundaryRiemannianMetric (n := n) (M := M)).inner_riemannianBundle y v w,
    boundaryRiemannianMetric,
    ContMDiffRiemannianMetric.restrictBoundaryTangentSpace_inner (n := n) (k := ∞),
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  exact rfl

/-- `Subtype.val : ∂M → M` is an isometric immersion of every nonzero smoothness order `r ≤ ∞`. -/
theorem isIsometricImmersion_subtypeVal_boundary {r : ℕ∞ω} (hr0 : r ≠ 0) (hr : r ≤ ∞) :
    let _ : IsManifold (𝓡∂ (n + 1)) r M := IsManifold.of_le (n := ∞) hr
    IsIsometricImmersion (𝓡 n) (𝓡∂ (n + 1)) r (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) := by
  let _ := hr0
  let _ : IsManifold (𝓡∂ (n + 1)) r M := IsManifold.of_le (n := ∞) hr
  exact isIsometricImmersion_iff.mpr
    ⟨TauCeti.isImmersion_subtypeVal_boundary (n := n) (k := r) M,
      fun y v w ↦ (inner_tangentSpace_boundary y v w).symm⟩

/-- `boundaryInclusion : ∂M → M` is an isometric immersion of every nonzero order `r ≤ ∞`. -/
theorem isIsometricImmersion_boundaryInclusion {r : ℕ∞ω} (hr0 : r ≠ 0) (hr : r ≤ ∞) :
    let _ : IsManifold (𝓡∂ (n + 1)) r M := IsManifold.of_le (n := ∞) hr
    IsIsometricImmersion (𝓡 n) (𝓡∂ (n + 1)) r (boundaryInclusion (n := n) (M := M)) :=
  isIsometricImmersion_subtypeVal_boundary hr0 hr

end InducedMetric

end BoundaryMetric

/-! ### 2. Orientation-Free Riemannian Divergence Theorem with Nonzero Boundary Flux -/

section BoundaryDivergenceTheorem

local notation "ESp " n:arg => EuclideanSpace ℝ (Fin (n + 1))

private local instance (priority := high) {d : ℕ} : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.extChartAtMeasurableSpaceE

private local instance (priority := high) {d : ℕ} : BorelSpace (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.extChartAtBorelSpaceE

private lemma isOpen_pos_coord' (n : ℕ) : IsOpen {z : ESp n | 0 < z 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

private lemma addHaar_finBasis_eq_smul_volume (d : ℕ) :
    let b := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
    let s := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar =
      ENNReal.ofReal |(s.det b)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let b := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
  let s := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar_reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))),
    Module.Basis.addHaar_eq_smul_of_basis s b,
    (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume]

private lemma stdVolumeDensity_eq_abs_det_mul_chartVolumeDensity
    {d : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)] (α x : N) (hx : x ∈ (chartAt H α).source) :
    let e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace I) α
    let s := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    let b := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)))
    Real.sqrt (Matrix.gram ℝ (fun i : Fin d ↦ e.symmL ℝ x (s i))).det =
      |(s.det b)⁻¹| * TauCeti.chartVolumeDensity (I := I) α x := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace I) α
  let s := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  let b := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).reindex σ
  have hx' : x ∈ e.baseSet := by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  let bs := e.basisAt s hx'; let bb := e.basisAt b hx'
  have hgs : Matrix.gram ℝ (fun i : Fin d ↦ e.symmL ℝ x (s i)) =
      LinearMap.BilinForm.toMatrix bs (innerₗ (TangentSpace I x)) := by
    ext i j; simp [Matrix.gram_apply, bs, TauCeti.Manifold.basisAt_apply, innerₗ_apply_apply]
  have hgb0 : (chartGramMatrix (I := I) α x).det =
      (LinearMap.BilinForm.toMatrix bb (innerₗ (TangentSpace I x))).det := by
    have h1 : Matrix.gram ℝ bb = LinearMap.BilinForm.toMatrix bb (innerₗ (TangentSpace I x)) := by
      ext i j; simp [Matrix.gram_apply, innerₗ_apply_apply]
    rw [← Matrix.det_submatrix_equiv_self σ.symm, ← gram_basisAt_finBasis_reindex σ α hx', h1]
  have hmat : bb.toMatrix bs = b.toMatrix s := by
    dsimp only [bb, bs, e]
    rw [Bundle.Trivialization.basisAt, Bundle.Trivialization.basisAt, Module.Basis.toMatrix_map]
    exact congrArg b.toMatrix (funext fun i ↦ by
      simp [Bundle.Trivialization.apply_mk_symm (e := trivializationAt
        (EuclideanSpace ℝ (Fin d)) (TangentSpace I) α) hx' (s i)])
  have hdet_rel : (Matrix.gram ℝ (fun i : Fin d ↦ e.symmL ℝ x (s i))).det =
      (b.toMatrix s).det ^ 2 * (chartGramMatrix (I := I) α x).det := by
    rw [hgs, hgb0, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix bb bs
      (innerₗ (TangentSpace I x)), hmat]
    simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  have hinv : (b.toMatrix s).det = (s.det b)⁻¹ := by
    rw [Module.Basis.det_apply]
    exact eq_inv_of_mul_eq_one_right
      (by rw [← Matrix.det_mul, s.toMatrix_mul_toMatrix_flip b, Matrix.det_one])
  dsimp only
  change Real.sqrt (Matrix.gram ℝ (fun i : Fin d ↦ e.symmL ℝ x (s i))).det =
    |(s.det b)⁻¹| * TauCeti.chartVolumeDensity (I := I) α x
  rw [hdet_rel, hinv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    TauCeti.chartVolumeDensity_def]

private lemma volume_map_euclideanEquiv_symm (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).map (EuclideanSpace.equiv (Fin d) ℝ).symm = volume := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  rw [← Module.Basis.addHaar_basisFun (Fin d), Module.Basis.map_addHaar (Pi.basisFun ℝ (Fin d))
    (e.symm : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))]
  have hb : (Pi.basisFun ℝ (Fin d)).map e.symm.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext i j; simp [e, EuclideanSpace.basisFun_apply]
  rw [hb, (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume]

private lemma integral_fderiv_halfSpace_eq_neg_boundary {n : ℕ} {F : ESp n → ℝ}
    (hFc : ContinuousOn F {z : ESp n | 0 ≤ z 0}) (hFcs : HasCompactSupport F)
    (hFd : ∀ z : ESp n, 0 < z 0 → DifferentiableAt ℝ F z) (v : ESp n)
    (hFint : IntegrableOn (fun z ↦ fderiv ℝ F z v) {z : ESp n | 0 < z 0} volume) :
    ∫ z in {z : ESp n | 0 < z 0}, fderiv ℝ F z v ∂volume =
      -(v 0) * ∫ y : EuclideanSpace ℝ (Fin n),
        F (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume := by
  let e : ESp n ≃L[ℝ] (Fin (n + 1) → ℝ) := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  let eB : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hembB : MeasurableEmbedding eB.symm := eB.symm.toHomeomorph.measurableEmbedding
  let g : (Fin (n + 1) → ℝ) → ℝ := F ∘ e.symm; let w : Fin (n + 1) → ℝ := e v
  let H : Set (Fin (n + 1) → ℝ) := {x | 0 < x 0}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_apply 0)
  have hres : (volume.restrict H).map e.symm = volume.restrict {z : ESp n | 0 < z 0} := by
    rw [show H = e.symm ⁻¹' {z : ESp n | 0 < z 0} by ext; rfl,
      ← Measure.restrict_map e.symm.continuous.measurable (isOpen_pos_coord' n).measurableSet,
      volume_map_euclideanEquiv_symm (n + 1)]
  have hgf {x : Fin (n + 1) → ℝ} (hx : 0 < x 0) : fderiv ℝ g x w = fderiv ℝ F (e.symm x) v := by
    rw [((hFd (e.symm x) hx).hasFDerivAt.comp x e.symm.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
  have hpull : ∫ x in H, fderiv ℝ g x w ∂volume =
      ∫ z in {z : ESp n | 0 < z 0}, fderiv ℝ F z v ∂volume := by
    rw [setIntegral_congr_fun hH_open.measurableSet fun _ hx ↦ hgf hx,
      ← hemb.integral_map (μ := volume.restrict H) (g := fun z ↦ fderiv ℝ F z v), hres]
  have hg_intH : IntegrableOn (fun x ↦ fderiv ℝ g x w) H volume :=
    (hemb.integrable_map_iff.mp (by rwa [hres] :
      Integrable (fun z ↦ fderiv ℝ F z v) (Measure.map e.symm (volume.restrict H)))).congr
      ((ae_restrict_mem hH_open.measurableSet).mono fun _ hx ↦ (hgf hx).symm)
  obtain ⟨R, hR, hbd⟩ := (hFcs.comp_homeomorph e.symm.toHomeomorph).isBounded.exists_pos_norm_lt
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then 0 else -R
  let b : Fin (n + 1) → ℝ := fun _ ↦ R
  have hab : a ≤ b := fun i ↦ by dsimp only [a, b]; split_ifs <;> linarith
  have hIcc_ae : (Icc a b : Set (Fin (n + 1) → ℝ)) =ᵐ[volume] Icc a b ∩ H := by
    have h0 : (volume : Measure (Fin (n + 1) → ℝ)) {x | x 0 = 0} = 0 :=
      Measure.addHaar_submodule volume
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0)) fun h ↦ by
          have : Pi.single (0 : Fin (n + 1)) (1 : ℝ) ∈
              LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0) :=
            h.symm ▸ Submodule.mem_top
          simp at this
    exact (show Icc a b \ (Icc a b \ (Icc a b ∩ H)) = Icc a b ∩ H by
        ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto) ▸
      (sdiff_ae_eq_self.mpr (measure_mono_null (inter_subset_right.trans
        fun x (hx : x ∈ Icc a b \ (Icc a b ∩ H)) ↦
          le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩)
            (by simpa [a] using hx.1.1 0)) h0)).symm
  have hsum (x) : (∑ i : Fin (n + 1), w i • fderiv ℝ g x (Pi.single i 1)) = fderiv ℝ g x w := by
    simp_rw [← map_smul]; rw [← map_sum, ← pi_eq_sum_univ' w]
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x ↦ w i • g x) (fun i x ↦ w i • fderiv ℝ g x) ∅ countable_empty
    (fun i ↦ (hFc.comp e.symm.continuous.continuousOn
      fun _ hx ↦ by simpa [a, e] using hx.1 0).const_smul (w i))
    (fun x hx i ↦ ((hFd (e.symm x) (by simpa [a, e] using (hx.1 0 (mem_univ 0)).1)).comp x
      e.symm.differentiableAt).hasFDerivAt.const_smul (w i))
    (by simpa only [smul_apply, hsum] using
      (hg_intH.mono_set inter_subset_right).congr_set_ae hIcc_ae)
  have hfp (i : Fin (n + 1)) (y : Fin n → ℝ) : g (i.insertNth (b i) y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := (norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) (b i) y) i).trans_lt (hbd _ hx)
      simp [b, abs_of_pos hR] at this
  have hfn_ne {i : Fin (n + 1)} (hi : i ≠ 0) (y : Fin n → ℝ) : g (i.insertNth (a i) y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := (norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) (a i) y) i).trans_lt (hbd _ hx)
      simp [a, hi, abs_of_pos hR] at this
  have hface0_compl : ∀ y : Fin n → ℝ, y ∉ Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0) →
      g ((0 : Fin (n + 1)).insertNth 0 y) = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun hx ↦ hy ⟨fun j ↦ by
        have hlt := (norm_le_pi_norm ((0 : Fin (n + 1)).insertNth (α := fun _ ↦ ℝ) 0 y)
          ((0 : Fin (n + 1)).succAbove j)).trans_lt (hbd _ hx)
        rw [Fin.insertNth_apply_succAbove, Real.norm_eq_abs] at hlt; exact (abs_lt.mp hlt).1.le,
      fun j ↦ by
        have hlt := (norm_le_pi_norm ((0 : Fin (n + 1)).insertNth (α := fun _ ↦ ℝ) 0 y)
          ((0 : Fin (n + 1)).succAbove j)).trans_lt (hbd _ hx)
        rw [Fin.insertNth_apply_succAbove, Real.norm_eq_abs] at hlt; exact (abs_lt.mp hlt).2.le⟩
  have hH_val : ∫ x in H, fderiv ℝ g x w ∂volume =
      -(w 0) * ∫ y : Fin n → ℝ, g ((0 : Fin (n + 1)).insertNth 0 y) ∂volume := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hH_open.measurableSet.nullMeasurableSet
        (inter_subset_right : Icc a b ∩ H ⊆ H) (Eventually.of_forall fun x hx ↦ by
          rw [fderiv_of_notMem_tsupport ℝ (f := g) fun hxs ↦ hx.2 ⟨⟨fun i ↦ ?_, fun i ↦
            (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).2.le⟩, hx.1⟩, zero_apply]
          dsimp only [a]; split_ifs with hi
          · exact hi ▸ hx.1.le
          · exact (abs_lt.mp ((norm_le_pi_norm x i).trans_lt (hbd x hxs))).1.le),
      ← setIntegral_congr_set hIcc_ae]
    simp only [smul_apply, hsum] at hdiv
    rw [hdiv, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun j _ ↦ by simp [hfp, hfn_ne (Fin.succ_ne_zero j)]), add_zero]
    simp only [hfp, smul_eq_mul, mul_zero, integral_zero, zero_sub, integral_const_mul, neg_mul]
    rw [show a 0 = 0 by simp [a], setIntegral_eq_integral_of_forall_compl_eq_zero hface0_compl]
  have hparam (y : Fin n → ℝ) : e.symm ((0 : Fin (n + 1)).insertNth 0 y) =
      TauCeti.euclideanHalfSpaceBoundaryParam n (eB.symm y) := by
    ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [e, eB]
  have hB_pull : ∫ y : Fin n → ℝ, g ((0 : Fin (n + 1)).insertNth 0 y) ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin n), F (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume := by
    simp_rw [g, Function.comp_apply, hparam]
    rw [← hembB.integral_map (μ := volume)
      (g := fun y ↦ F (TauCeti.euclideanHalfSpaceBoundaryParam n y)),
      volume_map_euclideanEquiv_symm n]
  rw [← hpull, hH_val, hB_pull]; rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (ESp n) (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

private lemma neg_stdDensity_mul_coord_zero_eq_boundary_stdDensity_mul_inner
    (p y : ↥((𝓡∂ (n + 1)).boundary M)) (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (X : TangentSpace (𝓡∂ (n + 1)) y.1) :
    -Real.sqrt (Matrix.gram ℝ (fun i : Fin (n + 1) ↦
        (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) p.1).symmL ℝ y.1
          ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis i))).det *
        ((trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) p.1).continuousLinearMapAt ℝ
          y.1 X) 0 =
      Real.sqrt (Matrix.gram ℝ (fun j : Fin n ↦
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ y
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j))).det *
        inner ℝ X (unitOutwardNormal y.2) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  let sM := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let sB := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hyM : y.1 ∈ (chartAt (EuclideanHalfSpace (n + 1)) p.1).source := by
    rwa [TauCeti.boundaryChartedSpace_chartAt_source M p, mem_preimage] at hy
  have hyM_base : y.1 ∈ (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) p.1).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hyM
  have hy_extB : y ∈ (extChartAt (𝓡 n) p).source := by rwa [extChartAt_source]
  have hy_extM : y.1 ∈ (extChartAt (𝓡∂ (n + 1)) p.1).source := by rwa [extChartAt_source]
  have hframe_succ (j : Fin n) :
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) y
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ y (sB j)) =
        (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) p.1).symmL ℝ y.1 (sM j.succ) := by
    have hparam : TauCeti.euclideanHalfSpaceBoundaryParam n (sB j) = sM j.succ := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [sM, sB, EuclideanSpace.basisFun_apply]
    have htc := DFunLike.congr_fun
      (TauCeti.tangentCoordChange_boundaryParam hy_extB (mem_extChartAt_source y)) (sB j)
    simp only [ContinuousLinearMap.comp_apply, hparam] at htc
    rw [TauCeti.mfderiv_subtypeVal_boundary (M := M) y,
      TangentBundle.symmL_trivializationAt_eq_core hy,
      TangentBundle.symmL_trivializationAt_eq_core hyM]
    exact htc.symm
  let eM := trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) p.1
  let GM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.gram ℝ (fun i : Fin (n + 1) ↦ eM.symmL ℝ y.1 (sM i))
  let GB : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ (fun j : Fin n ↦
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ y (sB j))
  have hsub : GM.submatrix Fin.succ Fin.succ = GB := by
    ext i j
    simp only [GM, GB, eM, Matrix.submatrix_apply, Matrix.gram_apply,
      inner_tangentSpace_boundary y, hframe_succ]
  let ν := unitOutwardNormal y.2; let νc : ESp n := eM.continuousLinearMapAt ℝ y.1 ν
  let Xc : ESp n := eM.continuousLinearMapAt ℝ y.1 X
  have hexpand (w : TangentSpace (𝓡∂ (n + 1)) y.1) :
      w = ∑ i : Fin (n + 1), (eM.continuousLinearMapAt ℝ y.1 w) i • eM.symmL ℝ y.1 (sM i) := by
    conv_lhs =>
      rw [← eM.symmL_continuousLinearMapAt (R := ℝ) hyM_base w,
        ← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (eM.continuousLinearMapAt ℝ y.1 w)]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, sM, OrthonormalBasis.coe_toBasis]
  have hinner_GM (u w : TangentSpace (𝓡∂ (n + 1)) y.1) :
      inner ℝ u w = ∑ i : Fin (n + 1), (eM.continuousLinearMapAt ℝ y.1 u) i *
        (GM *ᵥ fun k ↦ (eM.continuousLinearMapAt ℝ y.1 w) k) i := by
    conv_lhs => rw [hexpand u]
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]; congr 1; conv_lhs => rw [hexpand w]
    rw [inner_sum]
    simp only [GM, Matrix.mulVec, dotProduct, Matrix.gram_apply, real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hGM_ν_succ (j : Fin n) : (GM *ᵥ fun k ↦ νc k) j.succ = 0 := by
    have horth : inner ℝ (eM.symmL ℝ y.1 (sM j.succ)) ν = 0 := by
      rw [← hframe_succ j, real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 _
    have hexp : inner ℝ (eM.symmL ℝ y.1 (sM j.succ)) ν = (GM *ᵥ fun k ↦ νc k) j.succ := by
      conv_lhs => rw [hexpand ν]
      rw [inner_sum]
      simp only [real_inner_smul_right, GM, Matrix.mulVec, dotProduct, Matrix.gram_apply, νc]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hexp.symm.trans horth
  set c : ℝ := (GM *ᵥ fun k ↦ νc k) 0
  have hGM_ν : (GM *ᵥ fun k ↦ νc k) = c • Pi.single 0 1 := by
    ext i; refine Fin.cases (by simp [c]) (fun j ↦ by simp [hGM_ν_succ j]) i
  have hinner_X_ν : inner ℝ X ν = c * Xc 0 := by
    rw [hinner_GM X ν, hGM_ν, Fin.sum_univ_succ]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
    exact mul_comm (Xc 0) c
  have hinner_ν_ν : c * νc 0 = 1 := by
    have h1 : inner ℝ ν ν = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_unitOutwardNormal, one_pow]
    rw [hinner_GM ν ν, hGM_ν, Fin.sum_univ_succ] at h1
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h1
    exact (mul_comm (νc 0) c).symm.trans h1
  have hνc0_neg : νc 0 < 0 := by
    have hout := (TauCeti.isOutwardPointing_iff_tangentCoordChange y.2 hy_extM ν).mp
      (isOutwardPointing_unitOutwardNormal y.2)
    have htriv : νc = tangentCoordChange (𝓡∂ (n + 1)) y.1 p.1 y.1 ν := by
      dsimp only [νc, eM]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hyM]; rfl
    rwa [htriv]
  have hc_neg : c < 0 := by nlinarith
  have hadj : GM.adjugate 0 0 * c = GM.det * νc 0 := by
    have hmul : (GM.adjugate * GM) *ᵥ (fun k ↦ νc k) = GM.adjugate *ᵥ (GM *ᵥ fun k ↦ νc k) :=
      (Matrix.mulVec_mulVec (fun k ↦ νc k) GM.adjugate GM).symm
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, hGM_ν,
      Matrix.mulVec_smul, Matrix.mulVec_single_one] at hmul
    have h0 := congrFun hmul 0
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h0; linarith
  have hadj00 : GM.adjugate 0 0 = GB.det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix GM 0 0]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub]
  have hdet_eq : GM.det = c ^ 2 * GB.det := by
    have h2 : c * (GM.adjugate 0 0 * c) = c * (GM.det * νc 0) := congrArg (c * ·) hadj
    rw [hadj00] at h2
    calc GM.det = GM.det * (c * νc 0) := by rw [hinner_ν_ν, mul_one]
      _ = c * (GM.det * νc 0) := by ring
      _ = c * (GB.det * c) := h2.symm
      _ = c ^ 2 * GB.det := by ring
  have hsqrt_eq : Real.sqrt GM.det = -c * Real.sqrt GB.det := by
    rw [hdet_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_neg hc_neg]
  change -Real.sqrt GM.det * Xc 0 = Real.sqrt GB.det * inner ℝ X ν
  rw [hsqrt_eq, hinner_X_ν]; ring

/-- Local `C^∞` unit-norm extension of `unitOutwardNormal` on `(chartAt _ x).source` around any
boundary point `x ∈ ∂M`. -/
theorem exists_local_contMDiffOn_unitOutwardNormal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ∃ N : (z : M) → TangentSpace (𝓡∂ (n + 1)) z,
      ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% N)
        (chartAt (EuclideanHalfSpace (n + 1)) x).source ∧
      (∀ z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source, ‖N z‖ = 1) ∧
      ∀ z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source,
        ∀ hz : z ∈ (𝓡∂ (n + 1)).boundary M, N z = unitOutwardNormal hz := by
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let U : Set M := (chartAt (EuclideanHalfSpace (n + 1)) x).source
  have hU_open : IsOpen U := (chartAt (EuclideanHalfSpace (n + 1)) x).open_source
  let U_raw : (z : M) → TangentSpace (𝓡∂ (n + 1)) z := fun z ↦
    ∑ k : Fin (finrank ℝ (ESp n)),
      (Module.finBasis ℝ (ESp n) k 0) • chartDualFrame (I := 𝓡∂ (n + 1)) x k z
  have hU_raw_inner {z : M} (hz : z ∈ U) (w : TangentSpace (𝓡∂ (n + 1)) z) :
      inner ℝ (U_raw z) w =
        ((trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ
          z w) 0 := by
    have hz_base : z ∈ (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hz
    let b := Module.finBasis ℝ (ESp n)
    have hw_exp : w = ∑ k, inner ℝ (chartDualFrame (I := 𝓡∂ (n + 1)) x k z) w •
        chartLocalFrame (I := 𝓡∂ (n + 1)) x k z :=
      (sum_inner_chartDualFrame_smul (I := 𝓡∂ (n + 1)) x hz w).1.symm
    conv_lhs => rw [hw_exp]
    simp only [U_raw, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_chartDualFrame (I := 𝓡∂ (n + 1)) x hz, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hlin : ((trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ
        z w) = ∑ k, inner ℝ (chartDualFrame (I := 𝓡∂ (n + 1)) x k z) w • b k := by
      conv_lhs => rw [hw_exp]
      simp only [map_sum, map_smul, chartLocalFrame_def]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _
        (TauCeti.Manifold.continuousLinearMapAt_localFrame b hz_base k)
    rw [hlin]
    change ∑ k, inner ℝ (chartDualFrame (I := 𝓡∂ (n + 1)) x k z) w * (b k).ofLp 0 =
      (∑ k, inner ℝ (chartDualFrame (I := 𝓡∂ (n + 1)) x k z) w • b k).ofLp 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hU_raw_ne {z : M} (hz : z ∈ U) : U_raw z ≠ 0 := fun h0 ↦ by
    have hz_base : z ∈ (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hz
    have h1 := hU_raw_inner hz
      ((trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).symmL ℝ z
        (EuclideanSpace.single 0 1))
    rw [h0, inner_zero_left,
      (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt_symmL
        hz_base] at h1
    simp at h1
  have hU_raw_md : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% U_raw) U := fun z hz ↦ by
    have hz_base : z ∈ (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hz
    exact (ContMDiffAt.sum_section fun k _ ↦ contMDiffAt_const.smul_section
      (contMDiffAt_chartDualFrame (I := 𝓡∂ (n + 1)) (n := ∞) x hz_base k)).contMDiffWithinAt
  let N : (z : M) → TangentSpace (𝓡∂ (n + 1)) z := fun z ↦ -(‖U_raw z‖⁻¹ • U_raw z)
  have hN_md : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% N) U := fun z hz ↦ by
    have hU_at := (hU_raw_md z hz).contMDiffAt (hU_open.mem_nhds hz)
    have hsq : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun w ↦ inner ℝ (U_raw w) (U_raw w)) z :=
      ContMDiffAt.inner_bundle (IB := 𝓡∂ (n + 1)) (F := ESp n)
        (E := fun w : M ↦ TangentSpace (𝓡∂ (n + 1)) w) (b := id) hU_at hU_at
    have hne_sq : inner ℝ (U_raw z) (U_raw z) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff]
      exact hU_raw_ne hz
    have hnorm : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun w ↦ ‖U_raw w‖) z := by
      simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
        (Real.contDiffAt_sqrt hne_sq).comp_contMDiffAt (f := fun w ↦ inner ℝ (U_raw w) (U_raw w))
          hsq
    exact ((((hnorm.inv₀ (norm_ne_zero_iff.mpr (hU_raw_ne hz))).neg).smul_section
      hU_at).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [N, neg_smul])).contMDiffWithinAt
  refine ⟨N, hN_md, fun z hz ↦ ?_, fun z hz hzb ↦ ?_⟩
  · simp [N, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hU_raw_ne hz))]
  · refine eq_unitOutwardNormal_of_isUnitOutwardNormal hzb
      ((isUnitOutwardNormal_iff hzb (N z)).mpr ⟨?_, ?_, fun u ↦ ?_⟩)
    · simp [N, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hU_raw_ne hz))]
    · have hz_ext : z ∈ (extChartAt (𝓡∂ (n + 1)) x).source := by rwa [extChartAt_source]
      rw [TauCeti.isOutwardPointing_iff_tangentCoordChange hzb hz_ext]
      have htriv : tangentCoordChange (𝓡∂ (n + 1)) z x z (N z) =
          (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ
            z (N z) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz]; rfl
      rw [htriv, ← hU_raw_inner hz (N z)]
      have hpos : 0 < ‖U_raw z‖ := norm_pos_iff.mpr (hU_raw_ne hz)
      have hval : inner ℝ (U_raw z) (N z) = -‖U_raw z‖ := by
        simp only [N, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      linarith
    · let zb : ↥((𝓡∂ (n + 1)).boundary M) := ⟨z, hzb⟩
      let xb : ↥((𝓡∂ (n + 1)).boundary M) := ⟨x, hx⟩
      have hz_extB : zb ∈ (extChartAt (𝓡 n) xb).source := by
        rw [extChartAt_source, TauCeti.boundaryChartedSpace_chartAt_source M xb, mem_preimage]
        exact hz
      have htc : tangentCoordChange (𝓡∂ (n + 1)) z x z
            (TauCeti.euclideanHalfSpaceBoundaryParam n u) =
          TauCeti.euclideanHalfSpaceBoundaryParam n (tangentCoordChange (𝓡 n) zb xb zb u) :=
        ContinuousLinearMap.ext_iff.mp (TauCeti.tangentCoordChange_boundaryParam (n := n) (M := M)
          (mem_extChartAt_source (I := 𝓡 n) zb) hz_extB) u
      have hd0 : ((trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) x).continuousLinearMapAt ℝ
          z (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M)
            ⟨z, hzb⟩ u)) 0 = 0 := by
        rw [TauCeti.mfderiv_subtypeVal_boundary (M := M) ⟨z, hzb⟩,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hz]
        change (tangentCoordChange (𝓡∂ (n + 1)) z x z
          (TauCeti.euclideanHalfSpaceBoundaryParam n u)) 0 = 0
        rw [htc, TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero]
      simp only [N, inner_neg_left, real_inner_smul_left, hU_raw_inner hz, hd0, mul_zero, neg_zero]

/-- As a section of `TangentBundle (𝓡∂ (n + 1)) M` along `Subtype.val : ∂M → M`, the unit outward
normal `y ↦ unitOutwardNormal y.2` is `C^∞` on `∂M`. -/
theorem contMDiff_unitOutwardNormal :
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)).tangent ∞
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        TotalSpace.mk' (ESp n) y.1 (unitOutwardNormal y.2)) := fun y ↦ by
  obtain ⟨N, hN_md, -, hN_eq⟩ := exists_local_contMDiffOn_unitOutwardNormal y.2
  have hsub : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) :=
    (TauCeti.isImmersion_subtypeVal_boundary (n := n) (k := ∞) M).contMDiff
  have hU_nhds : (chartAt (EuclideanHalfSpace (n + 1)) y.1).source ∈ 𝓝 y.1 :=
    (chartAt (EuclideanHalfSpace (n + 1)) y.1).open_source.mem_nhds (mem_chart_source _ y.1)
  refine (((hN_md y.1 (mem_chart_source _ y.1)).contMDiffAt hU_nhds).comp y
    (hsub y)).congr_of_eventuallyEq ?_
  filter_upwards [hsub.continuous.continuousAt.preimage_mem_nhds hU_nhds] with q hq
  exact congrArg (TotalSpace.mk' (ESp n) q.1) (hN_eq q.1 hq q.2).symm

private lemma integral_divergence_eq_boundary_of_tsupport_subset_boundaryChart
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [LindelofSpace ↥((𝓡∂ (n + 1)).boundary M)]
    (p : ↥((𝓡∂ (n + 1)).boundary M)) {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X))
    (hK : IsCompact (tsupport (α := ESp n) X))
    (hKs : tsupport (α := ESp n) X ⊆ (chartAt (EuclideanHalfSpace (n + 1)) p.1).source) :
    ∫ x, divergence (𝓡∂ (n + 1)) X x
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M), inner ℝ (X y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsContinuousRiemannianBundle (ESp n) (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by norm_num; infer_instance
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  set α : M := p.1; set φ := extChartAt (𝓡∂ (n + 1)) α; set ψ := extChartAt (𝓡 n) p
  have hKs' : tsupport (α := ESp n) X ⊆ φ.source := by rwa [extChartAt_source]
  set K_E := φ '' tsupport (α := ESp n) X
  have hKc : IsCompact K_E := hK.image_of_continuousOn (continuousOn_extChartAt α |>.mono hKs')
  have him : K_E ⊆ φ.target := (image_mono hKs').trans φ.image_source_eq_target.subset
  have hcoeff_md (k : Fin (finrank ℝ (ESp n))) : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1
      (fun x ↦ TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α x *
        (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff
          (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k x (X x))
      (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
    let t := trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α
    have h1 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ) 1
        (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α)
        (chartAt (EuclideanHalfSpace (n + 1)) α).source :=
      (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡∂ (n + 1)) (n := ∞) α).of_le (by simp)
    have h2 := contMDiffOn_baseSet_localFrameCoeff (I := 𝓡∂ (n + 1)) (e := t) (finBasis ℝ (ESp n))
      (k := 1) hX.contMDiffOn k
    have hbase : t.baseSet = (chartAt (EuclideanHalfSpace (n + 1)) α).source :=
      TangentBundle.trivializationAt_baseSet α
    rw [← hbase] at h1 ⊢; exact h1.mul h2
  let g (k : Fin (finrank ℝ (ESp n))) : ESp n → ℝ := fun z ↦
    TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) *
      (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).localFrameCoeff
        (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k (φ.symm z) (X (φ.symm z))
  have hg_cd (k) : ContDiffOn ℝ 1 (g k) φ.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hcoeff_md k).comp (contMDiffOn_extChartAt_symm α) fun z hz ↦ by
      rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target hz
  let F (k : Fin (finrank ℝ (ESp n))) : ESp n → ℝ := φ.target.indicator (g k)
  have hF_notMem (k) {z : ESp n} (hz : z ∉ K_E) : F k z = 0 := by
    dsimp only [F]
    by_cases ht : z ∈ φ.target
    · rw [indicator_of_mem ht]
      have hnot : φ.symm z ∉ tsupport (α := ESp n) X := fun h ↦
        hz ⟨φ.symm z, h, φ.right_inv ht⟩
      have h0 : X (φ.symm z) = 0 := image_eq_zero_of_notMem_tsupport (α := ESp n) hnot
      simp [g, h0]
    · exact indicator_of_notMem ht _
  have hF_ev0 (k) {z : ESp n} (hz : z ∉ K_E) : F k =ᶠ[𝓝 z] 0 :=
    Eventually.mono (hKc.isClosed.isOpen_compl.mem_nhds hz) fun _ hw ↦ hF_notMem k hw
  have hF_contOn (k) : ContinuousOn (F k) {z : ESp n | 0 ≤ z 0} := fun z _ ↦ by
    by_cases ht : z ∈ φ.target
    · have hnhds : φ.target ∈ 𝓝[{w : ESp n | 0 ≤ w 0}] z := by
        rw [← range_modelWithCornersEuclideanHalfSpace]
        exact extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ (n + 1)) ht
      exact (((hg_cd k).continuousOn z ht).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw _) (indicator_of_mem ht _)
    · exact (continuousAt_const.congr (hF_ev0 k fun h ↦ ht (him h)).symm).continuousWithinAt
  have hopen_target_pos : IsOpen (φ.target ∩ {z : ESp n | 0 < z 0}) := by
    rw [isOpen_iff_mem_nhds]; rintro z ⟨ht, hz0⟩
    set y := φ.symm z; have hy_ext := φ.map_target ht; have hzy : φ y = z := φ.right_inv ht
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint y := by
      rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) α)
        (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])]
      exact (congrArg (fun w : ESp n ↦ w 0) hzy).symm ▸ mem_ofPred.mp hz0
    exact Filter.inter_mem (hzy ▸
      TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
        (k := 1) one_ne_zero α hy_ext hint) ((isOpen_pos_coord' n).mem_nhds hz0)
  have hF_cd_pos (k) : ContDiffOn ℝ 1 (F k) {z : ESp n | 0 < z 0} := fun z hz ↦ by
    by_cases ht : z ∈ φ.target
    · have hnhds := hopen_target_pos.mem_nhds ⟨ht, hz⟩
      exact ((((hg_cd k).mono inter_subset_left).contDiffAt hnhds).congr_of_eventuallyEq
        (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw.1 _)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hF_ev0 k fun h ↦ ht (him h))).contDiffWithinAt
  have hF_int_vol (k) (v : ESp n) : IntegrableOn (fun z ↦ fderiv ℝ (F k) z v)
      {z : ESp n | 0 < z 0} volume := by
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn
      (((hg_cd k).continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target α) le_rfl).mono him)
    refine Integrable.mono'
      ((integrableOn_const (C := max B 0 * ‖v‖) (hs := hKc.measure_lt_top.ne)).integrable_indicator
        hKc.measurableSet |>.mono_measure Measure.restrict_le_self)
      (((hF_cd_pos k).continuousOn_fderiv_of_isOpen (isOpen_pos_coord' n) le_rfl).clm_apply
        continuousOn_const |>.aestronglyMeasurable (isOpen_pos_coord' n).measurableSet) ?_
    filter_upwards [ae_restrict_mem (isOpen_pos_coord' n).measurableSet] with z hz
    by_cases hzK : z ∈ K_E
    · rw [indicator_of_mem hzK]
      have ht := him hzK; have hnhds := hopen_target_pos.mem_nhds ⟨ht, hz⟩
      rw [Filter.EventuallyEq.fderiv_eq (Eventually.mono hnhds fun _ hw ↦ indicator_of_mem hw.1 _),
        ← fderivWithin_eq_fderiv (uniqueDiffOn_extChartAt_target α z ht)
          (((hg_cd k).mono inter_subset_left).contDiffAt hnhds |>.differentiableAt one_ne_zero)]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((hB z hzK).trans (le_max_left B 0)) (norm_nonneg v))
    · rw [indicator_of_notMem hzK, (hF_ev0 k hzK).fderiv_eq]; simp
  let bM := (Module.finBasis ℝ (ESp n)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)))
  let sM := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let cM : ℝ := |(sM.det bM)⁻¹|
  have hcM_pos : 0 < cM := abs_pos.mpr (inv_ne_zero (sM.isUnit_det bM).ne_zero)
  have hF_int (k) (v : ESp n) : IntegrableOn (fun z ↦ fderiv ℝ (F k) z v)
      {z : ESp n | 0 < z 0} (finBasis ℝ (ESp n)).addHaar := by
    rw [IntegrableOn, addHaar_finBasis_eq_smul_volume (n + 1), Measure.restrict_smul]
    exact (hF_int_vol k v).smul_measure ENNReal.ofReal_ne_top
  have hmem_bd {x : M} (hx : x ∈ φ.source) : x ∈ (𝓡∂ (n + 1)).boundary M ↔ (φ x) 0 = 0 := by
    simpa [φ, extChartAt_coe, modelWithCornersEuclideanHalfSpace_toFun] using
      TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
        (e := chartAt (EuclideanHalfSpace (n + 1)) α)
        (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])
  set s_int := (chartAt (EuclideanHalfSpace (n + 1)) α).source \ (𝓡∂ (n + 1)).boundary M
  have hs_int_meas : MeasurableSet s_int :=
    (chartAt (EuclideanHalfSpace (n + 1)) α).open_source.measurableSet.diff
      ((𝓡∂ (n + 1)).isClosed_boundary one_ne_zero).measurableSet
  have him_int : φ '' s_int = φ.target ∩ {z : ESp n | 0 < z 0} := by
    ext z; refine ⟨?_, fun ⟨ht, hz0⟩ ↦ ⟨φ.symm z, ⟨(by
      rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target ht), fun hxb ↦ by
        have h0 := (hmem_bd (φ.map_target ht)).mp hxb
        rw [φ.right_inv ht] at h0; linarith [mem_ofPred.mp hz0]⟩, φ.right_inv ht⟩⟩
    rintro ⟨x, ⟨hxs, hxb⟩, rfl⟩; have hx' : x ∈ φ.source := by rwa [extChartAt_source]
    have hnonneg : 0 ≤ (φ x) 0 := by
      have hm := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) α (φ.map_source hx')
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    exact ⟨φ.map_source hx', lt_of_le_of_ne hnonneg fun h0 ↦ hxb ((hmem_bd hx').mpr h0.symm)⟩
  have hLHS₁ : ∫ x, divergence (𝓡∂ (n + 1)) X x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      cM * ∑ k, -(finBasis ℝ (ESp n) k 0) * ∫ y : EuclideanSpace ℝ (Fin n),
        F k (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := (chartAt (EuclideanHalfSpace (n + 1)) α).source) fun _ hx ↦
            divergence_eq_zero_of_notMem_tsupport (𝓡∂ (n + 1)) fun h ↦ hx (hKs h),
      ← setIntegral_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
        (riemannianVolume_boundary_eq_zero (n := n) (M := M)))),
      TauCeti.setIntegral_riemannianVolume_of_subset sdiff_subset hs_int_meas, him_int]
    simp_rw [smul_eq_mul]
    have hcongr : ∀ z ∈ φ.target ∩ {z : ESp n | 0 < z 0},
        chartVolumeDensity (I := 𝓡∂ (n + 1)) α (φ.symm z) * divergence (𝓡∂ (n + 1)) X (φ.symm z) =
          ∑ k, fderiv ℝ (F k) z (finBasis ℝ (ESp n) k) := fun z hz ↦ by
      have hy : φ.symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
        rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact φ.map_target hz.1
      rw [TauCeti.chartVolumeDensity_mul_divergence α
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)
          ((hX _).mdifferentiableAt one_ne_zero)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hr : range (𝓡∂ (n + 1)) ∈ 𝓝 z := Filter.mem_of_superset
        ((isOpen_pos_coord' n).mem_nhds hz.2) fun _ hw ↦
          (range_modelWithCornersEuclideanHalfSpace (n + 1)).symm ▸ le_of_lt (mem_ofPred.mp hw)
      have hf_md := (((hcoeff_md k).contMDiffAt
        ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.mem_nhds hy)).mdifferentiableAt
        one_ne_zero)
      have hmv := mvfderiv_comp_apply_of_eq z hf_md
        ((mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (n + 1)) hz.1).mdifferentiableAt hr) rfl
        (finBasis ℝ (ESp n) k)
      rw [mvfderiv_eq_fderiv] at hmv
      rw [chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy,
        φ.right_inv hz.1, mfderivWithin_of_mem_nhds hr]
      refine (show _ = fderiv ℝ (g k) z (finBasis ℝ (ESp n) k) from hmv.symm).trans ?_
      have hev : g k =ᶠ[𝓝 z] F k :=
        Eventually.mono (hopen_target_pos.mem_nhds hz) fun _ hw ↦
          (indicator_of_mem hw.1 (g k)).symm
      exact congrArg (· (finBasis ℝ (ESp n) k)) (hev.fderiv_eq (𝕜 := ℝ))
    rw [setIntegral_congr_fun hopen_target_pos.measurableSet hcongr,
      ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (isOpen_pos_coord' n).measurableSet.nullMeasurableSet inter_subset_right
        (Eventually.of_forall fun _ hz ↦ Finset.sum_eq_zero fun k _ ↦ by
          rw [(hF_ev0 k fun hKmem ↦ hz.2 ⟨him hKmem, hz.1⟩).fderiv_eq]; simp),
      integral_finsetSum _ fun k _ ↦ hF_int k (finBasis ℝ (ESp n) k)]
    have hpull_k (k) : ∫ z in {z : ESp n | 0 < z 0}, fderiv ℝ (F k) z (finBasis ℝ (ESp n) k)
        ∂(finBasis ℝ (ESp n)).addHaar =
        cM * (-(finBasis ℝ (ESp n) k 0) * ∫ y : EuclideanSpace ℝ (Fin n),
          F k (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume) := by
      rw [addHaar_finBasis_eq_smul_volume (n + 1), Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal hcM_pos.le, smul_eq_mul,
        integral_fderiv_halfSpace_eq_neg_boundary (hF_contOn k)
          (HasCompactSupport.intro hKc fun _ ↦ hF_notMem k)
          (fun _ hz ↦ ((hF_cd_pos k).contDiffAt
            ((isOpen_pos_coord' n).mem_nhds hz)).differentiableAt one_ne_zero)
          _ (hF_int_vol k _)]
    simp_rw [hpull_k, ← Finset.mul_sum]
  let bB := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))
  let sB := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let cB : ℝ := |(sB.det bB)⁻¹|
  have hcB_pos : 0 < cB := abs_pos.mpr (inv_ne_zero (sB.isUnit_det bB).ne_zero)
  have hF_bd_int (k) : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ F k (TauCeti.euclideanHalfSpaceBoundaryParam n y))
      volume :=
    ((hF_contOn k).comp_continuous (TauCeti.euclideanHalfSpaceBoundaryParam n).continuous
      fun _ ↦ by simp).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hKc.image (TauCeti.euclideanHalfSpaceBoundaryProj n).continuous)
        fun y hy ↦ hF_notMem k fun hmem ↦ hy ⟨TauCeti.euclideanHalfSpaceBoundaryParam n y, hmem,
          TauCeti.euclideanHalfSpaceBoundaryProj_param y⟩)
  have hsum_bd : cM * ∑ k, -(finBasis ℝ (ESp n) k 0) * ∫ y : EuclideanSpace ℝ (Fin n),
        F k (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin n), (∑ k, (-cM * (finBasis ℝ (ESp n) k 0)) *
        F k (TauCeti.euclideanHalfSpaceBoundaryParam n y)) ∂volume := by
    rw [Finset.mul_sum]
    have hpull (k) : cM * (-(finBasis ℝ (ESp n) k 0) * ∫ y : EuclideanSpace ℝ (Fin n),
          F k (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume) =
        ∫ y : EuclideanSpace ℝ (Fin n), (-cM * (finBasis ℝ (ESp n) k 0)) *
          F k (TauCeti.euclideanHalfSpaceBoundaryParam n y) ∂volume := by
      rw [integral_const_mul]; ring
    simp_rw [hpull]
    exact (integral_finsetSum _ fun k _ ↦ (hF_bd_int k).const_mul _).symm
  have hpt_target : ∀ y ∈ ψ.target, (∑ k, (-cM * (finBasis ℝ (ESp n) k 0)) *
        F k (TauCeti.euclideanHalfSpaceBoundaryParam n y)) =
        cB * TauCeti.chartVolumeDensity (I := 𝓡 n) p (ψ.symm y) *
          inner ℝ (X (ψ.symm y).1) (unitOutwardNormal (ψ.symm y).2) := fun y hy ↦ by
    set z : ESp n := TauCeti.euclideanHalfSpaceBoundaryParam n y
    have hz_target : z ∈ φ.target := (TauCeti.boundaryParam_mem_extChartAt_target_iff p y).mpr hy
    let q : ↥((𝓡∂ (n + 1)).boundary M) := ψ.symm y
    have hq_src : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by
      rw [← extChartAt_source (I := 𝓡 n)]; exact ψ.map_target hy
    have hqM_src : q.1 ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source := by
      rwa [TauCeti.boundaryChartedSpace_chartAt_source M p, mem_preimage] at hq_src
    have hqM_base : q.1 ∈ (trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hqM_src
    have hφ_symm : φ.symm z = q.1 := by
      have hy_chart : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).target := by
        simpa [ψ, extChartAt_target] using hy
      have hz_chart : EuclideanHalfSpace.boundaryParam n y ∈
          (chartAt (EuclideanHalfSpace (n + 1)) α).target := by
        rwa [TauCeti.boundaryChartedSpace_chartAt_target M p, mem_preimage] at hy_chart
      change (chartAt (EuclideanHalfSpace (n + 1)) α).symm ((𝓡∂ (n + 1)).symm z) =
        ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm ((𝓡 n).symm y)).1
      rw [EuclideanHalfSpace.modelWithCornersEuclideanHalfSpace_symm_boundaryParam y]
      exact (TauCeti.boundaryChartedSpace_chartAt_symm_apply M p hz_chart).symm
    let tr := trivializationAt (ESp n) (TangentSpace (𝓡∂ (n + 1))) α
    have hcoeff_sum : ∑ k, (finBasis ℝ (ESp n) k 0) *
        tr.localFrameCoeff (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k q.1 (X q.1) =
        (tr.continuousLinearMapAt ℝ q.1 (X q.1)) 0 := by
      have hrepr (k) : tr.localFrameCoeff (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k q.1 (X q.1) =
          (finBasis ℝ (ESp n)).repr (tr.continuousLinearMapAt ℝ q.1 (X q.1)) k := by
        rw [tr.localFrameCoeff_eq_coeff (s := X) hqM_base,
          tr.continuousLinearMapAt_apply_of_mem ℝ hqM_base]
      simp_rw [hrepr]
      rw [← congrArg (fun v : ESp n ↦ v.ofLp 0) ((finBasis ℝ (ESp n)).sum_repr
        (tr.continuousLinearMapAt ℝ q.1 (X q.1)))]
      change ∑ k, (finBasis ℝ (ESp n) k).ofLp 0 * _ = (∑ k, _ • finBasis ℝ (ESp n) k).ofLp 0
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hF_eval (k) : F k z = TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α q.1 *
        tr.localFrameCoeff (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k q.1 (X q.1) := by
      simp only [F, g, indicator_of_mem hz_target]; rw [hφ_symm]
    change (∑ k, (-cM * (finBasis ℝ (ESp n) k 0)) * F k z) = _
    simp_rw [hF_eval]
    have hfactor : ∑ k, (-cM * (finBasis ℝ (ESp n) k 0)) *
        (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α q.1 *
          tr.localFrameCoeff (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k q.1 (X q.1)) =
        -(cM * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) α q.1) *
          ∑ k, (finBasis ℝ (ESp n) k 0) *
            tr.localFrameCoeff (𝓡∂ (n + 1)) (finBasis ℝ (ESp n)) k q.1 (X q.1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, hcoeff_sum,
      ← stdVolumeDensity_eq_abs_det_mul_chartVolumeDensity (I := 𝓡∂ (n + 1)) α q.1 hqM_src,
      neg_stdDensity_mul_coord_zero_eq_boundary_stdDensity_mul_inner p q hq_src (X q.1),
      stdVolumeDensity_eq_abs_det_mul_chartVolumeDensity (I := 𝓡 n) p q hq_src]
  have hoff_target : ∀ y ∉ ψ.target, (∑ k, (-cM * (finBasis ℝ (ESp n) k 0)) *
      F k (TauCeti.euclideanHalfSpaceBoundaryParam n y)) = 0 := fun y hy ↦ by
    have hz_not : TauCeti.euclideanHalfSpaceBoundaryParam n y ∉ φ.target := fun hz ↦
      hy ((TauCeti.boundaryParam_mem_extChartAt_target_iff p y).mp hz)
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [F, indicator_of_notMem hz_not]
  have hRHS : ∫ q : ↥((𝓡∂ (n + 1)).boundary M), inner ℝ (X q.1) (unitOutwardNormal q.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      ∫ y in ψ.target, cB * TauCeti.chartVolumeDensity (I := 𝓡 n) p (ψ.symm y) *
        inner ℝ (X (ψ.symm y).1) (unitOutwardNormal (ψ.symm y).2) ∂volume := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := (chartAt (EuclideanSpace ℝ (Fin n)) p).source) fun q hq ↦ by
            have hqM : q.1 ∉ (chartAt (EuclideanHalfSpace (n + 1)) α).source := fun h ↦
              hq (by rwa [TauCeti.boundaryChartedSpace_chartAt_source M p, mem_preimage])
            have hX0 : X q.1 = 0 :=
              image_eq_zero_of_notMem_tsupport (α := ESp n) fun h ↦ hqM (hKs h)
            rw [hX0, inner_zero_left],
      TauCeti.setIntegral_riemannianVolume_of_subset subset_rfl
        (chartAt (EuclideanSpace ℝ (Fin n)) p).open_source.measurableSet,
      show extChartAt (𝓡 n) p '' (chartAt (EuclideanSpace ℝ (Fin n)) p).source = ψ.target by
        rw [← extChartAt_source (I := 𝓡 n), ψ.image_source_eq_target],
      addHaar_finBasis_eq_smul_volume n, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hcB_pos.le]
    simp only [smul_eq_mul, ← integral_const_mul, mul_assoc]; rfl
  rw [hLHS₁, hsum_bd, ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff_target,
    setIntegral_congr_fun (isOpen_extChartAt_target p).measurableSet hpt_target, hRHS]

/-- **Orientation-free Riemannian divergence theorem with nonzero boundary flux**: for every `C¹`
vector field `X` on a compact smooth Riemannian `(n + 1)`-manifold `M` with boundary modeled on
`𝓡∂ (n + 1)`, `∫_M div X dV = ∫_{∂M} ⟪X, ν⟫ dσ`. -/
theorem integral_divergence_eq_integral_boundary_inner [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X)) :
    ∫ x, divergence (𝓡∂ (n + 1)) X x
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M), inner ℝ (X y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  classical
  let _ : IsContinuousRiemannianBundle (ESp n) (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hbd_closed : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary one_ne_zero
  let U : M → Set M := fun i ↦
    if i ∈ (𝓡∂ (n + 1)).boundary M then (chartAt (EuclideanHalfSpace (n + 1)) i).source
    else (chartAt (EuclideanHalfSpace (n + 1)) i).source \ (𝓡∂ (n + 1)).boundary M
  have hU_open (i : M) : IsOpen (U i) := by
    dsimp only [U]; split_ifs
    · exact (chartAt (EuclideanHalfSpace (n + 1)) i).open_source
    · exact (chartAt (EuclideanHalfSpace (n + 1)) i).open_source.sdiff hbd_closed
  have hU_cov : (univ : Set M) ⊆ ⋃ i, U i := fun x _ ↦ mem_iUnion_of_mem x (by
    dsimp only [U]; split_ifs with hx
    · exact mem_chart_source _ x
    · exact ⟨mem_chart_source _ x, hx⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1)) isClosed_univ U
    hU_open hU_cov
  have hc : HasCompactSupport (β := ESp n) X := (isClosed_tsupport (α := ESp n) X).isCompact
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  set s := hfin.toFinset
  have hY (i : M) : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (fun x ↦ ρ i x • X x)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have hK (i : M) : IsCompact (tsupport (α := ESp n) (fun x ↦ ρ i x • X x)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hsumX (x : M) : X x = ∑ i ∈ s, ρ i x • X x := by
    by_cases hx : X x = 0
    · simp [hx]
    · rw [← Finset.sum_smul, ρ.sum_finsupport' x (mem_univ x) fun i hi ↦ hfin.mem_toFinset.mpr
        ⟨x, subset_tsupport (ρ i) (by simpa [SmoothPartitionOfUnity.mem_finsupport] using hi),
          subset_tsupport (α := ESp n) X hx⟩, one_smul]
  have hdiv (x : M) : divergence (𝓡∂ (n + 1)) X x =
      ∑ i ∈ s, divergence (𝓡∂ (n + 1)) (fun x ↦ ρ i x • X x) x := by
    rw [← divergence_finsetSum (𝓡∂ (n + 1)) s _ x fun i _ ↦
      (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (divergence (𝓡∂ (n + 1)) · x) (funext hsumX)
  have hsub_md : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) 1 (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) :=
    (TauCeti.isImmersion_subtypeVal_boundary (n := n) (k := 1) M).contMDiff
  have hbd_int (i : M) : Integrable
      (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ inner ℝ (ρ i y.1 • X y.1) (unitOutwardNormal y.2))
      (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) :=
    (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (n := (0 : ℕ∞ω)) (F := ESp n)
      (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) (b := Subtype.val)
      (((hY i).comp hsub_md).of_le (by simp))
      (contMDiff_unitOutwardNormal.of_le (by simp))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbd_sum (y : ↥((𝓡∂ (n + 1)).boundary M)) : inner ℝ (X y.1) (unitOutwardNormal y.2) =
      ∑ i ∈ s, inner ℝ (ρ i y.1 • X y.1) (unitOutwardNormal y.2) := by
    conv_lhs => rw [hsumX y.1]
    rw [sum_inner]
  rw [integral_congr_ae (Eventually.of_forall hdiv),
    integral_finsetSum s fun i _ ↦ integrable_divergence (hY i) (hK i),
    integral_congr_ae (Eventually.of_forall hbd_sum), integral_finsetSum s fun i _ ↦ hbd_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ (𝓡∂ (n + 1)).boundary M
  · refine integral_divergence_eq_boundary_of_tsupport_subset_boundaryChart ⟨i, hi⟩ (hY i) (hK i)
      fun x hx ↦ ?_
    simpa only [U, ite_eq_left_iff.mpr fun h ↦ (h hi).elim] using
      (hρ i) (tsupport_smul_subset_left (ρ i) X hx)
  · have hsub_int : tsupport (α := ESp n) (fun x ↦ ρ i x • X x) ⊆
        (chartAt (EuclideanHalfSpace (n + 1)) i).source \ (𝓡∂ (n + 1)).boundary M := fun x hx ↦ by
      simpa only [U, ite_eq_right_iff.mpr fun h ↦ (hi h).elim] using
        (hρ i) (tsupport_smul_subset_left (ρ i) X hx)
    have hzero_bd : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, ρ i x • X x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport (α := ESp n) (f := fun x ↦ ρ i x • X x)
        fun hmem ↦ (hsub_int hmem).2 hx
    rw [integral_divergence_eq_zero_of_eq_zero_boundary (hY i) hzero_bd]
    exact (integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by simp [hzero_bd y.1 y.2])).symm

end BoundaryDivergenceTheorem

/-! ### 3. Green's Identities, Closed-Boundary Power Rule, and Harmonic Dirichlet Uniqueness -/

section GreenAndHarmonicRigidity

section GeneralConstancy

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]

/-- A differentiable function with vanishing gradient on a preconnected `C¹` Riemannian manifold
(with or without boundary) takes equal values at every pair of points. -/
theorem apply_eq_of_mgradient_eq_zero [PreconnectedSpace N] {v : N → ℝ}
    (hv : MDifferentiable I 𝓘(ℝ) v) (hgrad : ∀ x : N, mgradient I v x = 0) (x y : N) :
    v x = v y :=
  hv.apply_eq_of_mfderiv_eq_zero (fun z ↦ by
    ext w; apply (NormedSpace.fromTangentSpace (v z)).injective
    exact ContinuousLinearMap.ext_iff.mp (mgradient_eq_zero_iff.mp (hgrad z)) w) x y

/-- A differentiable function with vanishing gradient on a connected `C¹` Riemannian manifold is
constant. -/
theorem eq_const_of_mgradient_eq_zero [ConnectedSpace N] {v : N → ℝ}
    (hv : MDifferentiable I 𝓘(ℝ) v) (hgrad : ∀ x : N, mgradient I v x = 0) :
    ∃ c : ℝ, ∀ x : N, v x = c :=
  let ⟨x₀⟩ := (inferInstance : Nonempty N)
  ⟨v x₀, fun x ↦ apply_eq_of_mgradient_eq_zero hv hgrad x x₀⟩

/-- If `v` is `C¹` on a Lindelöf `C¹` Riemannian manifold with continuous metric and `‖∇v‖²` is
integrable with `∫ ‖∇v‖² dV = 0`, then `∇v = 0` everywhere. -/
theorem mgradient_eq_zero_of_integral_norm_sq_eq_zero
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N] {v : N → ℝ} (hv : ContMDiff I 𝓘(ℝ) 1 v)
    (hint : Integrable (fun x ↦ ‖mgradient I v x‖ ^ 2) (TauCeti.riemannianVolume I N))
    (h0 : ∫ x, ‖mgradient I v x‖ ^ 2 ∂TauCeti.riemannianVolume I N = 0) (x : N) :
    mgradient I v x = 0 := by
  have hg_cont : Continuous (fun z : N ↦ ‖mgradient I v z‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using continuous_inner_mgradient hv hv
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0
  by_contra hne
  have hx_pos : 0 < ‖mgradient I v x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  exact ((isOpen_lt continuous_const hg_cont).measure_pos (TauCeti.riemannianVolume I N)
    ⟨x, hx_pos⟩).ne' (measure_mono_null (fun _ (hz : 0 < ‖mgradient I v _‖ ^ 2) ↦ hz.ne')
    (ae_iff.mp hae))

/-- On a connected compact `C¹` Riemannian manifold (with or without boundary), any `C¹` function
with `∫ ‖∇v‖² dV = 0` is constant. -/
theorem eq_const_of_integral_norm_sq_mgradient_eq_zero
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
    {v : N → ℝ} (hv : ContMDiff I 𝓘(ℝ) 1 v)
    (h0 : ∫ x, ‖mgradient I v x‖ ^ 2 ∂TauCeti.riemannianVolume I N = 0) :
    ∃ c : ℝ, ∀ x : N, v x = c := by
  have hc : Continuous (fun z : N ↦ ‖mgradient I v z‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using continuous_inner_mgradient hv hv
  exact eq_const_of_mgradient_eq_zero (hv.mdifferentiable one_ne_zero)
    (mgradient_eq_zero_of_integral_norm_sq_eq_zero hv
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h0)

end GeneralConstancy

section BoundaryGreen

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma continuous_laplaceBeltrami_boundaryDiv {v : M → ℝ}
    (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) : Continuous (laplaceBeltrami (𝓡∂ (n + 1)) v) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [show laplaceBeltrami (𝓡∂ (n + 1)) v = divergence (𝓡∂ (n + 1)) (mgradient (𝓡∂ (n + 1)) v)
    from funext (laplaceBeltrami_def _ _)]
  exact (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
    (by simpa using contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))).continuous

/-- On the closed boundary manifold `∂M` of compact `M`, `∫_{∂M} Δ_{∂M} ψ dσ = 0` for
`ψ ∈ C²(∂M)`. -/
theorem integral_boundary_laplaceBeltrami_eq_zero
    {ψ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ψ) :
    ∫ y, laplaceBeltrami (𝓡 n) ψ y
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) = 0 :=
  integral_laplaceBeltrami_eq_zero hψ (HasCompactSupport.of_compactSpace _)

/-- **Closed-manifold Green's first identity on `∂M`**: for `φ ∈ C¹(∂M)` and `ψ ∈ C²(∂M)`,
`∫_{∂M} φ Δ_{∂M} ψ dσ = -∫_{∂M} ⟪∇_{∂M} φ, ∇_{∂M} ψ⟫ dσ`. -/
theorem integral_boundary_mul_laplaceBeltrami {φ ψ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ψ) :
    ∫ y, φ y * laplaceBeltrami (𝓡 n) ψ y
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      -∫ y, inner ℝ (mgradient (𝓡 n) φ y) (mgradient (𝓡 n) ψ y)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) :=
  integral_mul_laplaceBeltrami hφ (HasCompactSupport.of_compactSpace _) hψ

/-- **Closed-manifold Green's second identity on `∂M`**: for `φ, ψ ∈ C²(∂M)`,
`∫_{∂M} φ Δ_{∂M} ψ dσ = ∫_{∂M} (Δ_{∂M} φ) ψ dσ`. -/
theorem integral_boundary_mul_laplaceBeltrami_right_eq_left {φ ψ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 φ) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) 2 ψ) :
    ∫ y, φ y * laplaceBeltrami (𝓡 n) ψ y
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      ∫ y, laplaceBeltrami (𝓡 n) φ y * ψ y
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) :=
  integral_mul_laplaceBeltrami_right_eq_left hφ (HasCompactSupport.of_compactSpace _) hψ

/-- **Positive-power Green identity on `∂M`**: for strictly positive `f ∈ C²(∂M)` and `p : ℝ`,
`∫_{∂M} f^p Δ_{∂M} f dσ = -p ∫_{∂M} f^(p-1) ‖∇_{∂M} f‖² dσ`. -/
theorem integral_boundary_rpow_mul_laplaceBeltrami {f : ↥((𝓡∂ (n + 1)).boundary M) → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ) 2 f) (hf_pos : ∀ y, 0 < f y) (p : ℝ) :
    ∫ y, (f y) ^ p * laplaceBeltrami (𝓡 n) f y
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      -p * ∫ y, (f y) ^ (p - 1) * ‖mgradient (𝓡 n) f y‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary M) := IsManifold.of_le (n := ∞) (by simp)
  have hf_ne : ∀ y, f y ≠ 0 := fun y ↦ (hf_pos y).ne'
  rw [integral_boundary_mul_laplaceBeltrami ((hf.of_le (by norm_num)).rpow_const_of_ne hf_ne p) hf]
  have hpt (y : ↥((𝓡∂ (n + 1)).boundary M)) :
      inner ℝ (mgradient (𝓡 n) (fun z ↦ (f z) ^ p) y) (mgradient (𝓡 n) f y) =
        p * ((f y) ^ (p - 1) * ‖mgradient (𝓡 n) f y‖ ^ 2) := by
    have hgrad : mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ p) ∘ f) y =
        (p * (f y) ^ (p - 1)) • mgradient (𝓡 n) f y :=
      mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl (hf_ne y)))
        ((hf y).mdifferentiableAt (by norm_num))
    change inner ℝ (mgradient (𝓡 n) ((fun t : ℝ ↦ t ^ p) ∘ f) y) (mgradient (𝓡 n) f y) = _
    rw [hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, neg_mul]

/-- **Integration by parts for `divergence` with boundary flux**: for `u ∈ C¹(M)` and a `C¹` vector
field `X` on compact `M`, `∫ (u div X + du(X)) dV = ∫_{∂M} u ⟪X, ν⟫ dσ`. -/
theorem integral_mul_divergence_add_mvfderiv_eq_boundary {u : M → ℝ}
    {X : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u)
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% X)) :
    ∫ x, (u x * divergence (𝓡∂ (n + 1)) X x + mvfderiv (𝓡∂ (n + 1)) u x (X x))
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M), u y.1 * inner ℝ (X y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hL (x : M) : divergence (𝓡∂ (n + 1)) (u • X) x =
      u x * divergence (𝓡∂ (n + 1)) X x + mvfderiv (𝓡∂ (n + 1)) u x (X x) :=
    divergence_smul_function (𝓡∂ (n + 1)) u X x ((hu x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero)
  rw [← integral_congr_ae (Eventually.of_forall hL),
    integral_divergence_eq_integral_boundary_inner (hu.smul_section hX)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    real_inner_smul_left (X y.1) (unitOutwardNormal y.2) (u y.1))

/-- **Green's first identity with boundary flux**: for `u ∈ C¹(M)` and `v ∈ C²(M)` on compact `M`,
`∫_M (u Δv + ⟪∇u, ∇v⟫) dV = ∫_{∂M} u ⟪∇v, ν⟫ dσ`. -/
theorem integral_mul_laplaceBeltrami_add_inner_mgradient_eq_boundary {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x +
        inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x))
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simpa only [laplaceBeltrami_def, inner_mgradient] using
    integral_mul_divergence_add_mvfderiv_eq_boundary hu
      (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))

/-- **Green's first identity in separated form**:
`∫_M u Δv dV = ∫_{∂M} u ⟪∇v, ν⟫ dσ - ∫_M ⟪∇u, ∇v⟫ dV`. -/
theorem integral_mul_laplaceBeltrami_eq_boundary_sub {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, u x * laplaceBeltrami (𝓡∂ (n + 1)) v x
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) -
      ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hint1 : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (hu.continuous.mul (continuous_laplaceBeltrami_boundaryDiv hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
      (mgradient (𝓡∂ (n + 1)) v x)) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (continuous_inner_mgradient hu (hv.of_le (by norm_num))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_laplaceBeltrami_add_inner_mgradient_eq_boundary hu hv
  rw [integral_add hint1 hint2] at h; linarith

/-- **Green's second identity with boundary flux**: for `u, v ∈ C²(M)` on compact `M`,
`∫_M (u Δv - v Δu) dV = ∫_{∂M} (u ⟪∇v, ν⟫ - v ⟪∇u, ν⟫) dσ`. -/
theorem integral_mul_laplaceBeltrami_sub_eq_boundary {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, (u x * laplaceBeltrami (𝓡∂ (n + 1)) v x - v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        (u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) -
          v y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2))
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 v := hv.of_le (by norm_num)
  have hint_u : Integrable (fun x ↦ u x * laplaceBeltrami (𝓡∂ (n + 1)) v x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (hu1.continuous.mul (continuous_laplaceBeltrami_boundaryDiv hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_v : Integrable (fun x ↦ v x * laplaceBeltrami (𝓡∂ (n + 1)) u x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (hv1.continuous.mul (continuous_laplaceBeltrami_boundaryDiv hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_md := contMDiff_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero
  have hbd_int {f g : M → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 f)
      (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 g) : Integrable
        (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
          f y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) g y.1) (unitOutwardNormal y.2))
        (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) := by
    have hg_grad : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1 (T% (mgradient (𝓡∂ (n + 1)) g)) :=
      contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
    exact ((hf.comp hsub_md).continuous.mul (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1))
      (n := (0 : ℕ∞ω)) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) (b := Subtype.val)
      ((hg_grad.comp hsub_md).of_le (by simp))
      (contMDiff_unitOutwardNormal.of_le (by simp))).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm : ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) v x) (mgradient (𝓡∂ (n + 1)) u x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  rw [integral_sub hint_u hint_v, integral_sub (hbd_int hu1 hv) (hbd_int hv1 hu),
    integral_mul_laplaceBeltrami_eq_boundary_sub hu1 hv,
    integral_mul_laplaceBeltrami_eq_boundary_sub hv1 hu, hcomm]
  ring

/-- **Laplacian flux identity**: for `v ∈ C²(M)` on compact `M`, `∫_M Δv dV = ∫_{∂M} ⟪∇v, ν⟫ dσ`. -/
theorem integral_laplaceBeltrami_eq_boundary {v : M → ℝ} (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, laplaceBeltrami (𝓡∂ (n + 1)) v x
        ∂(@TauCeti.riemannianVolume _ _ _ _ _ _ (𝓡∂ (n + 1)) M _ _ _ _ _ _ _
          (IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := 𝓡∂ (n + 1)) (n := ∞))) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simpa only [laplaceBeltrami_def] using integral_divergence_eq_integral_boundary_inner
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))

/-- **Harmonic Dirichlet constancy**: on connected compact `M`, if `u ∈ C²(M)` satisfies `Δu = 0`
on `M` and `u|_{∂M}` is constant, then `u` is constant on `M`. -/
theorem eq_const_of_laplaceBeltrami_eq_zero_of_boundary_eq_const [ConnectedSpace M]
    {u : M → ℝ} (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u)
    (hΔ : ∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0)
    (hbd : ∃ c : ℝ, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = c) :
    ∃ c₀ : ℝ, ∀ x : M, u x = c₀ := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ (n + 1)) (n := ∞)
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hc⟩ := hbd
  set w : M → ℝ := fun x ↦ u x - c
  have hw : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 w := hu.sub contMDiff_const
  have hw_grad : mgradient (𝓡∂ (n + 1)) w = mgradient (𝓡∂ (n + 1)) u := by
    have heq : w = u + fun _ : M ↦ -c := by ext x; exact sub_eq_add_neg _ _
    rw [heq, mgradient_add ((hu.of_le (by norm_num)).mdifferentiable one_ne_zero)
      ((contMDiff_const (n := 1)).mdifferentiable one_ne_zero), mgradient_const, add_zero]
  have hw_Δ (x : M) : laplaceBeltrami (𝓡∂ (n + 1)) w x = 0 := by
    rw [laplaceBeltrami_def, hw_grad, ← laplaceBeltrami_def, hΔ x]
  have hgreen := integral_mul_laplaceBeltrami_of_eq_zero_boundary (hw.of_le (by norm_num)) hw
    fun x hx ↦ sub_eq_zero.mpr (hc x hx)
  simp only [hw_Δ, mul_zero, integral_zero, hw_grad, real_inner_self_eq_norm_sq] at hgreen
  exact eq_const_of_integral_norm_sq_mgradient_eq_zero (hu.of_le (by norm_num))
    (neg_eq_zero.mp hgreen.symm)

/-- **Harmonic constant boundary value principle**: if `∂M` is nonempty, `u ∈ C²(M)` satisfies
`Δu = 0` on connected compact `M`, and `u = c` on `∂M`, then `u x = c` for all `x ∈ M`. -/
theorem eq_of_laplaceBeltrami_eq_zero_of_boundary_eq_const [ConnectedSpace M]
    (hbd_ne : ((𝓡∂ (n + 1)).boundary M).Nonempty) {u : M → ℝ} {c : ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (hΔ : ∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u x = 0)
    (hc : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u x = c) (x : M) : u x = c := by
  obtain ⟨y₀, hy₀⟩ := hbd_ne
  obtain ⟨c₀, hc₀⟩ := eq_const_of_laplaceBeltrami_eq_zero_of_boundary_eq_const hu hΔ ⟨c, hc⟩
  rw [hc₀ x, ← hc₀ y₀, hc y₀ hy₀]

/-- **Dirichlet uniqueness for the Laplace–Beltrami operator**: on connected compact `M` with
nonempty boundary, two `C²` functions with equal Laplacians and equal boundary traces agree. -/
theorem eq_of_laplaceBeltrami_eq_of_boundary_eq [ConnectedSpace M]
    (hbd_ne : ((𝓡∂ (n + 1)).boundary M).Nonempty) {u₁ u₂ : M → ℝ}
    (hu₁ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u₁) (hu₂ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u₂)
    (hΔ : ∀ x : M, laplaceBeltrami (𝓡∂ (n + 1)) u₁ x = laplaceBeltrami (𝓡∂ (n + 1)) u₂ x)
    (hbd : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, u₁ x = u₂ x) : u₁ = u₂ := by
  let _ : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  ext x; refine sub_eq_zero.mp (eq_of_laplaceBeltrami_eq_zero_of_boundary_eq_const hbd_ne
    (hu₁.sub hu₂) (fun z ↦ ?_) (fun z hz ↦ sub_eq_zero.mpr (hbd z hz)) x)
  have hg : mgradient (𝓡∂ (n + 1)) (fun y ↦ u₁ y - u₂ y) =
      mgradient (𝓡∂ (n + 1)) u₁ - mgradient (𝓡∂ (n + 1)) u₂ := by
    have heq : (fun y ↦ u₁ y - u₂ y) = u₁ + (fun y ↦ -u₂ y) := by ext y; exact sub_eq_add_neg _ _
    rw [heq, mgradient_add ((hu₁.of_le (by norm_num)).mdifferentiable one_ne_zero)
      ((hu₂.neg.of_le (by norm_num)).mdifferentiable one_ne_zero)]
    change mgradient (𝓡∂ (n + 1)) u₁ + mgradient (𝓡∂ (n + 1)) (-u₂) = _
    ext y; simp only [Pi.add_apply, Pi.sub_apply, mgradient_neg, sub_eq_add_neg]
  have hu₁_md := (contMDiffAt_mgradient (n := 1) (hu₁ z)).mdifferentiableAt one_ne_zero
  have hu₂_md := (contMDiffAt_mgradient (n := 1) (hu₂ z)).mdifferentiableAt one_ne_zero
  have hcov := (leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOnUniv.sub hu₁_md hu₂_md
  rw [laplaceBeltrami_def, hg, divergence_def, hcov, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ← divergence_def, ← divergence_def, ← laplaceBeltrami_def, ← laplaceBeltrami_def, hΔ z,
    sub_self]

end BoundaryGreen

/-- The boundary `∂(FlatClosedBall n)` is `[Nontrivial]` for every `n : ℕ`, witnessed by the
antipodal standard basis vectors `± EuclideanSpace.single 0 1`. -/
instance instNontrivialBoundaryFlatClosedBall (n : ℕ) :
    Nontrivial ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hne₀ : ‖-e₀‖ = 1 := by rw [norm_neg, he₀]
  let pPos : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :=
    ⟨WithMetric.toWithMetric (flatClosedBallMetric n) ⟨e₀, mem_closedBall_zero_iff.mpr he₀.le⟩,
      by rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric]; exact he₀⟩
  let pNeg : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :=
    ⟨WithMetric.toWithMetric (flatClosedBallMetric n) ⟨-e₀, mem_closedBall_zero_iff.mpr hne₀.le⟩,
      by rw [mem_boundary_flatClosedBall_iff, flatClosedBallVal_toWithMetric]; exact hne₀⟩
  refine ⟨⟨pPos, pNeg, fun h ↦ ?_⟩⟩
  have hval : e₀ = -e₀ := by
    simpa [pPos, pNeg] using congrArg
      (fun q : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) ↦ flatClosedBallVal n q.1) h
  have h0 : ‖e₀ + e₀‖ = 0 := by rw [← sub_neg_eq_add, ← hval, sub_self, norm_zero]
  rw [← two_smul ℝ e₀, norm_smul, Real.norm_ofNat, he₀, mul_one] at h0; norm_num at h0

end GreenAndHarmonicRigidity

end TauCeti.Manifold

end
