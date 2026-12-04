/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticEdgeCases
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Complexification and Coordinate Ball Atlases

Provides Euclidean complexification helpers and finite `Metric.ball 0 5` coordinate atlases with
canonical squared partitions of unity `∑ i, (A.theta i x) ^ 2 = 1` on compact boundaryless smooth
manifolds.

## Main declarations

- `TauCeti.ofRealEucl`, `TauCeti.reEucl`, `TauCeti.imEucl`, `TauCeti.mkComplexEucl`
- `TauCeti.complexifyCLM`
- `TauCeti.stdBump`, `TauCeti.bumpPart`, `TauCeti.bumpTwo`, `TauCeti.bumpThree`,
  `TauCeti.bumpFour`, `TauCeti.bumpOuter`
- `TauCeti.BallAtlas`, `TauCeti.exists_ballAtlas_subset`
- `TauCeti.BallAtlas.transition`, `TauCeti.BallAtlas.pushFun`, `TauCeti.BallAtlas.theta`,
  `TauCeti.BallAtlas.thetaLoc`
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-! ### Complexification of Euclidean spaces and real operators -/

section EuclideanComplex

/-- Canonical inclusion `ℝʳ →L[ℝ] ℂʳ`. -/
def ofRealEucl (r : ℕ) : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℂ (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a ↦ (v a : ℂ)
      map_add' := fun u v ↦ by ext a; simp
      map_smul' := fun c v ↦ by ext a; simp [Complex.real_smul] }

/-- Coordinatewise real part `ℂʳ →L[ℝ] ℝʳ`. -/
def reEucl (r : ℕ) : EuclideanSpace ℂ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun a ↦ (w a).re
      map_add' := fun u v ↦ by ext a; simp
      map_smul' := fun c w ↦ by ext a; simp }

/-- Coordinatewise imaginary part `ℂʳ →L[ℝ] ℝʳ`. -/
def imEucl (r : ℕ) : EuclideanSpace ℂ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun a ↦ (w a).im
      map_add' := fun u v ↦ by ext a; simp
      map_smul' := fun c w ↦ by ext a; simp }

/-- Assemble a vector in `ℂʳ` from its real and imaginary parts in `ℝʳ`. -/
def mkComplexEucl (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun a ↦ ⟨u a, v a⟩

@[simp] theorem ofRealEucl_apply {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (a : Fin r) :
    ofRealEucl r v a = (v a : ℂ) := by rfl

@[simp] theorem reEucl_apply {r : ℕ} (w : EuclideanSpace ℂ (Fin r)) (a : Fin r) :
    reEucl r w a = (w a).re := by rfl

@[simp] theorem imEucl_apply {r : ℕ} (w : EuclideanSpace ℂ (Fin r)) (a : Fin r) :
    imEucl r w a = (w a).im := by rfl

@[simp] theorem mkComplexEucl_apply {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) (a : Fin r) :
    mkComplexEucl r u v a = ⟨u a, v a⟩ := by rfl

@[simp] theorem reEucl_mkComplexEucl {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    reEucl r (mkComplexEucl r u v) = u := by
  ext a; rfl

@[simp] theorem imEucl_mkComplexEucl {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    imEucl r (mkComplexEucl r u v) = v := by
  ext a; rfl

@[simp] theorem mkComplexEucl_re_im {r : ℕ} (w : EuclideanSpace ℂ (Fin r)) :
    mkComplexEucl r (reEucl r w) (imEucl r w) = w := by
  ext a; exact Complex.eta (w a)

/-- Decomposition of `mkComplexEucl r u v` as `ofRealEucl r u + I • ofRealEucl r v`. -/
theorem mkComplexEucl_eq_add_smul {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) :
    mkComplexEucl r u v = ofRealEucl r u + Complex.I • ofRealEucl r v := by
  ext a
  apply Complex.ext <;> simp

/-- `mkComplexEucl` is additive in both real and imaginary parts. -/
theorem mkComplexEucl_add {r : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin r)) :
    mkComplexEucl r (u₁ + u₂) (v₁ + v₂) =
      mkComplexEucl r u₁ v₁ + mkComplexEucl r u₂ v₂ := by
  ext a; apply Complex.ext <;> simp

/-- `mkComplexEucl r 0 0 = 0`. -/
theorem mkComplexEucl_zero {r : ℕ} : mkComplexEucl r 0 0 = 0 := by
  ext a; apply Complex.ext <;> simp

/-- Formula for the complex inner product of two vectors written via `mkComplexEucl`. -/
theorem inner_mkComplexEucl {r : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin r)) :
    inner ℂ (mkComplexEucl r u₁ v₁) (mkComplexEucl r u₂ v₂) =
      ⟨inner ℝ u₁ u₂ + inner ℝ v₁ v₂,
        inner ℝ u₁ v₂ - inner ℝ v₁ u₂⟩ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    mkComplexEucl_apply]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · simp only [Complex.im_sum, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Real-to-complex linear map complexification as a continuous `ℝ`-linear map. -/
def complexifyCLM {r₁ r₂ : ℕ} :
    (EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂)) →L[ℝ]
      (EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ mkComplexEucl r₂ (A (reEucl r₁ w)) (A (imEucl r₁ w))
          map_add' := fun w₁ w₂ ↦ by
            simp only [map_add, mkComplexEucl_add]
          map_smul' := fun z w ↦ by
            have hre : reEucl r₁ (z • w) = z.re • reEucl r₁ w - z.im • imEucl r₁ w := by
              ext a; simp [Complex.mul_re]
            have him : imEucl r₁ (z • w) = z.re • imEucl r₁ w + z.im • reEucl r₁ w := by
              ext a; simp [Complex.mul_im]
            rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
            ext a
            apply Complex.ext
            · simp [Complex.mul_re]
            · simp [Complex.mul_im] }
      map_add' := fun A B ↦ by
        ext w a
        apply Complex.ext <;> simp
      map_smul' := fun c A ↦ by
        ext w a
        apply Complex.ext <;> simp [Complex.real_smul] }

@[simp] theorem complexifyCLM_apply {r₁ r₂ : ℕ}
    (A : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂))
    (w : EuclideanSpace ℂ (Fin r₁)) :
    complexifyCLM A w = mkComplexEucl r₂ (A (reEucl r₁ w)) (A (imEucl r₁ w)) := by rfl

/-- Action of `complexifyCLM A` on `mkComplexEucl r₁ u v`. -/
theorem complexifyCLM_mkComplexEucl {r₁ r₂ : ℕ}
    (A : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂))
    (u v : EuclideanSpace ℝ (Fin r₁)) :
    complexifyCLM A (mkComplexEucl r₁ u v) = mkComplexEucl r₂ (A u) (A v) := by
  simp

@[simp] theorem complexifyCLM_id (r : ℕ) :
    complexifyCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin r)) := by
  ext w a
  exact congrArg (fun z : ℂ ↦ z) (Complex.eta (w a))

/-- `complexifyCLM` preserves composition of continuous linear maps. -/
theorem complexifyCLM_comp {r₁ r₂ r₃ : ℕ}
    (A : EuclideanSpace ℝ (Fin r₂) →L[ℝ] EuclideanSpace ℝ (Fin r₃))
    (B : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂)) :
    complexifyCLM (A.comp B) = (complexifyCLM A).comp (complexifyCLM B) := by
  ext w a; simp

/-- `complexifyCLM` commutes with taking Hilbert-space adjoints. -/
theorem complexifyCLM_adjoint {r₁ r₂ : ℕ}
    (A : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂)) :
    complexifyCLM (ContinuousLinearMap.adjoint A) =
      ContinuousLinearMap.adjoint (complexifyCLM A) := by
  refine ContinuousLinearMap.ext fun w₂ ↦ ext_inner_left ℂ fun w₁ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← mkComplexEucl_re_im w₁,
    ← mkComplexEucl_re_im w₂, complexifyCLM_mkComplexEucl, complexifyCLM_mkComplexEucl,
    inner_mkComplexEucl, inner_mkComplexEucl]
  simp only [ContinuousLinearMap.adjoint_inner_right]

/-- Complexification of an invertible real continuous linear map is invertible. -/
theorem complexifyCLM_isInvertible {r₁ r₂ : ℕ}
    {A : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂)}
    (hA : A.IsInvertible) : (complexifyCLM A).IsInvertible := by
  obtain ⟨e, he⟩ := hA
  let f : EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂) :=
    complexifyCLM e.toContinuousLinearMap
  let g : EuclideanSpace ℂ (Fin r₂) →L[ℂ] EuclideanSpace ℂ (Fin r₁) :=
    complexifyCLM e.symm.toContinuousLinearMap
  refine ⟨{ toLinearMap := f.toLinearMap
            invFun := g
            left_inv := fun w ↦ by
              change (g.comp f) w = w
              have hcomp : g.comp f = ContinuousLinearMap.id ℂ _ := by
                rw [← complexifyCLM_comp]
                have h1 : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
                    ContinuousLinearMap.id ℝ _ := by ext v; simp
                rw [h1, complexifyCLM_id]
              simp [hcomp]
            right_inv := fun w ↦ by
              change (f.comp g) w = w
              have hcomp : f.comp g = ContinuousLinearMap.id ℂ _ := by
                rw [← complexifyCLM_comp]
                have h2 : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
                    ContinuousLinearMap.id ℝ _ := by ext v; simp
                rw [h2, complexifyCLM_id]
              simp [hcomp]
            continuous_toFun := f.continuous
            continuous_invFun := g.continuous }, ?_⟩
  ext w; simp [f, he]

/-- `complexifyCLM` commutes with inversion on invertible real continuous linear maps. -/
theorem complexifyCLM_inverse {r₁ r₂ : ℕ}
    {A : EuclideanSpace ℝ (Fin r₁) →L[ℝ] EuclideanSpace ℝ (Fin r₂)}
    (hA : A.IsInvertible) :
    (complexifyCLM A).inverse = complexifyCLM A.inverse := by
  have hC := complexifyCLM_isInvertible hA
  have hcomp : (complexifyCLM A.inverse).comp (complexifyCLM A) =
      ContinuousLinearMap.id ℂ _ := by
    rw [← complexifyCLM_comp, hA.inverse_comp_self, complexifyCLM_id]
  calc (complexifyCLM A).inverse
      = (ContinuousLinearMap.id ℂ _).comp (complexifyCLM A).inverse := by ext; simp
    _ = ((complexifyCLM A.inverse).comp (complexifyCLM A)).comp (complexifyCLM A).inverse := by
        rw [hcomp]
    _ = (complexifyCLM A.inverse).comp ((complexifyCLM A).comp (complexifyCLM A).inverse) := by
        ext; simp
    _ = complexifyCLM A.inverse := by rw [hC.self_comp_inverse]; ext; simp

/-- Real part of `⟪w, complexifyCLM M w⟫` expressed via the real and imaginary parts of `w`. -/
theorem re_inner_complexifyCLM_self {r : ℕ}
    (M : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℂ (Fin r)) :
    (inner ℂ w (complexifyCLM M w)).re =
      inner ℝ (reEucl r w) (M (reEucl r w)) + inner ℝ (imEucl r w) (M (imEucl r w)) := by
  conv_lhs => rw [← mkComplexEucl_re_im w]
  rw [complexifyCLM_mkComplexEucl, inner_mkComplexEucl]

/-- The determinant of a continuous linear endomorphism on `CoordinateSpace n` is smooth. -/
theorem contDiff_clm_det (n : ℕ) :
    ContDiff ℝ ∞ (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L.det) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hEq : (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L.det) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, L (b i) (σ i) := by
    funext L
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [LinearMap.toMatrix_apply, b]
  rw [hEq]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const <| contDiff_prod fun i _ ↦ ?_
  have h1 : ContDiff ℝ ∞
      (fun L : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ L (b i)) :=
    (ContinuousLinearMap.apply ℝ (CoordinateSpace n) (b i)).contDiff
  have h2 : ContDiff ℝ ∞ (fun v : CoordinateSpace n ↦ v (σ i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (σ i)).contDiff
  exact h2.comp h1

/-- `|f x|` is smooth at any point where a smooth real-valued function `f` is nonzero. -/
theorem contDiffAt_abs_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ |f y|) x := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine hf.neg.congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)] with y hy
    exact abs_of_neg hy
  · refine hf.congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)] with y hy
    exact abs_of_pos hy

end EuclideanComplex

/-! ### Standard radial bump functions on `CoordinateSpace n` -/

section StandardBumps

/-- A standard radial smooth bump function centered at `0 ∈ CoordinateSpace n` with inner radius
`rIn` and outer radius `rOut`. -/
def stdBump (n : ℕ) (rIn rOut : ℝ) (hrIn : 0 < rIn) (hr : rIn < rOut) :
    ContDiffBump (0 : CoordinateSpace n) where
  rIn := rIn
  rOut := rOut
  rIn_pos := hrIn
  rIn_lt_rOut := hr

/-- Partition-of-unity bump (`= 1` on `closedBall 0 1`, `tsupport = closedBall 0 2`). -/
def bumpPart (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  stdBump n 1 2 zero_lt_one one_lt_two

/-- Cutoff equal to `1` on `closedBall 0 2.1` and supported in `closedBall 0 2.4`. -/
def bumpTwo (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  stdBump n (21 / 10) (24 / 10) (by norm_num) (by norm_num)

/-- Cutoff equal to `1` on `closedBall 0 3.1` and supported in `closedBall 0 3.5`. -/
def bumpThree (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  stdBump n (31 / 10) (35 / 10) (by norm_num) (by norm_num)

/-- Cutoff equal to `1` on `closedBall 0 4.2` and supported in `closedBall 0 4.6`. -/
def bumpFour (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  stdBump n (42 / 10) (46 / 10) (by norm_num) (by norm_num)

/-- Outer cutoff equal to `1` on `closedBall 0 4.7` and supported in `closedBall 0 4.9`. -/
def bumpOuter (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  stdBump n (47 / 10) (49 / 10) (by norm_num) (by norm_num)

/-- Outer support radius of `bumpPart n`. -/
theorem bumpPart_rOut (n : ℕ) : (bumpPart n).rOut = 2 := by rfl
/-- Inner plateau radius of `bumpPart n`. -/
theorem bumpPart_rIn (n : ℕ) : (bumpPart n).rIn = 1 := by rfl
/-- Inner plateau radius of `bumpTwo n`. -/
theorem bumpTwo_rIn (n : ℕ) : (bumpTwo n).rIn = 21 / 10 := by rfl
/-- Outer support radius of `bumpTwo n`. -/
theorem bumpTwo_rOut (n : ℕ) : (bumpTwo n).rOut = 24 / 10 := by rfl
/-- Inner plateau radius of `bumpThree n`. -/
theorem bumpThree_rIn (n : ℕ) : (bumpThree n).rIn = 31 / 10 := by rfl
/-- Outer support radius of `bumpThree n`. -/
theorem bumpThree_rOut (n : ℕ) : (bumpThree n).rOut = 35 / 10 := by rfl
/-- Inner plateau radius of `bumpFour n`. -/
theorem bumpFour_rIn (n : ℕ) : (bumpFour n).rIn = 42 / 10 := by rfl
/-- Outer support radius of `bumpFour n`. -/
theorem bumpFour_rOut (n : ℕ) : (bumpFour n).rOut = 46 / 10 := by rfl
/-- Inner plateau radius of `bumpOuter n`. -/
theorem bumpOuter_rIn (n : ℕ) : (bumpOuter n).rIn = 47 / 10 := by rfl
/-- Outer support radius of `bumpOuter n`. -/
theorem bumpOuter_rOut (n : ℕ) : (bumpOuter n).rOut = 49 / 10 := by rfl

end StandardBumps

/-! ### Coordinate ball atlases on compact boundaryless manifolds -/

section BallAtlasSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A finite coordinate atlas on `M` whose charts all map onto `Metric.ball 0 5` in
`CoordinateSpace n` and whose unit balls cover `M`. -/
structure BallAtlas (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ) where
  /-- Number of charts in the atlas. -/
  card : ℕ
  /-- The coordinate charts. -/
  chart : Fin card → OpenPartialHomeomorph M (CoordinateSpace n)
  /-- Every chart has target `Metric.ball 0 5`. -/
  target_eq : ∀ i, (chart i).target = Metric.ball 0 5
  /-- Forward chart maps are smooth on their domains. -/
  contMDiffOn_chart :
    ∀ i, ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ (chart i) (chart i).source
  /-- Inverse chart maps are smooth on `Metric.ball 0 5`. -/
  contMDiffOn_symm :
    ∀ i, ContMDiffOn 𝓘(ℝ, CoordinateSpace n) I ∞ (chart i).symm (Metric.ball 0 5)
  /-- The preimages of the unit ball cover `M`. -/
  cover_ball_one : ∀ x : M, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ Metric.ball 0 1

variable {I} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Construct a single `Metric.ball 0 5` coordinate chart centered at `x₀` whose domain lies
inside a prescribed open neighborhood `U` of `x₀`. -/
private theorem exists_ballChart_at [BoundarylessManifold I M]
    [IsManifold I ∞ M] (eE : E ≃L[ℝ] CoordinateSpace (Module.finrank ℝ E))
    {x₀ : M} {U : Set M} (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) :
    ∃ φ : OpenPartialHomeomorph M (CoordinateSpace (Module.finrank ℝ E)),
      φ.target = Metric.ball 0 5 ∧
      φ.source ⊆ U ∧
      x₀ ∈ φ.source ∧
      φ x₀ = 0 ∧
      ContMDiffOn I 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞
        φ.symm (Metric.ball 0 5) := by
  set e := extChartAt I x₀
  set n := Module.finrank ℝ E
  set S₀ : Set M := e.source ∩ U
  have hS₀_open : IsOpen S₀ := (isOpen_extChartAt_source x₀).inter hU_open
  have hx₀_int : e x₀ ∈ interior e.target :=
    (I.isInteriorPoint_iff).1 BoundarylessManifold.isInteriorPoint
  set W₀ : Set E := interior e.target ∩ e.symm ⁻¹' S₀
  have hW₀_open : IsOpen W₀ := by
    have hcont : ContinuousOn e.symm (interior e.target) :=
      (continuousOn_extChartAt_symm x₀).mono interior_subset
    exact hcont.isOpen_inter_preimage isOpen_interior hS₀_open
  have hx₀W₀ : e x₀ ∈ W₀ :=
    ⟨hx₀_int, by
      change e.symm (e x₀) ∈ S₀
      rw [e.left_inv (mem_extChartAt_source x₀)]
      exact ⟨mem_extChartAt_source x₀, hx₀U⟩⟩
  set y₀ : CoordinateSpace n := eE (e x₀)
  have hV₀_open : IsOpen (eE.symm ⁻¹' W₀) := hW₀_open.preimage eE.symm.continuous
  have hy₀V₀ : y₀ ∈ eE.symm ⁻¹' W₀ := by
    simpa [y₀] using hx₀W₀
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hV₀_open y₀ hy₀V₀
  set δ : ℝ := r / 5
  have hδ_pos : 0 < δ := by positivity
  let toF : M → CoordinateSpace n := fun x ↦ δ⁻¹ • (eE (e x) - y₀)
  let invF : CoordinateSpace n → M := fun w ↦ e.symm (eE.symm (y₀ + δ • w))
  have hmap_ball :
      ∀ w ∈ Metric.ball (0 : CoordinateSpace n) 5, eE.symm (y₀ + δ • w) ∈ W₀ := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    rw [Metric.mem_ball, dist_zero_right] at hw
    calc δ * ‖w‖ < δ * 5 := mul_lt_mul_of_pos_left hw hδ_pos
      _ = r := by simp [δ]
  have htoF_cont : ContinuousOn toF e.source := by
    have h1 : ContinuousOn (fun x ↦ eE (e x)) e.source :=
      eE.continuous.comp_continuousOn (continuousOn_extChartAt x₀)
    exact (h1.sub continuousOn_const).const_smul δ⁻¹
  have haff_inv : ContDiff ℝ ∞ (fun w : CoordinateSpace n ↦ eE.symm (y₀ + δ • w)) :=
    eE.symm.contDiff.comp (contDiff_const.add (contDiff_id.const_smul δ))
  have hinvF_cont : ContinuousOn invF (Metric.ball 0 5) :=
    (continuousOn_extChartAt_symm x₀).comp haff_inv.continuous.continuousOn
      fun w hw ↦ interior_subset (hmap_ball w hw).1
  let φ : OpenPartialHomeomorph M (CoordinateSpace n) :=
    { toFun := toF
      invFun := invF
      source := e.source ∩ toF ⁻¹' Metric.ball 0 5
      target := Metric.ball 0 5
      map_source' := fun _ hx ↦ hx.2
      map_target' := fun w hw ↦ by
        have hW := hmap_ball w hw
        have hinv_mem : invF w ∈ S₀ := hW.2
        refine ⟨hinv_mem.1, ?_⟩
        change δ⁻¹ • (eE (e (e.symm (eE.symm (y₀ + δ • w)))) - y₀) ∈ Metric.ball 0 5
        rw [e.right_inv (interior_subset hW.1), eE.apply_symm_apply, add_sub_cancel_left,
          inv_smul_smul₀ hδ_pos.ne']
        exact hw
      left_inv' := fun x hx ↦ by
        change e.symm (eE.symm (y₀ + δ • (δ⁻¹ • (eE (e x) - y₀)))) = x
        rw [smul_inv_smul₀ hδ_pos.ne', add_sub_cancel, eE.symm_apply_apply]
        exact e.left_inv hx.1
      right_inv' := fun w hw ↦ by
        have hW := hmap_ball w hw
        change δ⁻¹ • (eE (e (e.symm (eE.symm (y₀ + δ • w)))) - y₀) = w
        rw [e.right_inv (interior_subset hW.1), eE.apply_symm_apply, add_sub_cancel_left,
          inv_smul_smul₀ hδ_pos.ne']
      open_source :=
        htoF_cont.isOpen_inter_preimage (isOpen_extChartAt_source x₀) Metric.isOpen_ball
      open_target := Metric.isOpen_ball
      continuousOn_toFun := htoF_cont.mono inter_subset_left
      continuousOn_invFun := hinvF_cont }
  refine ⟨φ, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hW := hmap_ball (φ x) hx.2
    have hinv : φ.symm (φ x) = x := φ.left_inv hx
    rw [← hinv]
    exact hW.2.2
  · refine ⟨mem_extChartAt_source x₀, ?_⟩
    change δ⁻¹ • (eE (e x₀) - y₀) ∈ Metric.ball 0 5
    simp [y₀]
  · change δ⁻¹ • (eE (e x₀) - y₀) = 0
    simp [y₀]
  · have haff : ContDiff ℝ ∞ (fun v : E ↦ δ⁻¹ • (eE v - y₀)) :=
      (eE.contDiff.sub contDiff_const).const_smul δ⁻¹
    exact haff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := I) (x := x₀)).mono
        (by rw [← extChartAt_source (I := I)]; exact inter_subset_left))
  · exact (contMDiffOn_extChartAt_symm x₀).comp
      (haff_inv.contMDiff.contMDiffOn (s := Metric.ball 0 5))
      fun w hw ↦ interior_subset (s := e.target) (hmap_ball w hw).1

/-- Any compact boundaryless smooth manifold admits a finite `BallAtlas` subordinate to a
prescribed open cover `U x ∋ x`. -/
theorem exists_ballAtlas_subset [FiniteDimensional ℝ E] [CompactSpace M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    (U : M → Set M) (hU_open : ∀ x, IsOpen (U x)) (hU_mem : ∀ x, x ∈ U x) :
    ∃ (A : BallAtlas I M (Module.finrank ℝ E)) (center : Fin A.card → M),
      ∀ i, (A.chart i).source ⊆ U (center i) := by
  set n := Module.finrank ℝ E
  let bE : Module.Basis (Fin n) ℝ E := Module.finBasisOfFinrankEq ℝ E rfl
  let eE : E ≃L[ℝ] CoordinateSpace n :=
    bE.equivFunL.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv
  choose φ htarget hsub hxmem hxzero hsmooth hsymm using
    fun x : M ↦ exists_ballChart_at (I := I) eE (hU_open x) (hU_mem x)
  let V : M → Set M := fun x ↦ (φ x).source ∩ (φ x) ⁻¹' Metric.ball 0 1
  have hV_open : ∀ x, IsOpen (V x) := fun x ↦
    (φ x).continuousOn_toFun.isOpen_inter_preimage (φ x).open_source Metric.isOpen_ball
  have hcover : (univ : Set M) ⊆ ⋃ x : M, V x := fun x _ ↦
    mem_iUnion.2 ⟨x, hxmem x, by rw [mem_preimage, hxzero x]; simp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  let eFin : Fin t.card ≃ t := t.equivFin.symm
  let A : BallAtlas I M n :=
    { card := t.card
      chart := fun i ↦ φ (eFin i).1
      target_eq := fun i ↦ htarget (eFin i).1
      contMDiffOn_chart := fun i ↦ hsmooth (eFin i).1
      contMDiffOn_symm := fun i ↦ hsymm (eFin i).1
      cover_ball_one := fun x ↦ by
        obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (ht (mem_univ x))
        refine ⟨eFin.symm ⟨c, hct⟩, ?_⟩
        simpa [V] using hxc }
  exact ⟨A, fun i ↦ (eFin i).1, fun i ↦ hsub (eFin i).1⟩

namespace BallAtlas

variable {n : ℕ} (A : BallAtlas I M n)

/-- Coordinate transition diffeomorphism `φ_i ∘ φ_j⁻¹` from chart `j` to chart `i`. -/
def transition (i j : Fin A.card) :
    OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n) :=
  (A.chart j).symm.trans (A.chart i)

/-- Pointwise formula for the chart transition map `A.transition i j`. -/
theorem transition_apply (i j : Fin A.card) (z : CoordinateSpace n) :
    A.transition i j z = A.chart i ((A.chart j).symm z) := by rfl

/-- The inverse of `A.transition i j` is `A.transition j i`. -/
theorem transition_symm_eq (i j : Fin A.card) :
    (A.transition i j).symm = A.transition j i := by rfl

/-- Description of the source domain of `A.transition i j`. -/
theorem transition_source_eq (i j : Fin A.card) :
    (A.transition i j).source = Metric.ball 0 5 ∩ (A.chart j).symm ⁻¹' (A.chart i).source := by
  simp [transition, A.target_eq]

/-- Description of the target domain of `A.transition i j`. -/
theorem transition_target_eq (i j : Fin A.card) :
    (A.transition i j).target = Metric.ball 0 5 ∩ (A.chart i).symm ⁻¹' (A.chart j).source := by
  simp [transition, A.target_eq]

/-- Every chart transition map `A.transition i j` is smooth on its source. -/
theorem contDiffOn_transition (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (A.transition i j) (A.transition i j).source := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (A.contMDiffOn_chart i).comp ((A.contMDiffOn_symm j).mono
    (by rw [A.transition_source_eq]; exact inter_subset_left))
    (by intro z hz; rw [A.transition_source_eq] at hz; exact hz.2)

/-- Chain-rule inverse identity for the Fréchet derivatives of `A.transition i j` and
`A.transition j i`. -/
theorem fderiv_transition_comp_symm (i j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ (A.transition i j).source) :
    (fderiv ℝ (A.transition j i) (A.transition i j z)).comp (fderiv ℝ (A.transition i j) z) =
      ContinuousLinearMap.id ℝ (CoordinateSpace n) := by
  have h1 : DifferentiableAt ℝ (A.transition i j) z :=
    ((A.contDiffOn_transition i j).contDiffAt
      ((A.transition i j).open_source.mem_nhds hz)).differentiableAt (by simp)
  have hz' : A.transition i j z ∈ (A.transition j i).source := (A.transition i j).map_source hz
  have h2 : DifferentiableAt ℝ (A.transition j i) (A.transition i j z) :=
    ((A.contDiffOn_transition j i).contDiffAt
      ((A.transition j i).open_source.mem_nhds hz')).differentiableAt (by simp)
  have hid : ((A.transition j i) ∘ (A.transition i j)) =ᶠ[𝓝 z] id := by
    filter_upwards [(A.transition i j).open_source.mem_nhds hz] with w hw
    exact (A.transition i j).left_inv hw
  rw [← fderiv_comp z h2 h1, hid.fderiv_eq, fderiv_id]

/-- The Jacobian determinant of `A.transition i j` is nonzero on its source. -/
theorem det_fderiv_transition_ne_zero (i j : Fin A.card) {z : CoordinateSpace n}
    (hz : z ∈ (A.transition i j).source) :
    (fderiv ℝ (A.transition i j) z).det ≠ 0 := by
  intro h0
  have hcomp := A.fderiv_transition_comp_symm i j hz
  have hdet := congrArg ContinuousLinearMap.det hcomp
  change LinearMap.det ((fderiv ℝ (A.transition j i) (A.transition i j z)).toLinearMap.comp
    (fderiv ℝ (A.transition i j) z).toLinearMap) =
    LinearMap.det (LinearMap.id : CoordinateSpace n →ₗ[ℝ] CoordinateSpace n) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  change _ * (fderiv ℝ (A.transition i j) z).det = 1 at hdet
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- The absolute Jacobian determinant `|det(D(A.transition i j))|` is smooth on its source. -/
theorem contDiffOn_abs_det_fderiv_transition (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (fun z ↦ |(fderiv ℝ (A.transition i j) z).det|)
      (A.transition i j).source := by
  intro z hz
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (A.transition i j)) z :=
    ((A.contDiffOn_transition i j).contDiffAt
      ((A.transition i j).open_source.mem_nhds hz)).fderiv_right (by simp)
  have hdet : ContDiffAt ℝ ∞ (fun w ↦ (fderiv ℝ (A.transition i j) w).det) z :=
    (contDiff_clm_det n).contDiffAt.comp z hfd
  exact (contDiffAt_abs_of_ne_zero hdet (A.det_fderiv_transition_ne_zero i j hz)).contDiffWithinAt

/-- Push a smooth compactly supported function on `Metric.ball 0 5` forward onto `M` via chart
`i`, extending by `0` outside `(A.chart i).source`. -/
def pushFun [T2Space M] (i : Fin A.card) (g : CoordinateSpace n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.ball 0 5) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨Set.indicator (A.chart i).source (fun x ↦ g (A.chart i x)), by
    intro x
    by_cases hx : x ∈ (A.chart i).source
    · have hsm : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g (A.chart i y)) x :=
        (hg.contMDiff.comp_contMDiffOn (A.contMDiffOn_chart i)).contMDiffAt
          ((A.chart i).open_source.mem_nhds hx)
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [(A.chart i).open_source.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    · set K : Set M := (A.chart i).symm '' tsupport g
      have hK_compact : IsCompact K :=
        hcs.image_of_continuousOn ((A.chart i).continuousOn_invFun.mono
          (by rw [A.target_eq]; exact hsupp))
      have hK_sub : K ⊆ (A.chart i).source := by
        rintro _ ⟨y, hy, rfl⟩
        exact (A.chart i).map_target (by rw [A.target_eq]; exact hsupp hy)
      have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ (A.chart i).source
      · have hyts : A.chart i y ∉ tsupport g := fun h ↦
          hy ⟨A.chart i y, h, (A.chart i).left_inv hys⟩
        rw [Set.indicator_of_mem hys, image_eq_zero_of_notMem_tsupport hyts]
      · exact Set.indicator_of_notMem hys _⟩

/-- Pointwise evaluation formula for `A.pushFun`. -/
theorem pushFun_apply [T2Space M] (i : Fin A.card) (g : CoordinateSpace n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.ball 0 5)
    (x : M) :
    A.pushFun i g hg hcs hsupp x =
      Set.indicator (A.chart i).source (fun y ↦ g (A.chart i y)) x := by rfl

/-- Evaluation of `A.pushFun` at a point inside `(A.chart i).source`. -/
theorem pushFun_apply_of_mem [T2Space M] (i : Fin A.card) (g : CoordinateSpace n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.ball 0 5)
    {x : M} (hx : x ∈ (A.chart i).source) :
    A.pushFun i g hg hcs hsupp x = g (A.chart i x) := by
  rw [A.pushFun_apply, Set.indicator_of_mem hx]

/-- `A.pushFun` vanishes outside `(A.chart i).source`. -/
theorem pushFun_apply_of_notMem [T2Space M] (i : Fin A.card) (g : CoordinateSpace n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.ball 0 5)
    {x : M} (hx : x ∉ (A.chart i).source) :
    A.pushFun i g hg hcs hsupp x = 0 := by
  rw [A.pushFun_apply, Set.indicator_of_notMem hx]

/-- The topological support of `A.pushFun i g` lies in `(A.chart i).symm '' tsupport g`. -/
theorem tsupport_pushFun_subset [T2Space M] (i : Fin A.card) (g : CoordinateSpace n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.ball 0 5) :
    tsupport (A.pushFun i g hg hcs hsupp) ⊆ (A.chart i).symm '' tsupport g := by
  set K : Set M := (A.chart i).symm '' tsupport g
  have hK_closed : IsClosed K :=
    (hcs.image_of_continuousOn ((A.chart i).continuousOn_invFun.mono
      (by rw [A.target_eq]; exact hsupp))).isClosed
  refine closure_minimal ?_ hK_closed
  intro x hx
  by_cases hxs : x ∈ (A.chart i).source
  · rw [Function.mem_support, A.pushFun_apply_of_mem i g hg hcs hsupp hxs] at hx
    exact ⟨A.chart i x, subset_tsupport g hx, (A.chart i).left_inv hxs⟩
  · rw [Function.mem_support, A.pushFun_apply_of_notMem i g hg hcs hsupp hxs] at hx
    exact absurd rfl hx

/-- Unnormalized partition bump on chart `i`. -/
def rawWeight [T2Space M] (i : Fin A.card) : C^∞⟮I, M; ℝ⟯ :=
  A.pushFun i (bumpPart n) (bumpPart n).contDiff (bumpPart n).hasCompactSupport
    (by
      rw [(bumpPart n).tsupport_eq, bumpPart_rOut]
      exact Metric.closedBall_subset_ball (by norm_num))

/-- The unnormalized partition weight `A.rawWeight i` is nonnegative everywhere. -/
theorem rawWeight_nonneg [T2Space M] (i : Fin A.card) (x : M) : 0 ≤ A.rawWeight i x := by
  rw [rawWeight, pushFun_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ (bumpPart n).nonneg) x

/-- The sum of squares of the unnormalized partition weights is at least `1` at every point. -/
theorem one_le_sum_rawWeight_sq [T2Space M] (x : M) :
    1 ≤ ∑ i : Fin A.card, (A.rawWeight i x) ^ 2 := by
  obtain ⟨i₀, hi₀s, hi₀b⟩ := A.cover_ball_one x
  have h1 : A.rawWeight i₀ x = 1 := by
    rw [rawWeight, A.pushFun_apply_of_mem i₀ _ _ _ _ hi₀s]
    exact (bumpPart n).one_of_mem_closedBall (by
      rw [bumpPart_rIn]; exact Metric.ball_subset_closedBall hi₀b)
  calc (1 : ℝ) = (A.rawWeight i₀ x) ^ 2 := by rw [h1, one_pow]
    _ ≤ ∑ i : Fin A.card, (A.rawWeight i x) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (A.rawWeight i x) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

/-- Squared partition-of-unity weight `θ_i ∈ C^∞(M, ℝ)` satisfying `∑ i, (θ_i x)^2 = 1`
and `tsupport θ_i ⊆ (A.chart i).symm '' closedBall 0 2 ⊆ (A.chart i).source`. -/
def theta [T2Space M] (i : Fin A.card) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ A.rawWeight i x / Real.sqrt (∑ j : Fin A.card, (A.rawWeight j x) ^ 2), by
    have hsum :
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ∑ j : Fin A.card, (A.rawWeight j x) ^ 2) :=
      ContMDiff.sum fun j _ ↦ (A.rawWeight j).contMDiff.pow 2
    have hsqrt : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x ↦ Real.sqrt (∑ j : Fin A.card, (A.rawWeight j x) ^ 2)) := by
      intro x
      have hne : ∑ j : Fin A.card, (A.rawWeight j x) ^ 2 ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (A.one_le_sum_rawWeight_sq x)).ne'
      exact (Real.contDiffAt_sqrt hne).contMDiffAt.comp x (hsum x)
    intro x
    have hne : Real.sqrt (∑ j : Fin A.card, (A.rawWeight j x) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (A.one_le_sum_rawWeight_sq x))).ne'
    have hinv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (Real.sqrt (∑ j : Fin A.card, (A.rawWeight j y) ^ 2))⁻¹) x :=
      (contDiffAt_inv ℝ hne).contMDiffAt.comp x (hsqrt x)
    have hmul : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ A.rawWeight i y * (Real.sqrt (∑ j : Fin A.card, (A.rawWeight j y) ^ 2))⁻¹) x :=
      ((A.rawWeight i).contMDiff x).mul hinv
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)⟩

/-- Pointwise formula for the normalized squared-partition weight `A.theta i`. -/
theorem theta_apply [T2Space M] (i : Fin A.card) (x : M) :
    A.theta i x =
      A.rawWeight i x / Real.sqrt (∑ j : Fin A.card, (A.rawWeight j x) ^ 2) := by rfl

/-- The normalized partition weight `A.theta i` is nonnegative everywhere. -/
theorem theta_nonneg [T2Space M] (i : Fin A.card) (x : M) : 0 ≤ A.theta i x :=
  div_nonneg (A.rawWeight_nonneg i x) (Real.sqrt_nonneg _)

/-- The squared partition-of-unity identity `∑ i, (A.theta i x) ^ 2 = 1`. -/
theorem sum_theta_sq [T2Space M] (x : M) : ∑ i : Fin A.card, (A.theta i x) ^ 2 = 1 := by
  have hpos : 0 < ∑ j : Fin A.card, (A.rawWeight j x) ^ 2 :=
    lt_of_lt_of_le zero_lt_one (A.one_le_sum_rawWeight_sq x)
  simp only [theta_apply, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- The topological support of `A.theta i` lies inside `(A.chart i).symm '' closedBall 0 2`. -/
theorem tsupport_theta_subset_image_closedBall [T2Space M] (i : Fin A.card) :
    tsupport (A.theta i) ⊆ (A.chart i).symm '' Metric.closedBall 0 2 := by
  have hsupp : Function.support (A.theta i) ⊆ Function.support (A.rawWeight i) := by
    intro x hx
    rw [Function.mem_support, theta_apply] at hx
    exact left_ne_zero_of_mul hx
  calc tsupport (A.theta i)
      ⊆ tsupport (A.rawWeight i) := closure_mono hsupp
    _ ⊆ (A.chart i).symm '' tsupport (bumpPart n) := A.tsupport_pushFun_subset i _ _ _ _
    _ = (A.chart i).symm '' Metric.closedBall 0 2 := by
        rw [(bumpPart n).tsupport_eq, bumpPart_rOut]

/-- The topological support of `A.theta i` is contained in `(A.chart i).source`. -/
theorem tsupport_theta_subset_source [T2Space M] (i : Fin A.card) :
    tsupport (A.theta i) ⊆ (A.chart i).source := by
  refine (A.tsupport_theta_subset_image_closedBall i).trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (A.chart i).map_target (by
    rw [A.target_eq]
    exact Metric.closedBall_subset_ball (by norm_num) hy)

/-- Coordinate expression of `A.theta i` on `CoordinateSpace n`, extended by `0` outside
`Metric.ball 0 5`. -/
def thetaLoc [T2Space M] (i : Fin A.card) (y : CoordinateSpace n) : ℝ :=
  Set.indicator (Metric.ball 0 5) (fun z ↦ A.theta i ((A.chart i).symm z)) y

/-- Evaluation of `A.thetaLoc i` inside `Metric.ball 0 5`. -/
theorem thetaLoc_apply_of_mem [T2Space M] (i : Fin A.card) {y : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 5) :
    A.thetaLoc i y = A.theta i ((A.chart i).symm y) :=
  Set.indicator_of_mem hy _

/-- `A.thetaLoc i` vanishes outside `Metric.ball 0 5`. -/
theorem thetaLoc_apply_of_notMem [T2Space M] (i : Fin A.card) {y : CoordinateSpace n}
    (hy : y ∉ Metric.ball 0 5) :
    A.thetaLoc i y = 0 :=
  Set.indicator_of_notMem hy _

/-- Pulling `A.thetaLoc i` back along `A.chart i` recovers `A.theta i` on `(A.chart i).source`. -/
theorem thetaLoc_comp_chart [T2Space M] (i : Fin A.card) {x : M} (hx : x ∈ (A.chart i).source) :
    A.thetaLoc i (A.chart i x) = A.theta i x := by
  have hy : A.chart i x ∈ Metric.ball 0 5 := by
    rw [← A.target_eq]; exact (A.chart i).map_source hx
  rw [A.thetaLoc_apply_of_mem i hy, (A.chart i).left_inv hx]

/-- The support of `A.thetaLoc i` is contained in `Metric.closedBall 0 2`. -/
theorem support_thetaLoc_subset [T2Space M] (i : Fin A.card) :
    Function.support (A.thetaLoc i) ⊆ Metric.closedBall 0 2 := by
  intro y hy
  by_cases hyb : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · rw [Function.mem_support, A.thetaLoc_apply_of_mem i hyb] at hy
    obtain ⟨z, hz, hzeq⟩ := A.tsupport_theta_subset_image_closedBall i (subset_tsupport _ hy)
    have hz5 : z ∈ (A.chart i).target := by
      rw [A.target_eq]; exact Metric.closedBall_subset_ball (by norm_num) hz
    have hy5 : y ∈ (A.chart i).target := by rw [A.target_eq]; exact hyb
    have : z = y := (A.chart i).symm.injOn hz5 hy5 hzeq
    exact this ▸ hz
  · rw [Function.mem_support, A.thetaLoc_apply_of_notMem i hyb] at hy
    exact absurd rfl hy

/-- The topological support of `A.thetaLoc i` is contained in `Metric.closedBall 0 2`. -/
theorem tsupport_thetaLoc_subset [T2Space M] (i : Fin A.card) :
    tsupport (A.thetaLoc i) ⊆ Metric.closedBall 0 2 :=
  closure_minimal (A.support_thetaLoc_subset i) Metric.isClosed_closedBall

/-- `A.thetaLoc i` has compact support on `CoordinateSpace n`. -/
theorem hasCompactSupport_thetaLoc [T2Space M] (i : Fin A.card) :
    HasCompactSupport (A.thetaLoc i) :=
  (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
    (A.tsupport_thetaLoc_subset i)

/-- `A.thetaLoc i` is smooth everywhere on `CoordinateSpace n`. -/
theorem contDiff_thetaLoc [T2Space M] (i : Fin A.card) :
    ContDiff ℝ ∞ (A.thetaLoc i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hsm :
        ContDiffOn ℝ ∞ (fun z ↦ A.theta i ((A.chart i).symm z)) (Metric.ball 0 5) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (A.theta i).contMDiff.comp_contMDiffOn (A.contMDiffOn_symm i)
    refine (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact A.thetaLoc_apply_of_mem i hz
  · have hy2 : y ∉ Metric.closedBall (0 : CoordinateSpace n) 2 := fun h ↦
      hy (Metric.closedBall_subset_ball (by norm_num) h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy2] with z hz
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (A.tsupport_thetaLoc_subset i h)

end BallAtlas

end BallAtlasSection

end TauCeti
