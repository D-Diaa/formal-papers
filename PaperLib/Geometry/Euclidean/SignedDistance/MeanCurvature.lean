/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.SignedDistance.DomainSignedDist
public import PaperLib.Geometry.Euclidean.SignedDistance.Weingarten

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Tubular Mean Curvature, Strict Mean Convexity, and Weingarten Trace Identities

Foundational theory (Lean with standard axioms) for outward-normal mean curvature along the
boundary `∂Ω` and parallel level sets of `domainSignedDist Ω` for `C^k` bounded Euclidean domains
(`2 ≤ k`, `0 < d`):

* `EuclideanGeometry.tubularMeanCurvature` (`-(D² d_∂).trace`),
  `EuclideanGeometry.boundaryTotalMeanCurvature`, and
  `EuclideanGeometry.IsStrictlyMeanConvexDomain`.
* Explicit ball computations `tubularMeanCurvature_ball`, `boundaryTotalMeanCurvature_ball`,
  the strictly mean-convex ball witness `isStrictlyMeanConvexDomain_ball` (`2 ≤ d`), and the
  `d = 1` non-example `not_isStrictlyMeanConvexDomain_ball_fin1`.
* Tubular Hessian orthogonality (`matVecMul_euclideanHessian_domainSignedDist_gradient`),
  continuity (`continuousOn_tubularMeanCurvature`), closed-tube compactness
  (`isCompact_closedTube_domainSignedDist`), boundary minimum positivity
  (`exists_boundary_meanCurvature_min_of_isStrictlyMeanConvex`), principal-curvature Weingarten
  trace expansion (`tubular_neg_trace_euclideanHessian_eq_sum`), uniform positive tubular mean
  curvature lower bound (`exists_tubular_meanCurvature_pos_bound`), and uniform tubular `ℓ²`
  operator-norm Hessian bound (`exists_euclideanHessian_norm_bound_openTube`).

## Main declarations

* `EuclideanGeometry.tubularMeanCurvature`, `EuclideanGeometry.boundaryTotalMeanCurvature`,
  `EuclideanGeometry.IsStrictlyMeanConvexDomain`.
* `EuclideanGeometry.tubularMeanCurvature_ball`,
  `EuclideanGeometry.boundaryTotalMeanCurvature_ball`,
  `EuclideanGeometry.isStrictlyMeanConvexDomain_ball`,
  `EuclideanGeometry.not_isStrictlyMeanConvexDomain_ball_fin1`.
* `EuclideanGeometry.isCompact_closedTube_domainSignedDist`,
  `EuclideanGeometry.matVecMul_euclideanHessian_domainSignedDist_gradient`,
  `EuclideanGeometry.continuousOn_tubularMeanCurvature`,
  `EuclideanGeometry.exists_boundary_meanCurvature_min_of_isStrictlyMeanConvex`.
* `EuclideanGeometry.tubular_neg_trace_euclideanHessian_eq_sum`,
  `EuclideanGeometry.exists_tubular_meanCurvature_pos_bound`,
  `EuclideanGeometry.exists_euclideanHessian_norm_bound_openTube`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ContDiff ENNReal Matrix RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Mean Curvature Definitions and Ball Witnesses -/

section MeanCurvatureDefs

variable {d : ℕ}

/-- Outward-normal mean curvature `H(x) = -tr(D² d_∂(x))` of the signed-distance level set
passing through `x`. Because `domainSignedDist Ω` is positive inside `Ω`, `∇ d_∂` points
inward and `-∇ d_∂` is the outward unit normal. -/
def tubularMeanCurvature (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(euclideanHessian (domainSignedDist Ω) x).trace

/-- Definitional unfolding of `EuclideanGeometry.tubularMeanCurvature`. -/
theorem tubularMeanCurvature_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    tubularMeanCurvature Ω x = -(euclideanHessian (domainSignedDist Ω) x).trace := rfl

/-- On any domain, `tubularMeanCurvature Ω x = -euclideanDiv (gradient (domainSignedDist Ω)) x`. -/
theorem tubularMeanCurvature_eq_neg_euclideanDiv (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    tubularMeanCurvature Ω x = -euclideanDiv (gradient (domainSignedDist Ω)) x := by
  rw [tubularMeanCurvature_def, trace_euclideanHessian_eq_euclideanDiv_gradient]

/-- Equivalent form of `(euclideanHessian (domainSignedDist Ω) x).trace` in terms of
`tubularMeanCurvature`. -/
theorem trace_euclideanHessian_domainSignedDist_eq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanHessian (domainSignedDist Ω) x).trace = -tubularMeanCurvature Ω x := by
  rw [tubularMeanCurvature_def, neg_neg]

/-- Outward-normal total boundary mean curvature `H_{∂Ω}(y)` (trace/sum of principal curvatures)
at `y ∈ frontier Ω`. -/
def boundaryTotalMeanCurvature (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  tubularMeanCurvature Ω y

/-- Definitional unfolding of `EuclideanGeometry.boundaryTotalMeanCurvature`. -/
theorem boundaryTotalMeanCurvature_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    boundaryTotalMeanCurvature Ω y = tubularMeanCurvature Ω y := rfl

/-- A Euclidean domain `Ω` is strictly mean-convex if `boundaryTotalMeanCurvature Ω y > 0` at
every point `y ∈ frontier Ω`. -/
def IsStrictlyMeanConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ y ∈ frontier Ω, 0 < boundaryTotalMeanCurvature Ω y

/-- Definitional unfolding of `EuclideanGeometry.IsStrictlyMeanConvexDomain`. -/
theorem isStrictlyMeanConvexDomain_def (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsStrictlyMeanConvexDomain Ω = (∀ y ∈ frontier Ω, 0 < boundaryTotalMeanCurvature Ω y) := rfl

/-- Equivalence characterization of `EuclideanGeometry.IsStrictlyMeanConvexDomain`. -/
@[simp, grind =]
theorem isStrictlyMeanConvexDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsStrictlyMeanConvexDomain Ω ↔ ∀ y ∈ frontier Ω, 0 < boundaryTotalMeanCurvature Ω y :=
  Iff.rfl

private lemma gradient_domainSignedDist_ball_eq (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    gradient (domainSignedDist (Metric.ball x₀ R)) x = -(‖x - x₀‖⁻¹ • (x - x₀)) := by
  have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hs : HasGradientAt (sphereSignedDist R) (‖x - x₀‖⁻¹ • (x - x₀)) (x - x₀) :=
    hasGradientAt_sphereSignedDist R hsub
  have htrans : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -(sphereSignedDist R (z - x₀)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(‖x - x₀‖⁻¹ • (x - x₀)))) x := by
    refine (hs.hasFDerivAt.comp x htrans).neg.congr_fderiv ?_
    ext v
    simp
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ -(sphereSignedDist R (z - x₀))) =
      domainSignedDist (Metric.ball x₀ R) := funext fun z ↦ by
    rw [domainSignedDist_ball hd x₀ hR z, sphereSignedDist_apply, neg_sub]
  rw [← hfn]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

/-- Explicit tubular mean curvature of an open ball `Metric.ball x₀ R` (`0 < d`, `0 < R`):
for `x ≠ x₀`, `tubularMeanCurvature (Metric.ball x₀ R) x = (d - 1) / ‖x - x₀‖`. -/
theorem tubularMeanCurvature_ball (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x₀) :
    tubularMeanCurvature (Metric.ball x₀ R) x = ((d : ℝ) - 1) / ‖x - x₀‖ := by
  have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hopen : IsOpen ({x₀}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := isOpen_compl_singleton
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ -gradient (sphereSignedDist R) (z - x₀)
  have hev : gradient (domainSignedDist (Metric.ball x₀ R)) =ᶠ[𝓝 x] ψ := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    dsimp only [ψ]
    rw [gradient_domainSignedDist_ball_eq hd x₀ hR hz,
      gradient_sphereSignedDist R (sub_ne_zero.mpr hz)]
  have hg_sph : DifferentiableAt ℝ (gradient (sphereSignedDist R)) (x - x₀) := by
    have hC2 : ContDiffAt ℝ 2 (sphereSignedDist R) (x - x₀) :=
      (contDiffAt_norm ℝ hsub).sub contDiffAt_const
    exact ((InnerProductSpace.toDual ℝ _).symm.toLinearIsometry.toContinuousLinearMap).contDiff
      |>.contDiffAt.comp (x - x₀) (hC2.fderiv_right (m := 1) (by norm_num))
      |>.differentiableAt one_ne_zero
  have hfd_comp : HasFDerivAt ψ (-(fderiv ℝ (gradient (sphereSignedDist R)) (x - x₀))) x := by
    have htrans : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_id x).sub_const x₀
    refine (hg_sph.hasFDerivAt.comp x htrans).neg.congr_fderiv ?_
    ext v w
    simp
  have hhess : euclideanHessian (domainSignedDist (Metric.ball x₀ R)) x =
      -euclideanHessian (sphereSignedDist R) (x - x₀) := by
    ext i j
    rw [euclideanHessian_apply, Matrix.neg_apply, euclideanHessian_apply]
    have hcoord : (fun y ↦ gradient (domainSignedDist (Metric.ball x₀ R)) y i) =ᶠ[𝓝 x]
        fun y ↦ ψ y i :=
      hev.mono fun y hy ↦ by simp [hy]
    rw [hcoord.fderiv_eq]
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp x hfd_comp
    have hq := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp (x - x₀)
      hg_sph.hasFDerivAt
    change (fderiv ℝ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) ∘ ψ) x)
        (EuclideanSpace.single j 1) =
      -((fderiv ℝ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i) ∘
          gradient (sphereSignedDist R)) (x - x₀)) (EuclideanSpace.single j 1))
    rw [hp.fderiv, hq.fderiv]
    simp
  have htr_sph : (euclideanHessian (sphereSignedDist R) (x - x₀)).trace =
      ((d : ℝ) - 1) / ‖x - x₀‖ := by
    rw [euclideanHessian_sphereSignedDist R hsub, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin]
    have hvv : (Matrix.vecMulVec (‖x - x₀‖⁻¹ • (x - x₀).ofLp)
        (‖x - x₀‖⁻¹ • (x - x₀).ofLp)).trace = 1 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ i : Fin d, (‖x - x₀‖⁻¹ * (x - x₀) i) * (‖x - x₀‖⁻¹ * (x - x₀) i) =
          (‖x - x₀‖⁻¹) ^ 2 * ∑ i : Fin d, (x - x₀) i * (x - x₀) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsq : ∑ i : Fin d, (x - x₀) i * (x - x₀) i = ‖x - x₀‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [sq]
      rw [hsum, hsq]
      have hne : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
      field_simp [hne]
    rw [hvv, smul_eq_mul, div_eq_inv_mul]
  rw [tubularMeanCurvature_def, hhess, Matrix.trace_neg, neg_neg, htr_sph]

/-- Total boundary mean curvature of an open ball `Metric.ball x₀ R` (`0 < d`, `0 < R`):
for `y ∈ frontier (Metric.ball x₀ R)`,
`boundaryTotalMeanCurvature (Metric.ball x₀ R) y = (d - 1) / R`. -/
theorem boundaryTotalMeanCurvature_ball (hd : 0 < d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier (Metric.ball x₀ R)) :
    boundaryTotalMeanCurvature (Metric.ball x₀ R) y = ((d : ℝ) - 1) / R := by
  have hy_sph : y ∈ Metric.sphere x₀ R := by rwa [frontier_ball x₀ hR.ne'] at hy
  have hnorm : ‖y - x₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy_sph
  have hne : y ≠ x₀ := fun h ↦ by subst h; simp at hnorm; linarith
  rw [boundaryTotalMeanCurvature_def, tubularMeanCurvature_ball hd x₀ hR hne, hnorm]

/-- Non-vacuity witness: every open Euclidean ball `Metric.ball x₀ R` (`2 ≤ d`, `0 < R`) is
strictly mean-convex. -/
theorem isStrictlyMeanConvexDomain_ball (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) : IsStrictlyMeanConvexDomain (Metric.ball x₀ R) := by
  intro y hy
  rw [boundaryTotalMeanCurvature_ball (by omega) x₀ hR hy]
  have hd_gt : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  exact div_pos (sub_pos.mpr hd_gt) hR

/-- Separation non-example: in dimension `1`, the open unit ball `Metric.ball 0 1` has boundary
mean curvature `0` and is therefore not strictly mean-convex. -/
theorem not_isStrictlyMeanConvexDomain_ball_fin1 :
    ¬ IsStrictlyMeanConvexDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro hmc
  let y : EuclideanSpace ℝ (Fin 1) := stdBasisVec 0
  have hy : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact norm_stdBasisVec 0
  have hpos := hmc y hy
  rw [boundaryTotalMeanCurvature_ball one_pos 0 zero_lt_one hy] at hpos
  norm_num at hpos

end MeanCurvatureDefs

/-! ### Tubular Compactness, Continuity, Hessian Orthogonality, and Principal-Curvature Trace -/

section TubularProperties

variable {d : ℕ}

/-- A closed signed-distance tube `closedTube (domainSignedDist Ω) δ` is compact whenever
`frontier Ω` is nonempty and bounded. -/
theorem isCompact_closedTube_domainSignedDist {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfr_ne : (frontier Ω).Nonempty) (hfr_bdd : Bornology.IsBounded (frontier Ω)) (δ : ℝ) :
    IsCompact (closedTube (domainSignedDist Ω) δ) := by
  have hclosed : IsClosed (closedTube (domainSignedDist Ω) δ) :=
    isClosed_closedTube (continuous_domainSignedDist Ω) δ
  by_cases hδ : δ < 0
  · have hempty : closedTube (domainSignedDist Ω) δ = ∅ := by
      ext x
      simp only [mem_closedTube_iff, mem_empty_iff_false, iff_false, not_le]
      exact hδ.trans_le (abs_nonneg _)
    rw [hempty]
    exact isCompact_empty
  · push Not at hδ
    obtain ⟨y₀, hy₀⟩ := hfr_ne
    obtain ⟨C, hC⟩ := hfr_bdd.subset_closedBall y₀
    have hsub : closedTube (domainSignedDist Ω) δ ⊆ Metric.closedBall y₀ (δ + 1 + C) := by
      intro x hx
      have hinf_lt : Metric.infDist x (frontier Ω) < δ + 1 := by
        rw [← abs_domainSignedDist_eq_infDist Ω x]
        exact (mem_closedTube_iff.mp hx).trans_lt (lt_add_one δ)
      obtain ⟨y, hy_fr, hdist⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp hinf_lt
      have hy_cb : dist y y₀ ≤ C := hC hy_fr
      rw [Metric.mem_closedBall]
      calc dist x y₀ ≤ dist x y + dist y y₀ := dist_triangle x y y₀
        _ ≤ (δ + 1) + C := add_le_add hdist.le hy_cb
        _ = δ + 1 + C := rfl
    exact (isCompact_closedBall y₀ (δ + 1 + C)).of_isClosed_subset hclosed hsub

/-- On any reach tube `openTube (domainSignedDist Ω) R₀` of a nonempty `C^2` bounded domain
(`0 < d`), `D² d_∂(x) ∇ d_∂(x) = 0`. -/
theorem matVecMul_euclideanHessian_domainSignedDist_gradient
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube (domainSignedDist Ω) R₀) :
    matVecMul (euclideanHessian (domainSignedDist Ω) x) (gradient (domainSignedDist Ω) x) = 0 := by
  have hU : IsOpen (openTube (domainSignedDist Ω) R₀) :=
    isOpen_openTube (continuous_domainSignedDist Ω) R₀
  have hC2 : ContDiffOn ℝ 2 (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) :=
    (contDiffOn_domainSignedDist hd hk hΩ hΩne hR₀ hreach).of_le
      (by exact_mod_cast hk)
  have heik := isEikonalOn_domainSignedDist hd (by omega) hΩ hΩne hR₀ hreach
  exact matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx

/-- On any reach tube `openTube (domainSignedDist Ω) R₀` of a nonempty `C^2` bounded domain
(`0 < d`), `tubularMeanCurvature Ω` is continuous. -/
theorem continuousOn_tubularMeanCurvature {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k) (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω)) :
    ContinuousOn (tubularMeanCurvature Ω) (openTube (domainSignedDist Ω) R₀) := by
  have hU : IsOpen (openTube (domainSignedDist Ω) R₀) :=
    isOpen_openTube (continuous_domainSignedDist Ω) R₀
  have hC2 : ContDiffOn ℝ 2 (domainSignedDist Ω) (openTube (domainSignedDist Ω) R₀) :=
    (contDiffOn_domainSignedDist hd hk hΩ hΩne hR₀ hreach).of_le
      (by exact_mod_cast hk)
  have hcd_tr : ContDiffOn ℝ (0 : WithTop ℕ∞)
      (fun x ↦ (euclideanHessian (domainSignedDist Ω) x).trace)
      (openTube (domainSignedDist Ω) R₀) := by
    rw [show (fun x ↦ (euclideanHessian (domainSignedDist Ω) x).trace) =
        fun x ↦ ∑ i : Fin d, euclideanHessian (domainSignedDist Ω) x i i from
      funext fun x ↦ by simp [Matrix.trace]]
    exact ContDiffOn.sum fun i _ ↦ contDiffOn_euclideanHessian_apply (n := 0) hU hC2 i i
  rw [show tubularMeanCurvature Ω =
      fun x ↦ -(euclideanHessian (domainSignedDist Ω) x).trace from
    funext (tubularMeanCurvature_def Ω)]
  exact hcd_tr.continuousOn.neg

/-- On a nonempty strictly mean-convex `C^2` bounded domain (`0 < d`),
`boundaryTotalMeanCurvature Ω` attains a strictly positive minimum `H₀ > 0` on the compact boundary
`frontier Ω`. -/
theorem exists_boundary_meanCurvature_min_of_isStrictlyMeanConvex
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) (hmc : IsStrictlyMeanConvexDomain Ω) :
    ∃ H₀ > 0, ∀ y ∈ frontier Ω, H₀ ≤ boundaryTotalMeanCurvature Ω y := by
  obtain ⟨R₀, hR₀, hreach⟩ := federerReachEdist_frontier_pos_of_isCkBoundedDomain hd hk hΩ hΩne
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hfr_cp : IsCompact (frontier Ω) := hΩ.isCompact_frontier
  have hfr_sub : frontier Ω ⊆ openTube (domainSignedDist Ω) R₀ := fun y hy ↦ by
    have hy0 := (domainSignedDist_eq_zero_iff hΩ.isOpen hfr_ne y).mpr hy
    simpa [mem_openTube_iff, hy0] using hR₀
  have hcont : ContinuousOn (boundaryTotalMeanCurvature Ω) (frontier Ω) :=
    (continuousOn_tubularMeanCurvature hd hk hΩ hΩne hR₀ hreach).mono hfr_sub
  obtain ⟨y₀, hy₀, hmin⟩ := hfr_cp.exists_isMinOn hfr_ne hcont
  exact ⟨boundaryTotalMeanCurvature Ω y₀, hmc y₀ hy₀, fun y hy ↦ hmin hy⟩

private lemma trace_eq_sum_orthonormalBasis {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    M.trace = ∑ k : Fin n, ⟪b k, matVecMul M (b k)⟫ := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap
  have hmat_std : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L = M := by
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, L,
      ContinuousLinearMap.coe_coe, ← matVecMul_def, ← stdBasisVec_eq_basisFun,
      matVecMul_stdBasisVec_apply]
  have htr_L : M.trace = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L := by
    rw [← hmat_std, ← LinearMap.trace_eq_matrix_trace]
  rw [htr_L, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

/-- Principal-curvature Weingarten trace formula: at any point
`x ∈ openTube (domainSignedDist Ω) R₀` of a nonempty `C^2` bounded domain in `ℝ^{d+1}`, letting
`y := Metric.nearestPointProj (frontier Ω) x` and `s := domainSignedDist Ω x`, there exist
outward-normal principal curvatures `κ : Fin d → ℝ` and a principal orthonormal basis `b` at `y`
diagonalizing `D² d_∂(y)` such that `0 < 1 - s * κ i` for all `i` and
`tubularMeanCurvature Ω x = ∑ i, κ i / (1 - s * κ i)`. -/
theorem tubular_neg_trace_euclideanHessian_eq_sum
    {Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))} {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ openTube (domainSignedDist Ω) R₀) :
    let φ := domainSignedDist Ω
    let y := Metric.nearestPointProj (frontier Ω) x
    let s := φ x
    ∃ (κ : Fin d → ℝ)
      (b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))),
      b (Fin.last d) = gradient φ y ∧
      (∀ i : Fin d, matVecMul (euclideanHessian φ y) (b i.castSucc) = (-κ i) • b i.castSucc) ∧
      (∀ i : Fin d, 0 < 1 - s * κ i) ∧
      tubularMeanCurvature Ω x = ∑ i : Fin d, κ i / (1 - s * κ i) := by
  intro φ y s
  have hcont : Continuous φ := continuous_domainSignedDist Ω
  have hU : IsOpen (openTube φ R₀) := isOpen_openTube hcont R₀
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R₀) :=
    (contDiffOn_domainSignedDist (Nat.zero_lt_succ d) hk hΩ hΩne hR₀ hreach).of_le
      (by exact_mod_cast hk)
  have heik := isEikonalOn_domainSignedDist (Nat.zero_lt_succ d) (by omega) hΩ hΩne hR₀ hreach
  have hy_eq : y = closestPointMap φ x :=
    (closestPointMap_domainSignedDist_eq_nearestPointProj (Nat.zero_lt_succ d) (by omega)
      hΩ hΩne hR₀ hreach hx).symm
  have hy_lvl : y ∈ levelSet φ 0 := by
    rw [hy_eq]; exact closestPointMap_mem_levelSet_zero hcont hC2 heik hx
  have hφy : φ y = 0 := mem_levelSet_iff.mp hy_lvl
  have hy_tube : y ∈ openTube φ R₀ := by simpa [mem_openTube_iff, hφy] using hR₀
  obtain ⟨κ_raw, b, hb_last, hb_eig, _⟩ :=
    exists_principal_orthonormalBasis hU hC2 heik hy_tube
  let κ : Fin d → ℝ := fun i ↦ -(κ_raw i)
  have hb_eig' : ∀ i : Fin d, matVecMul (euclideanHessian φ y) (b i.castSucc) =
      (-κ i) • b i.castSucc := fun i ↦ by
    simpa [κ] using hb_eig i
  have hs_abs : |s| < R₀ := mem_openTube_iff.mp hx
  have hpos : ∀ i : Fin d, 0 < 1 - s * κ i := fun i ↦ by
    let g : ℝ → ℝ := fun t ↦ 1 - t * κ i
    have hg_cont : Continuous g := by fun_prop
    have hg_ne : ∀ t ∈ uIcc 0 s, g t ≠ 0 := fun t ht hzero ↦ by
      have ht_abs : |t| < R₀ := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIcc_of_le hs0] at ht
          have ht_le : |t| ≤ |s| := by
            rw [abs_of_nonneg ht.1, abs_of_nonneg hs0]
            exact ht.2
          exact lt_of_le_of_lt ht_le hs_abs
        · rw [uIcc_of_ge hs0] at ht
          have ht_le : |t| ≤ |s| := by
            rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]
            linarith [ht.1]
          exact lt_of_le_of_lt ht_le hs_abs
      have hdet : IsUnit (weingartenShiftMatrix φ t y).det :=
        isUnit_det_weingartenShiftMatrix hcont hC2 heik hy_tube
          (by simpa [hφy] using ht_abs)
      have hWb : matVecMul (weingartenShiftMatrix φ t y) (b i.castSucc) = 0 := by
        rw [matVecMul_weingartenShiftMatrix_of_eigenvector (hb_eig' i)]
        have hcoeff : 1 + t * (-κ i) = 0 := by simpa [g, mul_neg, sub_eq_add_neg] using hzero
        rw [hcoeff, zero_smul]
      have h0 : b i.castSucc = 0 := by
        have hinv := matVecMul_inv_mul hdet (b i.castSucc)
        rw [hWb, matVecMul_zero] at hinv
        exact hinv.symm
      exact b.orthonormal.ne_zero i.castSucc h0
    by_contra hle
    push Not at hle
    have h0mem : (0 : ℝ) ∈ uIcc (g 0) (g s) := by
      rw [uIcc_of_ge (by simpa [g] using hle.trans zero_le_one)]
      exact ⟨hle, by simp [g]⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_uIcc hg_cont.continuousOn h0mem
    exact hg_ne t ht hgt
  refine ⟨κ, b, hb_last, hb_eig', hpos, ?_⟩
  have htr_x := trace_eq_sum_orthonormalBasis (euclideanHessian φ x) b
  rw [Fin.sum_univ_castSucc] at htr_x
  have hgrad_xy : gradient φ y = gradient φ x := by
    rw [hy_eq]
    exact gradient_closestPointMap_eq hcont hC2 heik hx
  have hlast_eig : ⟪b (Fin.last d), matVecMul (euclideanHessian φ x) (b (Fin.last d))⟫ = 0 := by
    rw [hb_last, hgrad_xy, matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx,
      inner_zero_right]
  have hx_shift : levelShiftMap φ s y = x := by
    rw [levelShiftMap_def, hgrad_xy, hy_eq, closestPointMap_def]
    abel
  have hcast_eig : ∀ i : Fin d,
      ⟪b i.castSucc, matVecMul (euclideanHessian φ x) (b i.castSucc)⟫ =
        -(κ i / (1 - s * κ i)) := fun i ↦ by
    by_cases hs0 : s = 0
    · have hyx : x = y := by
        rw [← hx_shift, hs0, levelShiftMap_zero]
      rw [hyx, hb_eig' i, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one, one_pow, mul_one, hs0, zero_mul, sub_zero, div_one]
    · have hinv : (weingartenShiftMatrix φ s y)⁻¹ = weingartenRetractMatrix φ s x := by
        rw [← hx_shift]
        exact weingartenShiftMatrix_inv_eq_weingartenRetractMatrix hcont hC2 heik hy_tube
          (by simpa [hφy] using hs_abs)
      have hdet : IsUnit (weingartenShiftMatrix φ s y).det :=
        isUnit_det_weingartenShiftMatrix hcont hC2 heik hy_tube (by simpa [hφy] using hs_abs)
      have hshift_eig : matVecMul (weingartenShiftMatrix φ s y) (b i.castSucc) =
          (1 - s * κ i) • b i.castSucc := by
        rw [matVecMul_weingartenShiftMatrix_of_eigenvector (hb_eig' i)]
        ring_nf
      have hinv_apply : matVecMul (weingartenRetractMatrix φ s x) (b i.castSucc) =
          (1 - s * κ i)⁻¹ • b i.castSucc := by
        have h1 := congrArg (matVecMul (weingartenShiftMatrix φ s y)⁻¹) hshift_eig
        rw [matVecMul_inv_mul hdet, matVecMul_smul, hinv] at h1
        have hne : 1 - s * κ i ≠ 0 := (hpos i).ne'
        calc matVecMul (weingartenRetractMatrix φ s x) (b i.castSucc)
            = (1 - s * κ i)⁻¹ • ((1 - s * κ i) •
                matVecMul (weingartenRetractMatrix φ s x) (b i.castSucc)) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (1 - s * κ i)⁻¹ • b i.castSucc := by rw [← h1]
      have hretract : b i.castSucc - s • matVecMul (euclideanHessian φ x) (b i.castSucc) =
          (1 - s * κ i)⁻¹ • b i.castSucc := by
        rwa [matVecMul_weingartenRetractMatrix] at hinv_apply
      have hhess_eig : matVecMul (euclideanHessian φ x) (b i.castSucc) =
          (-(κ i / (1 - s * κ i))) • b i.castSucc := by
        have hs_smul : s • matVecMul (euclideanHessian φ x) (b i.castSucc) =
            (1 - (1 - s * κ i)⁻¹) • b i.castSucc := by
          calc s • matVecMul (euclideanHessian φ x) (b i.castSucc)
              = b i.castSucc -
                  (b i.castSucc - s • matVecMul (euclideanHessian φ x) (b i.castSucc)) := by
                abel
            _ = b i.castSucc - (1 - s * κ i)⁻¹ • b i.castSucc := by rw [hretract]
            _ = (1 - (1 - s * κ i)⁻¹) • b i.castSucc := by rw [sub_smul, one_smul]
        have hne : 1 - s * κ i ≠ 0 := (hpos i).ne'
        have hcoeff : s⁻¹ * (1 - (1 - s * κ i)⁻¹) = -(κ i / (1 - s * κ i)) := by
          field_simp [hs0, hne]
          ring
        calc matVecMul (euclideanHessian φ x) (b i.castSucc)
            = s⁻¹ • (s • matVecMul (euclideanHessian φ x) (b i.castSucc)) := by
              rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
          _ = (s⁻¹ * (1 - (1 - s * κ i)⁻¹)) • b i.castSucc := by
              rw [hs_smul, smul_smul]
          _ = (-(κ i / (1 - s * κ i))) • b i.castSucc := by rw [hcoeff]
      rw [hhess_eig, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one, one_pow, mul_one]
  rw [tubularMeanCurvature_def, htr_x, hlast_eig, add_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcast_eig i, neg_neg]

end TubularProperties

/-! ### Uniform Tubular Mean-Curvature and Hessian Bounds -/

section TubularBounds

variable {d : ℕ}

/-- **Uniform tubular mean-curvature lower bound**: for a nonempty strictly mean-convex `C^k`
bounded domain (`2 ≤ k`, `0 < d`) and any margin `δ_b > 0`, there exist `δ ∈ (0, δ_b]` and
`H₀ > 0` such that `domainSignedDist Ω` is eikonal and `C^k` on `openTube (domainSignedDist Ω) δ`,
`H₀ ≤ boundaryTotalMeanCurvature Ω y` on `frontier Ω`, and `H₀ / 2 ≤ tubularMeanCurvature Ω x`
on `openTube (domainSignedDist Ω) δ`. -/
theorem exists_tubular_meanCurvature_pos_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) (hmc : IsStrictlyMeanConvexDomain Ω)
    {δ_b : ℝ} (hδ_b : 0 < δ_b) :
    ∃ (δ H₀ : ℝ), 0 < δ ∧ δ ≤ δ_b ∧ 0 < H₀ ∧
      ENNReal.ofReal δ ≤ Metric.federerReachEdist (frontier Ω) ∧
      IsEikonalOn (domainSignedDist Ω) (openTube (domainSignedDist Ω) δ) ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) (domainSignedDist Ω) (openTube (domainSignedDist Ω) δ) ∧
      (∀ y ∈ frontier Ω, H₀ ≤ boundaryTotalMeanCurvature Ω y) ∧
      (∀ x ∈ openTube (domainSignedDist Ω) δ, H₀ / 2 ≤ tubularMeanCurvature Ω x) := by
  let φ := domainSignedDist Ω
  obtain ⟨R₀, hR₀, hreach, heik, hCd⟩ :=
    exists_tubular_contDiffOn_eikonal_domainSignedDist hd hk hΩ hΩne
  obtain ⟨H₀, hH₀_pos, hH₀_min⟩ :=
    exists_boundary_meanCurvature_min_of_isStrictlyMeanConvex hd hk hΩ hΩne hmc
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hfr_bdd : Bornology.IsBounded (frontier Ω) := hΩ.isCompact_frontier.isBounded
  let R₁ : ℝ := min (R₀ / 2) δ_b
  have hR₁_pos : 0 < R₁ := lt_min (half_pos hR₀) hδ_b
  have hR₁_lt : R₁ < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hcl_sub : closedTube φ R₁ ⊆ openTube φ R₀ := fun x hx ↦
    (mem_closedTube_iff.mp hx).trans_lt hR₁_lt
  have hcl_cp : IsCompact (closedTube φ R₁) :=
    isCompact_closedTube_domainSignedDist hfr_ne hfr_bdd R₁
  have hH_cont : ContinuousOn (tubularMeanCurvature Ω) (closedTube φ R₁) :=
    (continuousOn_tubularMeanCurvature hd hk hΩ hΩne hR₀ hreach).mono hcl_sub
  have hH_uc : UniformContinuousOn (tubularMeanCurvature Ω) (closedTube φ R₁) :=
    hcl_cp.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at hH_uc
  obtain ⟨r, hr_pos, hr⟩ := hH_uc (H₀ / 2) (half_pos hH₀_pos)
  let δ : ℝ := min R₁ r
  have hδ_pos : 0 < δ := lt_min hR₁_pos hr_pos
  have hδ_le_R₁ : δ ≤ R₁ := min_le_left _ _
  have hδ_le_δb : δ ≤ δ_b := hδ_le_R₁.trans (min_le_right _ _)
  have hδ_le_R₀ : δ ≤ R₀ := hδ_le_R₁.trans hR₁_lt.le
  have htube_sub_R₁ : openTube φ δ ⊆ closedTube φ R₁ := fun x hx ↦
    mem_closedTube_iff.mpr (le_trans (le_of_lt (mem_openTube_iff.mp hx)) hδ_le_R₁)
  have htube_sub_R₀ : openTube φ δ ⊆ openTube φ R₀ := fun x hx ↦
    lt_of_lt_of_le (mem_openTube_iff.mp hx) hδ_le_R₀
  have hreach_δ : ENNReal.ofReal δ ≤ Metric.federerReachEdist (frontier Ω) :=
    (ENNReal.ofReal_le_ofReal hδ_le_R₀).trans hreach
  refine ⟨δ, H₀, hδ_pos, hδ_le_δb, hH₀_pos, hreach_δ, heik.mono htube_sub_R₀,
    hCd.mono htube_sub_R₀, hH₀_min, fun x hx ↦ ?_⟩
  have hx_R₀ : x ∈ openTube φ R₀ := htube_sub_R₀ hx
  let y : EuclideanSpace ℝ (Fin d) := Metric.nearestPointProj (frontier Ω) x
  have hx_unp : x ∈ Metric.unpSet (frontier Ω) :=
    Metric.infDist_lt_subset_unpSet_of_le_federerReachEdist hfr_ne isClosed_frontier hreach
      (mem_openTube_domainSignedDist_iff.mp hx_R₀)
  have hy_fr : y ∈ frontier Ω := Metric.nearestPointProj_mem_of_mem_unpSet hx_unp
  have hy_zero : φ y = 0 := (domainSignedDist_eq_zero_iff hΩ.isOpen hfr_ne y).mpr hy_fr
  have hy_R₁ : y ∈ closedTube φ R₁ := by
    rw [mem_closedTube_iff, hy_zero, abs_zero]
    exact hR₁_pos.le
  have hx_R₁ : x ∈ closedTube φ R₁ := htube_sub_R₁ hx
  have hdist_xy : dist x y < r := by
    have hinf : dist x y = Metric.infDist x (frontier Ω) :=
      Metric.dist_nearestPointProj_of_mem_unpSet hx_unp
    rw [hinf, ← abs_domainSignedDist_eq_infDist Ω x]
    have hx_lt : |φ x| < δ := mem_openTube_iff.mp hx
    exact hx_lt.trans_le (min_le_right _ _)
  have hdiff := hr x hx_R₁ y hy_R₁ hdist_xy
  rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
  have hy_bound : H₀ ≤ tubularMeanCurvature Ω y := hH₀_min y hy_fr
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Uniform `ℓ²` operator-norm bound for `D² d_∂` on any strictly smaller open tube
`openTube (domainSignedDist Ω) δ` (`δ < R₀`) of a nonempty `C^2` bounded domain (`0 < d`). -/
theorem exists_euclideanHessian_norm_bound_openTube
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (hΩ : IsCkBoundedDomain k Ω) (hΩne : Ω.Nonempty) {R₀ δ : ℝ} (hR₀ : 0 < R₀)
    (hreach : ENNReal.ofReal R₀ ≤ Metric.federerReachEdist (frontier Ω))
    (hδR : δ < R₀) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ x ∈ openTube (domainSignedDist Ω) δ,
        ‖euclideanHessian (domainSignedDist Ω) x‖ ≤ K₂ := by
  let φ := domainSignedDist Ω
  have hU : IsOpen (openTube φ R₀) := isOpen_openTube (continuous_domainSignedDist Ω) R₀
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R₀) :=
    (contDiffOn_domainSignedDist hd hk hΩ hΩne hR₀ hreach).of_le
      (by exact_mod_cast hk)
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isCkBoundedDomain hd hΩ hΩne
  have hfr_bdd : Bornology.IsBounded (frontier Ω) := hΩ.isCompact_frontier.isBounded
  have hcl_sub : closedTube φ δ ⊆ openTube φ R₀ := fun x hx ↦
    (mem_closedTube_iff.mp hx).trans_lt hδR
  have hcl_cp : IsCompact (closedTube φ δ) :=
    isCompact_closedTube_domainSignedDist hfr_ne hfr_bdd δ
  have hcont_entries : ∀ i j : Fin d, ContinuousOn (fun x ↦ euclideanHessian φ x i j)
      (closedTube φ δ) := fun i j ↦
    ((contDiffOn_euclideanHessian_apply (n := 0) hU hC2 i j).continuousOn).mono hcl_sub
  have hbound_entry : ∀ i j : Fin d, ∃ C : ℝ, ∀ x ∈ closedTube φ δ,
      |euclideanHessian φ x i j| ≤ C := fun i j ↦ by
    obtain ⟨C, hC⟩ := hcl_cp.exists_bound_of_continuousOn (hcont_entries i j)
    exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose C hC using hbound_entry
  let K₂ : ℝ := ∑ i : Fin d, ∑ j : Fin d, max (C i j) 0
  have hK₂_nn : 0 ≤ K₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  refine ⟨K₂, hK₂_nn, fun x hx ↦ ?_⟩
  have hx_cl : x ∈ closedTube φ δ := openTube_subset_closedTube φ δ hx
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK₂_nn fun v ↦ ?_
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x) v‖
      = ‖matVecMul (euclideanHessian φ x) v‖ := rfl
    _ = ‖∑ i : Fin d, (matVecMul (euclideanHessian φ x) v i) • stdBasisVec i‖ := by
        rw [sum_smul_stdBasisVec]
    _ ≤ ∑ i : Fin d, ‖(matVecMul (euclideanHessian φ x) v i) • stdBasisVec i‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin d, |∑ j : Fin d, euclideanHessian φ x i j * v j| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, norm_stdBasisVec, mul_one, matVecMul_apply]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |euclideanHessian φ x i j| * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j ↦ euclideanHessian φ x i j * v j) Finset.univ
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, max (C i j) 0 * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hij : |euclideanHessian φ x i j| ≤ max (C i j) 0 :=
          (hC i j x hx_cl).trans (le_max_left _ _)
        have hvj : |v j| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul hij hvj (abs_nonneg _) (le_max_right _ _)
    _ = K₂ * ‖v‖ := by
        simp_rw [← Finset.sum_mul, K₂]

end TubularBounds

end EuclideanGeometry
