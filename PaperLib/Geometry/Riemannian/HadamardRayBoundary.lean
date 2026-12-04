/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BusemannFunction
public import PaperLib.Geometry.Riemannian.CartanHadamard
public import PaperLib.Geometry.Riemannian.PiecewiseHolonomy

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Geodesic Ray Boundary and Unnormalized Busemann Functions on Hadamard Manifolds

This module develops the geodesic ray cone boundary and unnormalized Busemann functions on
Cartan–Hadamard manifolds (`Manifold.IsHadamardManifold`):

1. **Asymptotic geodesic rays and cone boundary**: `Manifold.RayPoint`, `Manifold.RayAsymptotic`,
   the geodesic ray cone boundary `Manifold.GeodesicRayBoundary`, its `ℝ≥0`-cone structure and norm
   `Manifold.rayBoundaryNorm`, and the canonical bijection `Manifold.rayBoundaryEquivTangentSpace`.
2. **Unnormalized Busemann functions**: `Manifold.unnormBusemann`, asymptotic limit formula,
   `‖u‖`-Lipschitz regularity, geodesic convexity, and asymptotic-ray constant difference
   `Manifold.unnormBusemann_sub_eq_const_of_rayAsymptotic`.
3. **Asymptotic parallel transport limit**:
   `Manifold.tendsto_hadamardGeodesicParallelTransport_comp_of_asymptotic`.
4. **Differentiability and gradient along geodesic rays**:
   `Manifold.hasMFDerivAt_unnormBusemann_along_ray` and
   `Manifold.mgradient_unnormBusemann_along_ray` via a two-sided smooth barrier squeeze, plus
   evaluation along a ray `Manifold.rayBoundaryEquivTangentSpace_rayPoint_eval`.
5. **Concrete model witness**: non-vacuity verification on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Manifold.RayPoint`, `Manifold.RayAsymptotic`, `Manifold.GeodesicRayBoundary`,
  `Manifold.rayBoundaryNorm`, `Manifold.rayBoundaryEquivTangentSpace`.
* `Manifold.unnormBusemann`, `Manifold.tendsto_unnormBusemann`,
  `Manifold.lipschitzWith_unnormBusemann`, `Manifold.convexOn_unnormBusemann_geodesic`,
  `Manifold.unnormBusemann_sub_eq_const_of_rayAsymptotic`.
* `Manifold.tendsto_hadamardGeodesicParallelTransport_comp_of_asymptotic`.
* `Manifold.hasMFDerivAt_unnormBusemann_along_ray`,
  `Manifold.mgradient_unnormBusemann_along_ray`,
  `Manifold.rayBoundaryEquivTangentSpace_rayPoint_eval`.
* `Manifold.euclideanSpace_fin_two_rayBoundary_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold
open Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Manifold

/-! ### 1. Asymptotic geodesic rays and geodesic ray cone boundary -/

section RayBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

section RayDefs

variable (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

/-- A geodesic ray parameterized by its base point `base : M` and initial velocity
`dir : T_{base} M`. -/
@[ext]
structure RayPoint where
  /-- Base point of the geodesic ray. -/
  base : M
  /-- Initial velocity vector at `base`. -/
  dir : TangentSpace I base

end RayDefs

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

/-- Evaluation of a `RayPoint` at time `t : ℝ` via the Riemannian exponential map. -/
@[expose] def RayPoint.eval (r : RayPoint I M) (t : ℝ) : M :=
  riemannianExp I M r.base (t • r.dir)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Definitional unfolding of `RayPoint.eval`. -/
theorem RayPoint.eval_def (r : RayPoint I M) :
    RayPoint.eval I r = fun t ↦ riemannianExp I M r.base (t • r.dir) := by
  funext t
  rw [RayPoint.eval]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Evaluating a `RayPoint` at time `t`. -/
@[simp]
theorem RayPoint.eval_apply (r : RayPoint I M) (t : ℝ) :
    r.eval I t = riemannianExp I M r.base (t • r.dir) := by rw [RayPoint.eval]

omit [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M] in
/-- Evaluating a `RayPoint` at `t = 0` gives its base point. -/
theorem RayPoint.eval_zero (r : RayPoint I M) : r.eval I 0 = r.base := by
  simp [RayPoint.eval_apply]

private lemma dist_base_rayPoint_eval (r : RayPoint I M) (t : ℝ) :
    dist r.base (r.eval I t) = |t| * ‖r.dir‖ := by
  rw [RayPoint.eval_apply, ← norm_hadamardLog I, hadamardLog_riemannianExp, norm_smul,
    Real.norm_eq_abs]

private lemma dist_rayPoint_eval (r : RayPoint I M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (r.eval I s) (r.eval I t) = |s - t| * ‖r.dir‖ := by
  have hmin : dist r.base (riemannianExp I M r.base (max s t • r.dir)) = ‖max s t • r.dir‖ := by
    rw [← norm_hadamardLog I, hadamardLog_riemannianExp]
  simpa only [RayPoint.eval_apply] using
    dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin
      ⟨hs, le_max_left s t⟩ ⟨ht, le_max_right s t⟩

/-- Two geodesic rays are **asymptotic** when the distance between `r₁.eval t` and `r₂.eval t`
remains uniformly bounded for all `t ≥ 0`. -/
def RayAsymptotic (r₁ r₂ : RayPoint I M) : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → dist (r₁.eval I t) (r₂.eval I t) ≤ C

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Definitional unfolding of `RayAsymptotic`. -/
theorem rayAsymptotic_def (r₁ r₂ : RayPoint I M) :
    RayAsymptotic I r₁ r₂ =
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → dist (r₁.eval I t) (r₂.eval I t) ≤ C) := by rw [RayAsymptotic]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Characterization of `RayAsymptotic`. -/
theorem rayAsymptotic_iff {r₁ r₂ : RayPoint I M} :
    RayAsymptotic I r₁ r₂ ↔
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → dist (r₁.eval I t) (r₂.eval I t) ≤ C := Iff.rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Asymptotic equivalence of geodesic rays is an equivalence relation. -/
theorem equivalence_rayAsymptotic : Equivalence (RayAsymptotic I (M := M)) where
  refl _ := ⟨0, fun t _ ↦ by simp⟩
  symm := fun ⟨C, hC⟩ ↦ ⟨C, fun t ht ↦ by simpa only [dist_comm] using hC t ht⟩
  trans := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦
    ⟨C₁ + C₂, fun t ht ↦ (dist_triangle _ _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩

variable (M) in
/-- Setoid of geodesic rays modulo bounded-distance asymptotic equivalence. -/
@[expose] def raySetoid : Setoid (RayPoint I M) :=
  ⟨RayAsymptotic I, equivalence_rayAsymptotic I⟩

variable (M) in
/-- The **geodesic ray cone boundary** `∂_∞ M` (the asymptotic classes of geodesic rays, not
normalized to unit speed). -/
abbrev GeodesicRayBoundary : Type _ :=
  Quotient (raySetoid I M)

/-- Asymptotic geodesic rays have equal initial speed `‖r₁.dir‖ = ‖r₂.dir‖`. -/
theorem rayAsymptotic_norm_eq {r₁ r₂ : RayPoint I M} (h : RayAsymptotic I r₁ r₂) :
    ‖r₁.dir‖ = ‖r₂.dir‖ := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 le_rfl)
  by_contra hne
  have hd_pos : 0 < |‖r₁.dir‖ - ‖r₂.dir‖| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := (dist r₁.base r₂.base + C + 1) / |‖r₁.dir‖ - ‖r₂.dir‖|
  have ht_nn : 0 ≤ t :=
    (div_pos (by linarith [dist_nonneg (x := r₁.base) (y := r₂.base)]) hd_pos).le
  have h1 : t * ‖r₁.dir‖ ≤ dist r₁.base r₂.base + t * ‖r₂.dir‖ + C := by
    have htri := dist_triangle4 r₁.base r₂.base (r₂.eval I t) (r₁.eval I t)
    rw [dist_base_rayPoint_eval I r₁ t, dist_base_rayPoint_eval I r₂ t, abs_of_nonneg ht_nn,
      dist_comm (r₂.eval I t)] at htri
    linarith [hC t ht_nn]
  have h2 : t * ‖r₂.dir‖ ≤ dist r₁.base r₂.base + t * ‖r₁.dir‖ + C := by
    have htri := dist_triangle4 r₂.base r₁.base (r₁.eval I t) (r₂.eval I t)
    rw [dist_base_rayPoint_eval I r₂ t, dist_base_rayPoint_eval I r₁ t, abs_of_nonneg ht_nn,
      dist_comm r₂.base r₁.base] at htri
    linarith [hC t ht_nn]
  have habs : t * |‖r₁.dir‖ - ‖r₂.dir‖| ≤ dist r₁.base r₂.base + C := by
    rw [← abs_of_nonneg ht_nn, ← abs_mul, mul_sub]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hmul : t * |‖r₁.dir‖ - ‖r₂.dir‖| = dist r₁.base r₂.base + C + 1 :=
    div_mul_cancel₀ _ hd_pos.ne'
  linarith

/-- Speed norm on the geodesic ray cone boundary. -/
def rayBoundaryNorm : GeodesicRayBoundary I M → ℝ :=
  Quotient.lift (fun r ↦ ‖r.dir‖) fun _ _ h ↦ rayAsymptotic_norm_eq I h

/-- Definitional unfolding of `rayBoundaryNorm`. -/
theorem rayBoundaryNorm_def (ξ : GeodesicRayBoundary I M) :
    rayBoundaryNorm I ξ = Quotient.lift (fun r ↦ ‖r.dir‖) (fun _ _ h ↦
      rayAsymptotic_norm_eq I h) ξ := by rw [rayBoundaryNorm]

/-- Value of `rayBoundaryNorm` on a quotient class `⟦r⟧`. -/
@[simp]
theorem rayBoundaryNorm_mk (r : RayPoint I M) :
    rayBoundaryNorm I (Quotient.mk (raySetoid I M) r) = ‖r.dir‖ := by
  rw [rayBoundaryNorm, Quotient.lift_mk]

/-- Nonnegativity of `rayBoundaryNorm`. -/
theorem rayBoundaryNorm_nonneg (ξ : GeodesicRayBoundary I M) : 0 ≤ rayBoundaryNorm I ξ := by
  induction ξ using Quotient.ind with
  | _ r => exact norm_nonneg r.dir

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Scaling two asymptotic geodesic rays by `a : ℝ≥0` preserves asymptotic equivalence. -/
theorem rayAsymptotic_smul {r₁ r₂ : RayPoint I M} (a : ℝ≥0) (h : RayAsymptotic I r₁ r₂) :
    RayAsymptotic I ⟨r₁.base, (a : ℝ) • r₁.dir⟩ ⟨r₂.base, (a : ℝ) • r₂.dir⟩ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun t ht ↦ ?_⟩
  simpa only [RayPoint.eval_apply, smul_smul, mul_comm t (a : ℝ)] using
    hC ((a : ℝ) * t) (mul_nonneg a.coe_nonneg ht)

/-- Positive scalar scaling (`ℝ≥0`-cone action) on `GeodesicRayBoundary`. -/
instance instSMulNNRealGeodesicRayBoundary : SMul ℝ≥0 (GeodesicRayBoundary I M) where
  smul a := Quotient.lift (fun r ↦ Quotient.mk (raySetoid I M) ⟨r.base, (a : ℝ) • r.dir⟩)
    fun _ _ h ↦ Quotient.sound (rayAsymptotic_smul I a h)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Action of `ℝ≥0`-scaling on a ray equivalence class. -/
@[simp]
theorem smul_mk_geodesicRayBoundary (a : ℝ≥0) (r : RayPoint I M) :
    a • Quotient.mk (raySetoid I M) r =
      Quotient.mk (raySetoid I M) ⟨r.base, (a : ℝ) • r.dir⟩ := rfl

/-- Norm homogeneity under `ℝ≥0`-scaling on `GeodesicRayBoundary`. -/
@[simp]
theorem rayBoundaryNorm_smul (a : ℝ≥0) (ξ : GeodesicRayBoundary I M) :
    rayBoundaryNorm I (a • ξ) = (a : ℝ) * rayBoundaryNorm I ξ := by
  induction ξ using Quotient.ind with
  | _ r => simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg a.coe_nonneg]

/-- Two geodesic rays based at the same point `x` that are asymptotic must have the same
initial velocity. -/
theorem rayAsymptotic_unique_at (x : M) {u v : TangentSpace I x}
    (h : RayAsymptotic I ⟨x, u⟩ ⟨x, v⟩) : u = v := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 le_rfl)
  by_contra hne
  have huv : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := (C + 1) / ‖u - v‖
  have ht : 0 < t := div_pos (by linarith) huv
  have hbd : t * ‖u - v‖ ≤ C := by
    have hlog := norm_hadamardLog_sub_le_dist I x (riemannianExp I M x (t • u))
      (riemannianExp I M x (t • v))
    rw [hadamardLog_riemannianExp, hadamardLog_riemannianExp, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.le] at hlog
    exact hlog.trans (hC t ht.le)
  have hmul : t * ‖u - v‖ = C + 1 := div_mul_cancel₀ _ huv.ne'
  linarith

/-- Every geodesic ray `r` admits an asymptotic representative based at any point `x : M`. -/
theorem exists_asymptotic_at (x : M) (r : RayPoint I M) :
    ∃ u : TangentSpace I x, RayAsymptotic I ⟨x, u⟩ r := by
  let _ : ProperSpace (TangentSpace I x) := FiniteDimensional.proper ℝ (TangentSpace I x)
  let _ : IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  let uSeq : ℕ → TangentSpace I x := fun n ↦ ((n : ℝ) + 1)⁻¹ • hadamardLog I x (r.eval I (n + 1))
  let R : ℝ := ‖r.dir‖ + dist x r.base
  have hu_mem : ∀ n : ℕ, uSeq n ∈ Metric.closedBall (0 : TangentSpace I x) R := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖uSeq n‖ = ((n : ℝ) + 1)⁻¹ * dist x (r.eval I (n + 1)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), norm_hadamardLog]
      _ ≤ ((n : ℝ) + 1)⁻¹ * (dist x r.base + dist r.base (r.eval I (n + 1))) := by
          gcongr; exact dist_triangle _ _ _
      _ = ((n : ℝ) + 1)⁻¹ * dist x r.base + ‖r.dir‖ := by
          rw [dist_base_rayPoint_eval I r ((n : ℝ) + 1), abs_of_nonneg hn.le]
          field_simp [hn.ne']
      _ ≤ 1 * dist x r.base + ‖r.dir‖ := by
          gcongr; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = R := by simp [R, add_comm]
  obtain ⟨u, _, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_closedBall (0 : TangentSpace I x) R).tendsto_subseq hu_mem
  refine ⟨u, dist x r.base, fun t ht ↦ ?_⟩
  have hseg_lim : ∀ᶠ k in atTop,
      dist (riemannianExp I M x (t • uSeq (φ k))) (r.eval I t) ≤ dist x r.base := by
    filter_upwards [eventually_ge_atTop (Nat.ceil t)] with k hk
    have hTk : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    have ht_le : t ≤ (φ k : ℝ) + 1 := (Nat.le_ceil t).trans
      (by exact_mod_cast (hk.trans (hφ_mono.id_le k)).trans (Nat.le_succ _))
    let T : ℝ := (φ k : ℝ) + 1
    let s : ℝ := t / T
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hTk.le, (div_le_one hTk).mpr ht_le⟩
    have hseg1 := isGeodesicSegment_riemannianExp_hadamardLog I x (r.eval I T)
    have hseg2 := isGeodesicSegment_riemannianExp_hadamardLog I r.base (r.eval I T)
    have h1 : riemannianExp I M x (s • hadamardLog I x (r.eval I T)) =
        riemannianExp I M x (t • uSeq (φ k)) := by
      dsimp only [uSeq, s, T]; rw [smul_smul, div_eq_mul_inv]
    have h2 : riemannianExp I M r.base (s • hadamardLog I r.base (r.eval I T)) = r.eval I t := by
      dsimp only [s, T]
      rw [RayPoint.eval_apply, hadamardLog_riemannianExp, smul_smul, div_mul_cancel₀ _ hTk.ne',
        RayPoint.eval_apply]
    have hcat := hseg1.dist_le_add hseg2 hs_mem
    rw [h1, h2, dist_self, mul_zero, add_zero] at hcat
    exact hcat.trans (mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hs_mem.1))
  have hexp_cont : Continuous (riemannianExp I M x) := by
    simpa only [← funext (coe_hadamardExpDiffeomorph I x)] using
      (hadamardExpDiffeomorph I x).continuous
  have hcont :
      Continuous fun w : TangentSpace I x ↦ dist (riemannianExp I M x (t • w)) (r.eval I t) :=
    (hexp_cont.comp (continuous_const.smul continuous_id)).dist continuous_const
  exact le_of_tendsto (hcont.continuousAt.tendsto.comp hu_tend) (by simpa using hseg_lim)

private def rayBoundaryToTangent (x : M) : GeodesicRayBoundary I M → TangentSpace I x :=
  Quotient.lift (fun r ↦ (exists_asymptotic_at I x r).choose) fun r₁ r₂ h ↦
    rayAsymptotic_unique_at I x
      ((equivalence_rayAsymptotic I).trans (exists_asymptotic_at I x r₁).choose_spec
        ((equivalence_rayAsymptotic I).trans h
          ((equivalence_rayAsymptotic I).symm (exists_asymptotic_at I x r₂).choose_spec)))

private lemma rayBoundaryToTangent_mk (x : M) (r : RayPoint I M) :
    rayBoundaryToTangent I x (Quotient.mk (raySetoid I M) r) =
      (exists_asymptotic_at I x r).choose := rfl

/-- Canonical bijection between the geodesic ray cone boundary `∂_∞ M` and the tangent space
`T_x M` at any basepoint `x : M`, sending a ray equivalence class to its unique representative
velocity at `x`. -/
def rayBoundaryEquivTangentSpace (x : M) : GeodesicRayBoundary I M ≃ TangentSpace I x where
  toFun := rayBoundaryToTangent I x
  invFun u := Quotient.mk (raySetoid I M) ⟨x, u⟩
  left_inv ξ := by
    induction ξ using Quotient.ind with
    | _ r =>
      change Quotient.mk (raySetoid I M)
        ⟨x, rayBoundaryToTangent I x (Quotient.mk (raySetoid I M) r)⟩ =
        Quotient.mk (raySetoid I M) r
      rw [rayBoundaryToTangent_mk]
      exact Quotient.sound (exists_asymptotic_at I x r).choose_spec
  right_inv u := by
    change rayBoundaryToTangent I x (Quotient.mk (raySetoid I M) ⟨x, u⟩) = u
    rw [rayBoundaryToTangent_mk]
    exact rayAsymptotic_unique_at I x (exists_asymptotic_at I x ⟨x, u⟩).choose_spec

/-- The tangent vector `rayBoundaryEquivTangentSpace I x ⟦r⟧` represents the same asymptotic class
as `r`. -/
theorem rayAsymptotic_rayBoundaryEquivTangentSpace (x : M) (r : RayPoint I M) :
    RayAsymptotic I ⟨x, rayBoundaryEquivTangentSpace I x (Quotient.mk (raySetoid I M) r)⟩ r := by
  change RayAsymptotic I ⟨x, rayBoundaryToTangent I x (Quotient.mk (raySetoid I M) r)⟩ r
  rw [rayBoundaryToTangent_mk]
  exact (exists_asymptotic_at I x r).choose_spec

/-- Evaluating `rayBoundaryEquivTangentSpace` on a ray already based at `x`. -/
@[simp]
theorem rayBoundaryEquivTangentSpace_mk (x : M) (u : TangentSpace I x) :
    rayBoundaryEquivTangentSpace I x (Quotient.mk (raySetoid I M) ⟨x, u⟩) = u := by
  change rayBoundaryToTangent I x (Quotient.mk (raySetoid I M) ⟨x, u⟩) = u
  rw [rayBoundaryToTangent_mk]
  exact rayAsymptotic_unique_at I x (exists_asymptotic_at I x ⟨x, u⟩).choose_spec

/-- Inverse of `rayBoundaryEquivTangentSpace` creates the ray equivalence class based at `x`. -/
@[simp]
theorem rayBoundaryEquivTangentSpace_symm_apply (x : M) (u : TangentSpace I x) :
    (rayBoundaryEquivTangentSpace I x).symm u = Quotient.mk (raySetoid I M) ⟨x, u⟩ := by
  rw [Equiv.symm_apply_eq, rayBoundaryEquivTangentSpace_mk]

/-- Unfolding characterization for `rayBoundaryEquivTangentSpace`: its value on a ray class
`⟦r⟧` is the unique initial velocity `u ∈ T_x M` asymptotic to `r`. -/
theorem rayBoundaryEquivTangentSpace_eq (x : M) (r : RayPoint I M) (u : TangentSpace I x) :
    rayBoundaryEquivTangentSpace I x (Quotient.mk (raySetoid I M) r) = u ↔
      RayAsymptotic I ⟨x, u⟩ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact rayAsymptotic_rayBoundaryEquivTangentSpace I x r
  · exact rayAsymptotic_unique_at I x
      ((equivalence_rayAsymptotic I).trans (rayAsymptotic_rayBoundaryEquivTangentSpace I x r)
        ((equivalence_rayAsymptotic I).symm h))

/-- `rayBoundaryEquivTangentSpace I x` preserves the ray speed norm. -/
@[simp]
theorem norm_rayBoundaryEquivTangentSpace (x : M) (ξ : GeodesicRayBoundary I M) :
    ‖rayBoundaryEquivTangentSpace I x ξ‖ = rayBoundaryNorm I ξ := by
  induction ξ using Quotient.ind with
  | _ r => exact rayAsymptotic_norm_eq I (rayAsymptotic_rayBoundaryEquivTangentSpace I x r)

/-- `rayBoundaryEquivTangentSpace I x` is equivariant with respect to `ℝ≥0`-cone scaling. -/
@[simp]
theorem rayBoundaryEquivTangentSpace_smul (x : M) (a : ℝ≥0) (ξ : GeodesicRayBoundary I M) :
    rayBoundaryEquivTangentSpace I x (a • ξ) =
      (a : ℝ) • rayBoundaryEquivTangentSpace I x ξ := by
  induction ξ using Quotient.ind with
  | _ r =>
    rw [smul_mk_geodesicRayBoundary]
    have h1 := rayAsymptotic_rayBoundaryEquivTangentSpace I x ⟨r.base, (a : ℝ) • r.dir⟩
    have h2 := rayAsymptotic_smul I a (rayAsymptotic_rayBoundaryEquivTangentSpace I x r)
    exact rayAsymptotic_unique_at I x
      ((equivalence_rayAsymptotic I).trans h1 ((equivalence_rayAsymptotic I).symm h2))

/-- Along a geodesic ray `r`, the asymptotic velocity at `r.eval I t` is the parallel transport
of `r.dir` from `r.base` to `r.eval I t`. -/
@[simp]
theorem rayBoundaryEquivTangentSpace_rayPoint_eval (r : RayPoint I M) (t : ℝ) :
    rayBoundaryEquivTangentSpace I (r.eval I t) (Quotient.mk (raySetoid I M) r) =
      hadamardGeodesicParallelTransport I r.base (r.eval I t) r.dir := by
  by_cases ht : t = 0
  · subst ht
    rcases r with ⟨b, d⟩
    have h0 : RayPoint.eval I ⟨b, d⟩ 0 = b := RayPoint.eval_zero I ⟨b, d⟩
    generalize RayPoint.eval I ⟨b, d⟩ 0 = p₀ at h0 ⊢
    subst h0
    rw [rayBoundaryEquivTangentSpace_mk, hadamardGeodesicParallelTransport_self]
    rfl
  · let p := r.eval I t
    let q := maximalGeodesic I M r.base r.dir t
    have hqp : q = p := by
      dsimp only [q, p]
      rw [RayPoint.eval_apply, riemannianExp_smul]
    let w := hadamardGeodesicParallelTransport I r.base p r.dir
    let v₀ : TangentSpace I p :=
      tangentSpaceCast I q p (curveVelocity I (maximalGeodesic I M r.base r.dir) t)
    have hdom : ∀ u : ℝ, u ∈ geodesicInterval I M r.base r.dir := fun u ↦ by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, expDomain_eq_univ_of_completeSpace (I := I)]
      trivial
    have hgeo_univ : geodesicInterval I M r.base r.dir = Set.univ :=
      Set.eq_univ_iff_forall.mpr hdom
    have hcast_exp : ∀ {q' p' : M} (hqp' : q' = p') (u : TangentSpace I q') (s : ℝ),
        maximalGeodesic I M q' u s = riemannianExp I M p' (s • tangentSpaceCast I q' p' u) :=
      fun hqp' u s ↦ by
        subst hqp'
        change maximalGeodesic I M _ u s = riemannianExp I M _ (s • u)
        rw [riemannianExp_smul]
    have hshift : ∀ s : ℝ, r.eval I (t + s) = riemannianExp I M p (s • v₀) := fun s ↦ by
      rw [RayPoint.eval_apply, riemannianExp_smul, maximalGeodesic_add (hdom t) (hdom (t + s)),
        hcast_exp hqp _ s, hgeo_univ, curveVelocityWithin_univ]
    have hwv₀ : w = v₀ := by
      have hbase : riemannianExp I M p ((-t) • v₀) = r.base := by
        simpa [add_neg_cancel] using (hshift (-t)).symm
      have hlogv : (-t) • v₀ = hadamardLog I p r.base := by
        rw [← hbase, hadamardLog_riemannianExp]
      have htw : t • w = t • v₀ := by
        calc t • w = hadamardGeodesicParallelTransport I r.base p (t • r.dir) := by
              rw [map_smul]
          _ = hadamardGeodesicParallelTransport I r.base p (hadamardLog I r.base p) := by
              congr 1
              have hp' : p = riemannianExp I M r.base (t • r.dir) := r.eval_apply I t
              rw [hp', hadamardLog_riemannianExp]
          _ = -hadamardLog I p r.base := hadamardGeodesicParallelTransport_hadamardLog I r.base p
          _ = t • v₀ := by rw [← hlogv, neg_smul, neg_neg]
      simpa [smul_smul, inv_mul_cancel₀ ht] using
        congrArg (fun u : TangentSpace I p ↦ t⁻¹ • u) htw
    have hasym : RayAsymptotic I ⟨p, w⟩ r := by
      refine ⟨|t| * ‖r.dir‖, fun s hs ↦ ?_⟩
      rw [RayPoint.eval_apply, hwv₀, ← hshift s]
      by_cases hts : 0 ≤ t + s
      · rw [dist_rayPoint_eval I r hts hs]
        have hab : |t + s - s| = |t| := by ring_nf
        rw [hab]
      · have h1 := dist_triangle (r.eval I (t + s)) r.base (r.eval I s)
        rw [dist_comm (r.eval I (t + s)) r.base, dist_base_rayPoint_eval, dist_base_rayPoint_eval,
          abs_of_nonneg hs] at h1
        have hneg : t + s < 0 := lt_of_not_ge hts
        have hle : |t + s| + s ≤ |t| := by
          rw [abs_of_neg hneg, abs_of_neg (by linarith)]
          linarith
        exact h1.trans (by nlinarith [norm_nonneg r.dir])
    have h1 := rayAsymptotic_rayBoundaryEquivTangentSpace I p r
    exact rayAsymptotic_unique_at I p
      ((equivalence_rayAsymptotic I).trans h1 ((equivalence_rayAsymptotic I).symm hasym))

/-- **Asymptotic parallel transport limit** (`lem:longdistanceparalleltransport`):
if geodesic rays `exp_x (t • u)` and `exp_y (t • v)` are asymptotic, then parallel transport
along `x → exp_x (t • u) → y` sends `u` to `v` in the limit `t → ∞`. -/
theorem tendsto_hadamardGeodesicParallelTransport_comp_of_asymptotic
    {x y : M} {u : TangentSpace I x} {v : TangentSpace I y}
    (h : RayAsymptotic I ⟨x, u⟩ ⟨y, v⟩) :
    Tendsto
      (fun t : ℝ ↦
        hadamardGeodesicParallelTransport I (riemannianExp I M x (t • u)) y
          (hadamardGeodesicParallelTransport I x (riemannianExp I M x (t • u)) u))
      atTop (𝓝 v) := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC 0 le_rfl)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((dist y x + C + 1) / ε), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let γt := riemannianExp I M x (t • u)
  let βt := riemannianExp I M y (t • v)
  let w := hadamardGeodesicParallelTransport I γt y (hadamardGeodesicParallelTransport I x γt u)
  let z := t⁻¹ • hadamardLog I y γt
  have hwz : ‖w - z‖ ≤ t⁻¹ * dist y x := by
    have hu_eq : u = t⁻¹ • hadamardLog I x γt := by
      rw [hadamardLog_riemannianExp, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hpt1 : hadamardGeodesicParallelTransport I x γt u = t⁻¹ • (-hadamardLog I γt x) := by
      rw [hu_eq, map_smul, hadamardGeodesicParallelTransport_hadamardLog]
    have hz_eq : z = hadamardGeodesicParallelTransport I γt y (t⁻¹ • (-hadamardLog I γt y)) := by
      rw [map_smul, map_neg, hadamardGeodesicParallelTransport_hadamardLog, neg_neg]
    have hsub : w - z = hadamardGeodesicParallelTransport I γt y
        (t⁻¹ • (hadamardLog I γt y - hadamardLog I γt x)) := by
      dsimp only [w]
      rw [hz_eq, hpt1, ← map_sub]
      congr 1
      simp only [smul_sub, smul_neg]
      abel
    rw [hsub, (hadamardGeodesicParallelTransport I γt y).norm_map, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_hadamardLog_sub_le_dist I γt y x)
      (inv_nonneg.mpr ht_pos.le)
  have hzv : ‖z - v‖ ≤ t⁻¹ * C := by
    have hv_eq : v = t⁻¹ • hadamardLog I y βt := by
      rw [hadamardLog_riemannianExp, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    have hsub : z - v = t⁻¹ • (hadamardLog I y γt - hadamardLog I y βt) := by
      dsimp only [z]
      rw [hv_eq, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    exact mul_le_mul_of_nonneg_left
      ((norm_hadamardLog_sub_le_dist I y γt βt).trans (hC t ht_pos.le))
      (inv_nonneg.mpr ht_pos.le)
  have hwv : ‖w - v‖ ≤ (dist y x + C) / t := by
    calc ‖w - v‖ ≤ ‖w - z‖ + ‖z - v‖ := norm_sub_le_norm_sub_add_norm_sub w z v
      _ ≤ t⁻¹ * dist y x + t⁻¹ * C := add_le_add hwz hzv
      _ = (dist y x + C) / t := by ring
  have hbd : (dist y x + C) / t < ε := by
    have hT : (dist y x + C + 1) / ε ≤ t := (le_max_right _ _).trans ht
    have hmul : dist y x + C < ε * t := by
      have h1 : dist y x + C + 1 ≤ t * ε := (div_le_iff₀ hε).mp hT
      linarith
    exact (div_lt_iff₀ ht_pos).mpr (by linarith)
  simpa only [dist_eq_norm] using hwv.trans_lt hbd

end RayBoundary

/-! ### 2. Unnormalized Busemann functions and differentiability -/

section UnnormBusemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

private lemma dist_unitRay (r : RayPoint I M) (hr : r.dir ≠ 0) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    dist (r.eval I (s / ‖r.dir‖)) (r.eval I (t / ‖r.dir‖)) = |s - t| := by
  have hnr : 0 < ‖r.dir‖ := norm_pos_iff.mpr hr
  rw [dist_rayPoint_eval I r (div_nonneg hs hnr.le) (div_nonneg ht hnr.le), ← sub_div,
    abs_div, abs_of_pos hnr, div_mul_cancel₀ _ hnr.ne']

/-- The **unnormalized Busemann function** associated to a geodesic ray `r : RayPoint I M`:
`b^r(x) = lim_{t → ∞} (‖r.dir‖ d(r(t), x) - ‖r.dir‖² t)` (`0` when `r.dir = 0`). -/
def unnormBusemann (r : RayPoint I M) (x : M) : ℝ :=
  @ite ℝ (r.dir = 0) (Classical.propDecidable _) 0
    (‖r.dir‖ * TauCeti.busemannFun (fun t ↦ r.eval I (t / ‖r.dir‖)) x)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Definitional unfolding of `unnormBusemann`. -/
theorem unnormBusemann_def (r : RayPoint I M) (x : M) :
    unnormBusemann I r x =
      @ite ℝ (r.dir = 0) (Classical.propDecidable _) 0
        (‖r.dir‖ * TauCeti.busemannFun (fun t ↦ r.eval I (t / ‖r.dir‖)) x) := by
  rw [unnormBusemann]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- When `r.dir = 0`, the unnormalized Busemann function vanishes identically. -/
@[simp]
theorem unnormBusemann_of_dir_eq_zero {r : RayPoint I M} (hr : r.dir = 0) (x : M) :
    unnormBusemann I r x = 0 := by
  rw [unnormBusemann_def]
  simp [hr]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Formula for `unnormBusemann` when `r.dir ≠ 0`. -/
theorem unnormBusemann_of_dir_ne_zero {r : RayPoint I M} (hr : r.dir ≠ 0) (x : M) :
    unnormBusemann I r x = ‖r.dir‖ * TauCeti.busemannFun (fun t ↦ r.eval I (t / ‖r.dir‖)) x := by
  rw [unnormBusemann_def]
  simp [hr]

/-- The unnormalized Busemann function is the limit
`lim_{t → ∞} (‖r.dir‖ d(r(t), x) - ‖r.dir‖² t)`. -/
theorem tendsto_unnormBusemann (r : RayPoint I M) (x : M) :
    Tendsto (fun t : ℝ ↦ ‖r.dir‖ * dist (r.eval I t) x - ‖r.dir‖ ^ 2 * t)
      atTop (𝓝 (unnormBusemann I r x)) := by
  by_cases hr : r.dir = 0
  · simp [hr]
  · rw [unnormBusemann_of_dir_ne_zero I hr]
    have hnr : 0 < ‖r.dir‖ := norm_pos_iff.mpr hr
    have hunit (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) := dist_unitRay I r hr hs ht
    have hsub := (TauCeti.tendsto_sub_busemannFun hunit x).comp
      (Filter.tendsto_id.const_mul_atTop hnr)
    refine (hsub.const_mul ‖r.dir‖).congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [mul_div_cancel_left₀ _ hnr.ne', dist_comm]
    ring

/-- `unnormBusemann I r` is `‖r.dir‖`-Lipschitz. -/
theorem lipschitzWith_unnormBusemann (r : RayPoint I M) :
    LipschitzWith ‖r.dir‖₊ (unnormBusemann I r) := by
  by_cases hr : r.dir = 0
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; simp [hr]
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, unnormBusemann_of_dir_ne_zero I hr x,
      unnormBusemann_of_dir_ne_zero I hr y, ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hunit (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) := dist_unitRay I r hr hs ht
    simpa [coe_nnNorm] using mul_le_mul_of_nonneg_left
      (TauCeti.abs_busemannFun_sub_le hunit x y) (norm_nonneg r.dir)

/-- `unnormBusemann I r` is convex along every geodesic `t ↦ exp_p (t • w)`. -/
theorem convexOn_unnormBusemann_geodesic (r : RayPoint I M) (p : M) (w : TangentSpace I p) :
    ConvexOn ℝ univ (fun t : ℝ ↦ unnormBusemann I r (riemannianExp I M p (t • w))) := by
  refine ⟨convex_univ, fun s _ t _ α β hα hβ hαβ ↦ ?_⟩
  let x := maximalGeodesic I M p w s
  let y := maximalGeodesic I M p w t
  let _ : IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  have hmid : riemannianExp I M p ((α * s + β * t) • w) =
      riemannianExp I M x (β • hadamardLog I x y) := by
    have hdom : ∀ u : ℝ, u ∈ geodesicInterval I M p w := fun u ↦ by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, expDomain_eq_univ_of_completeSpace (I := I)]
      trivial
    let v₀ := curveVelocityWithin I (maximalGeodesic I M p w) (geodesicInterval I M p w) s
    have hgeo : ∀ a : ℝ, riemannianExp I M p ((s + a) • w) = riemannianExp I M x (a • v₀) :=
      fun a ↦ by
        rw [riemannianExp_smul, maximalGeodesic_add (hdom s) (hdom (s + a)), ← riemannianExp_smul]
    have hv₀ : (t - s) • v₀ = hadamardLog I x y := by
      have hts : riemannianExp I M x ((t - s) • v₀) = y := by
        rw [← hgeo (t - s), add_sub_cancel]; exact riemannianExp_smul p w t
      rw [← hts, hadamardLog_riemannianExp]
    have hcomb : α * s + β * t = s + β * (t - s) := by linear_combination s * hαβ
    rw [hcomb, hgeo (β * (t - s)), mul_smul, hv₀]
  have hseg1 := isGeodesicSegment_riemannianExp_hadamardLog I x y
  have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
  have hlim_le : ∀ T : ℝ,
      ‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p ((α * s + β * t) • w)) -
          ‖r.dir‖ ^ 2 * T ≤
        α * (‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p (s • w)) - ‖r.dir‖ ^ 2 * T) +
          β * (‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p (t • w)) -
            ‖r.dir‖ ^ 2 * T) := fun T ↦ by
    have hseg2 : IsGeodesicSegment (fun _ : ℝ ↦ r.eval I T) (r.eval I T) (r.eval I T) := by
      simpa only [hadamardLog_self, smul_zero, riemannianExp_zero] using
        isGeodesicSegment_riemannianExp_hadamardLog I (r.eval I T) (r.eval I T)
    have hcat := hseg1.dist_le_add hseg2 hβ_mem
    rw [← hmid, show x = riemannianExp I M p (s • w) from (riemannianExp_smul p w s).symm,
      show y = riemannianExp I M p (t • w) from (riemannianExp_smul p w t).symm] at hcat
    have hα1 : 1 - β = α := by linarith
    rw [hα1, dist_comm (riemannianExp I M p (s • w)) (r.eval I T),
      dist_comm (riemannianExp I M p (t • w)) (r.eval I T),
      dist_comm (riemannianExp I M p ((α * s + β * t) • w)) (r.eval I T)] at hcat
    have hmul := mul_le_mul_of_nonneg_left hcat (norm_nonneg r.dir)
    have hbal : ‖r.dir‖ ^ 2 * T = α * (‖r.dir‖ ^ 2 * T) + β * (‖r.dir‖ ^ 2 * T) := by
      rw [← add_mul, hαβ, one_mul]
    calc ‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p ((α * s + β * t) • w)) - ‖r.dir‖ ^ 2 * T
        ≤ ‖r.dir‖ * (α * dist (r.eval I T) (riemannianExp I M p (s • w)) +
              β * dist (r.eval I T) (riemannianExp I M p (t • w))) -
            (α * (‖r.dir‖ ^ 2 * T) + β * (‖r.dir‖ ^ 2 * T)) := by
          rw [← hbal]; exact sub_le_sub_right hmul _
      _ = α * (‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p (s • w)) - ‖r.dir‖ ^ 2 * T) +
            β * (‖r.dir‖ * dist (r.eval I T) (riemannianExp I M p (t • w)) - ‖r.dir‖ ^ 2 * T) := by
          ring
  exact le_of_tendsto_of_tendsto
    (tendsto_unnormBusemann I r (riemannianExp I M p ((α * s + β * t) • w)))
    (((tendsto_unnormBusemann I r (riemannianExp I M p (s • w))).const_mul α).add
      ((tendsto_unnormBusemann I r (riemannianExp I M p (t • w))).const_mul β))
    (Eventually.of_forall hlim_le)

/-- Along the asymptotic ray `u = rayBoundaryEquivTangentSpace I x ⟦r⟧` based at `x`,
`unnormBusemann I r (exp_x (s • u)) - unnormBusemann I r x = -(s * ‖r.dir‖ ^ 2)` for `s ≥ 0`. -/
theorem unnormBusemann_riemannianExp_sub_self (r : RayPoint I M) (x : M) {s : ℝ} (hs : 0 ≤ s) :
    unnormBusemann I r
        (riemannianExp I M x (s • rayBoundaryEquivTangentSpace I x ⟦r⟧)) -
      unnormBusemann I r x = -(s * ‖r.dir‖ ^ 2) := by
  let u := rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)
  let p := riemannianExp I M x (s • u)
  have hu_norm : ‖u‖ = ‖r.dir‖ := by
    change ‖rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)‖ = ‖r.dir‖
    rw [norm_rayBoundaryEquivTangentSpace, rayBoundaryNorm_mk]
  by_cases hr : r.dir = 0
  · simp [hr]
  · have hlower : -(s * ‖r.dir‖ ^ 2) ≤ unnormBusemann I r p - unnormBusemann I r x := by
      have hlip := (lipschitzWith_unnormBusemann I r).dist_le_mul x p
      rw [Real.dist_eq, coe_nnNorm] at hlip
      have hdxp : dist x p = s * ‖r.dir‖ := by
        rw [← norm_hadamardLog I, hadamardLog_riemannianExp, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs, hu_norm]
      rw [hdxp] at hlip
      have habs := (abs_le.mp hlip).2
      calc -(s * ‖r.dir‖ ^ 2) = -(‖r.dir‖ * (s * ‖r.dir‖)) := by ring
        _ ≤ unnormBusemann I r p - unnormBusemann I r x := by linarith [habs]
    have hupper : unnormBusemann I r p - unnormBusemann I r x ≤ -(s * ‖r.dir‖ ^ 2) := by
      obtain ⟨C, hC⟩ := rayAsymptotic_rayBoundaryEquivTangentSpace I x r
      let _ : IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
      have hle : ∀ᶠ T in atTop,
          (‖r.dir‖ * dist (r.eval I T) p - ‖r.dir‖ ^ 2 * T) -
            (‖r.dir‖ * dist (r.eval I T) x - ‖r.dir‖ ^ 2 * T) ≤
          2 * ‖r.dir‖ * s * C / T - s * ‖r.dir‖ ^ 2 := by
        filter_upwards [eventually_ge_atTop (max s 1)] with T hT
        have hsT : s ≤ T := (le_max_left s 1).trans hT
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right s 1).trans hT)
        let α := s / T
        have hα : α ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs hT_pos.le, (div_le_one hT_pos).mpr hsT⟩
        let γ := fun a : ℝ ↦ riemannianExp I M x (a • hadamardLog I x (r.eval I T))
        let σ := fun a : ℝ ↦ riemannianExp I M x (a • (T • u))
        have hγ_seg := isGeodesicSegment_riemannianExp_hadamardLog I x (r.eval I T)
        have hσ_seg : IsGeodesicSegment σ x (riemannianExp I M x (T • u)) := by
          simpa only [σ, hadamardLog_riemannianExp] using
            isGeodesicSegment_riemannianExp_hadamardLog I x (riemannianExp I M x (T • u))
        have hdist_m := hγ_seg.dist_le_mul_of_source_eq hσ_seg hα
        have hσα : σ α = p := by
          simp [σ, α, p, smul_smul, div_mul_cancel₀ _ hT_pos.ne']
        rw [hσα] at hdist_m
        have hC_T : dist (r.eval I T) (riemannianExp I M x (T • u)) ≤ C := by
          simpa [dist_comm] using hC T hT_pos.le
        have htri := dist_triangle p (γ α) (r.eval I T)
        have hγ_tgt := hγ_seg.dist_apply_target hα
        have hlow_d : T * ‖r.dir‖ - C ≤ dist x (r.eval I T) := by
          have htri2 := dist_triangle x (r.eval I T) (riemannianExp I M x (T • u))
          have hxu : dist x (riemannianExp I M x (T • u)) = T * ‖r.dir‖ := by
            rw [← norm_hadamardLog I, hadamardLog_riemannianExp, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hT_pos.le, hu_norm]
          linarith
        have hdiff_d :
            dist (r.eval I T) p - dist (r.eval I T) x ≤ 2 * s * C / T - s * ‖r.dir‖ := by
          rw [dist_comm (r.eval I T) p, dist_comm (r.eval I T) x]
          calc dist p (r.eval I T) - dist x (r.eval I T)
              ≤ dist p (γ α) + dist (γ α) (r.eval I T) - dist x (r.eval I T) :=
                sub_le_sub_right htri _
            _ = dist (γ α) p - α * dist x (r.eval I T) := by
                rw [hγ_tgt, dist_comm p (γ α)]; ring
            _ ≤ α * C - α * (T * ‖r.dir‖ - C) :=
                sub_le_sub (hdist_m.trans (mul_le_mul_of_nonneg_left hC_T hα.1))
                  (mul_le_mul_of_nonneg_left hlow_d hα.1)
            _ = 2 * s * C / T - s * ‖r.dir‖ := by
                dsimp only [α]; field_simp [hT_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hdiff_d (norm_nonneg r.dir)
        calc (‖r.dir‖ * dist (r.eval I T) p - ‖r.dir‖ ^ 2 * T) -
              (‖r.dir‖ * dist (r.eval I T) x - ‖r.dir‖ ^ 2 * T)
            = ‖r.dir‖ * (dist (r.eval I T) p - dist (r.eval I T) x) := by ring
          _ ≤ ‖r.dir‖ * (2 * s * C / T - s * ‖r.dir‖) := hmul
          _ = 2 * ‖r.dir‖ * s * C / T - s * ‖r.dir‖ ^ 2 := by ring
      have hlim_rhs : Tendsto (fun T : ℝ ↦ 2 * ‖r.dir‖ * s * C / T - s * ‖r.dir‖ ^ 2)
          atTop (𝓝 (-(s * ‖r.dir‖ ^ 2))) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).sub_const (s * ‖r.dir‖ ^ 2)
      exact le_of_tendsto_of_tendsto
        ((tendsto_unnormBusemann I r p).sub (tendsto_unnormBusemann I r x)) hlim_rhs hle
    exact le_antisymm hupper hlower

/-- Extension of `unnormBusemann_riemannianExp_sub_self` to all real times `t : ℝ`. -/
theorem unnormBusemann_riemannianExp_sub_self_real (r : RayPoint I M) (x : M) (t : ℝ) :
    unnormBusemann I r
        (riemannianExp I M x (t • rayBoundaryEquivTangentSpace I x ⟦r⟧)) -
      unnormBusemann I r x = -(t * ‖r.dir‖ ^ 2) := by
  by_cases ht : 0 ≤ t
  · exact unnormBusemann_riemannianExp_sub_self I r x ht
  · have ht_lt : t < 0 := lt_of_not_ge ht
    let u := rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)
    have hu_norm : ‖u‖ = ‖r.dir‖ := by
      change ‖rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)‖ = ‖r.dir‖
      rw [norm_rayBoundaryEquivTangentSpace, rayBoundaryNorm_mk]
    let h : ℝ → ℝ := fun s ↦ unnormBusemann I r (riemannianExp I M x (s • u))
    have h0 : h 0 = unnormBusemann I r x := by simp [h]
    have h1 : h 1 = unnormBusemann I r x - ‖r.dir‖ ^ 2 := by
      have hs1 := unnormBusemann_riemannianExp_sub_self I r x zero_le_one
      dsimp only [h, u]
      rw [one_smul]
      simp only [one_smul, one_mul] at hs1
      linarith [hs1]
    have hupper : h t - h 0 ≤ -(t * ‖r.dir‖ ^ 2) := by
      have hlip := (lipschitzWith_unnormBusemann I r).dist_le_mul (riemannianExp I M x (t • u)) x
      rw [Real.dist_eq, coe_nnNorm, dist_comm, ← norm_hadamardLog I, hadamardLog_riemannianExp,
        norm_smul, Real.norm_eq_abs, abs_of_neg ht_lt, hu_norm] at hlip
      have hle := (abs_le.mp hlip).2
      calc h t - h 0 = unnormBusemann I r (riemannianExp I M x (t • u)) - unnormBusemann I r x :=
            by rw [h0]
        _ ≤ ‖r.dir‖ * (-t * ‖r.dir‖) := hle
        _ = -(t * ‖r.dir‖ ^ 2) := by ring
    have hlower : -(t * ‖r.dir‖ ^ 2) ≤ h t - h 0 := by
      have h1mt : 0 < 1 - t := by linarith
      let a : ℝ := (1 - t)⁻¹
      let b : ℝ := (-t) * (1 - t)⁻¹
      have ha : 0 ≤ a := (inv_pos.mpr h1mt).le
      have hb : 0 ≤ b := mul_nonneg (by linarith) ha
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [h1mt.ne']
        ring
      have hcomb : a • t + b • (1 : ℝ) = 0 := by
        dsimp only [a, b]
        simp only [smul_eq_mul]
        field_simp [h1mt.ne']
        ring
      have hconv := (convexOn_unnormBusemann_geodesic I r x u).2 (mem_univ t) (mem_univ 1) ha hb hab
      change h (a • t + b • (1 : ℝ)) ≤ a • h t + b • h 1 at hconv
      rw [hcomb, h1] at hconv
      simp only [smul_eq_mul] at hconv
      rw [← h0] at hconv
      have h0' : h 0 ≤ a * h t + b * (h 0 - ‖r.dir‖ ^ 2) := hconv
      have ha_pos : 0 < a := inv_pos.mpr h1mt
      have h1mb : 1 - b = a := by linarith
      have hb_eq : b = (-t) * a := rfl
      have hmul : a * (-(t * ‖r.dir‖ ^ 2)) ≤ a * (h t - h 0) := by
        calc a * (-(t * ‖r.dir‖ ^ 2)) = b * ‖r.dir‖ ^ 2 := by rw [hb_eq]; ring
          _ ≤ a * h t + b * h 0 - h 0 := by linarith
          _ = a * h t - (1 - b) * h 0 := by ring
          _ = a * (h t - h 0) := by rw [h1mb]; ring
      exact (mul_le_mul_iff_of_pos_left ha_pos).mp hmul
    rw [← h0]
    exact le_antisymm hupper hlower

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M]
  [SimplyConnectedSpace M] [CompleteSpace M] [IsHadamardManifold I M] in
private lemma hasFDerivAt_sandwich {l m u : E → ℝ} {L : E →L[ℝ] ℝ} {p : E}
    (hlm : ∀ z, l z ≤ m z) (hmu : ∀ z, m z ≤ u z) (hlp : l p = m p) (hup : u p = m p)
    (hl : HasFDerivAt l L p) (hu : HasFDerivAt u L p) :
    HasFDerivAt m L p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hl' := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hl)) hc
  have hu' := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hu)) hc
  filter_upwards [hl', hu'] with h hhl hhu
  rw [Real.norm_eq_abs, abs_le] at hhl hhu ⊢
  refine ⟨?_, ?_⟩
  · linarith [hlm (p + h), hhl.1]
  · linarith [hmu (p + h), hhu.2]

/-- **Differentiability of the unnormalized Busemann function**: at every point `x : M`,
`unnormBusemann I r` is Fréchet differentiable on `M` with differential dual to
`-rayBoundaryEquivTangentSpace I x ⟦r⟧`. -/
theorem hasMFDerivAt_unnormBusemann_along_ray (r : RayPoint I M) (x : M) :
    HasMFDerivAt I 𝓘(ℝ) (unnormBusemann I r) x
      ((NormedSpace.fromTangentSpace (unnormBusemann I r x)).symm.toContinuousLinearMap.comp
        (innerSL ℝ (-rayBoundaryEquivTangentSpace I x (Quotient.mk (raySetoid I M) r)))) := by
  let u := rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)
  let L₁ : TangentSpace I x →L[ℝ] ℝ := innerSL ℝ (-u)
  let L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ) (unnormBusemann I r x) :=
    (NormedSpace.fromTangentSpace (unnormBusemann I r x)).symm.toContinuousLinearMap.comp L₁
  by_cases hr : r.dir = 0
  · have hu0 : u = 0 := by
      rw [← norm_eq_zero]
      change ‖rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)‖ = 0
      rw [norm_rayBoundaryEquivTangentSpace, rayBoundaryNorm_mk, hr, norm_zero]
    have hfun : unnormBusemann I r = fun _ ↦ 0 := funext (unnormBusemann_of_dir_eq_zero I hr)
    have hL0 : L = 0 := by
      ext v
      simp [L, L₁, hu0]
    change HasMFDerivAt I 𝓘(ℝ) (unnormBusemann I r) x L
    rw [hL0, hfun]
    exact hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (0 : ℝ) x
  · have hr_pos : 0 < ‖r.dir‖ := norm_pos_iff.mpr hr
    let c := ‖r.dir‖
    have hu_norm : ‖u‖ = c := by
      change ‖rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)‖ = c
      rw [norm_rayBoundaryEquivTangentSpace, rayBoundaryNorm_mk]
    let yPos := riemannianExp I M x u
    let yNeg := riemannianExp I M x (-u)
    have hyPos_ne : x ≠ yPos := by
      intro h
      have hdist : dist x yPos = 0 := by simp [h]
      rw [← norm_hadamardLog I, hadamardLog_riemannianExp, hu_norm] at hdist
      linarith
    have hyNeg_ne : x ≠ yNeg := by
      intro h
      have hdist : dist x yNeg = 0 := by simp [h]
      rw [← norm_hadamardLog I, hadamardLog_riemannianExp, norm_neg, hu_norm] at hdist
      linarith
    have dist_smooth_deriv : ∀ (y : M), x ≠ y → dist x y = c →
        MDifferentiableAt I 𝓘(ℝ) (fun z ↦ dist z y) x ∧
          mvfderiv I (fun z ↦ dist z y) x = c⁻¹ • innerSL ℝ (-hadamardLog I x y) := by
      intro y hxy hdc
      let φ : M → ℝ := fun z ↦ (1 / 2 : ℝ) * dist z y ^ 2
      have hφ_md : MDifferentiableAt I 𝓘(ℝ) φ x :=
        ((contMDiff_half_dist_sq I y).contMDiffAt).mdifferentiableAt (by simp)
      have hmvφ : mvfderiv I φ x = innerSL ℝ (-hadamardLog I x y) := by
        ext v
        rw [← inner_mgradient (I := I) (f := φ) (x := x) v, mgradient_half_dist_sq I y x,
          innerSL_apply_apply]
      have h2φ : 2 * φ x = dist x y ^ 2 := by dsimp [φ]; ring
      have hpos : 0 < 2 * φ x := by rw [h2φ]; positivity [dist_pos.mpr hxy]
      have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s)) (dist x y)⁻¹ (φ x) := by
        have hs1 := (Real.hasDerivAt_sqrt hpos.ne').comp (φ x)
          ((hasDerivAt_id (φ x)).const_mul (2 : ℝ))
        have hsq : Real.sqrt (2 * φ x) = dist x y := by rw [h2φ, Real.sqrt_sq dist_nonneg]
        rw [hsq] at hs1
        refine hs1.congr_deriv ?_
        field_simp [(dist_pos.mpr hxy).ne']
      have hcomp_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ Real.sqrt (2 * φ z)) x :=
        (hsqrt.differentiableAt).mdifferentiableAt.comp x hφ_md
      have heq_d : (fun z ↦ Real.sqrt (2 * φ z)) = fun z ↦ dist z y := funext fun z ↦ by
        have hz : 2 * φ z = dist z y ^ 2 := by dsimp [φ]; ring
        rw [hz, Real.sqrt_sq dist_nonneg]
      rw [heq_d] at hcomp_md
      refine ⟨hcomp_md, ?_⟩
      have hsc := TauCeti.mvfderiv_scalar_comp (I := I) hφ_md hsqrt.differentiableAt
      change mvfderiv I (fun z ↦ Real.sqrt (2 * φ z)) x = _ at hsc
      rw [heq_d, hsqrt.deriv, hdc, hmvφ] at hsc
      exact hsc
    obtain ⟨hdPos, hmvPos⟩ := dist_smooth_deriv yPos hyPos_ne (by
      rw [← norm_hadamardLog I, hadamardLog_riemannianExp, hu_norm])
    obtain ⟨hdNeg, hmvNeg⟩ := dist_smooth_deriv yNeg hyNeg_ne (by
      rw [← norm_hadamardLog I, hadamardLog_riemannianExp, norm_neg, hu_norm])
    let gU : M → ℝ := fun z ↦ unnormBusemann I r yPos + c * dist z yPos
    let gL : M → ℝ := fun z ↦ unnormBusemann I r yNeg - c * dist z yNeg
    have hgU_md : MDifferentiableAt I 𝓘(ℝ) gU x :=
      mdifferentiableAt_const.add (mdifferentiableAt_const.mul hdPos)
    have hgL_md : MDifferentiableAt I 𝓘(ℝ) gL x :=
      mdifferentiableAt_const.sub (mdifferentiableAt_const.mul hdNeg)
    have hmfU : mvfderiv I gU x = L₁ := by
      have hsc : gU = (fun s : ℝ ↦ unnormBusemann I r yPos + c * s) ∘ (fun z ↦ dist z yPos) := rfl
      rw [hsc, TauCeti.mvfderiv_scalar_comp hdPos (by fun_prop),
        show deriv (fun s : ℝ ↦ unnormBusemann I r yPos + c * s) (dist x yPos) = c from by
          have hd := ((hasDerivAt_id (dist x yPos)).const_mul c).const_add
            (unnormBusemann I r yPos)
          simp,
        hmvPos, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, hadamardLog_riemannianExp]
    have hmfL : mvfderiv I gL x = L₁ := by
      have hsc : gL = (fun s : ℝ ↦ unnormBusemann I r yNeg - c * s) ∘ (fun z ↦ dist z yNeg) := rfl
      rw [hsc, TauCeti.mvfderiv_scalar_comp hdNeg (by fun_prop),
        show deriv (fun s : ℝ ↦ unnormBusemann I r yNeg - c * s) (dist x yNeg) = -c from by
          have hd := ((hasDerivAt_id (dist x yNeg)).const_mul c).const_sub
            (unnormBusemann I r yNeg)
          simp,
        hmvNeg, smul_smul, neg_mul, mul_inv_cancel₀ hr_pos.ne', hadamardLog_riemannianExp,
        neg_neg, neg_one_smul]
      ext v; simp [L₁, innerSL_apply_apply]
    have hvalPos : gU x = unnormBusemann I r x := by
      have hsub := unnormBusemann_riemannianExp_sub_self_real I r x 1
      simp only [one_smul, one_mul] at hsub
      have hd : dist x yPos = c := by rw [← norm_hadamardLog I, hadamardLog_riemannianExp, hu_norm]
      dsimp only [gU, yPos]
      rw [show dist x (riemannianExp I M x u) = c from hd]
      linarith
    have hvalNeg : gL x = unnormBusemann I r x := by
      have hsub := unnormBusemann_riemannianExp_sub_self_real I r x (-1)
      simp only [neg_one_smul, neg_one_mul, neg_neg] at hsub
      have hd : dist x yNeg = c := by
        rw [← norm_hadamardLog I, hadamardLog_riemannianExp, norm_neg, hu_norm]
      dsimp only [gL, yNeg]
      rw [show dist x (riemannianExp I M x (-u)) = c from hd]
      linarith
    have hleU : ∀ z : M, unnormBusemann I r z ≤ gU z := fun z ↦ by
      have hlip := (lipschitzWith_unnormBusemann I r).dist_le_mul z yPos
      rw [Real.dist_eq, coe_nnNorm] at hlip
      linarith [(abs_le.mp hlip).2]
    have hleL : ∀ z : M, gL z ≤ unnormBusemann I r z := fun z ↦ by
      have hlip := (lipschitzWith_unnormBusemann I r).dist_le_mul yNeg z
      rw [Real.dist_eq, coe_nnNorm, dist_comm] at hlip
      linarith [(abs_le.mp hlip).2]
    let e := extChartAt I x
    let p := e x
    let L₁' : E →L[ℝ] ℝ := L₁.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap
    have hchart_U : HasFDerivAt (gU ∘ e.symm) L₁' p := by
      have hU0 := hgU_md.hasMFDerivAt.2
      change HasFDerivWithinAt (↑(extChartAt 𝓘(ℝ) (gU x)) ∘ gU ∘ e.symm)
        ((tangentSpaceCastModel 𝓘(ℝ) (gU x)).toContinuousLinearMap.comp
          ((mfderiv I 𝓘(ℝ) gU x).comp
            (tangentSpaceCastModel I x).symm.toContinuousLinearMap))
        (range ↑I) p at hU0
      rw [extChartAt_model_space_eq_id ℝ (gU x), I.range_eq_univ] at hU0
      refine (hasFDerivWithinAt_univ.mp hU0).congr_fderiv ?_
      ext v
      change NormedSpace.fromTangentSpace (gU x)
          (mfderiv I 𝓘(ℝ) gU x ((tangentSpaceCastModel I x).symm v)) =
        L₁ ((tangentSpaceCastModel I x).symm v)
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, hmfU]
    have hchart_L : HasFDerivAt (gL ∘ e.symm) L₁' p := by
      have hL0 := hgL_md.hasMFDerivAt.2
      change HasFDerivWithinAt (↑(extChartAt 𝓘(ℝ) (gL x)) ∘ gL ∘ e.symm)
        ((tangentSpaceCastModel 𝓘(ℝ) (gL x)).toContinuousLinearMap.comp
          ((mfderiv I 𝓘(ℝ) gL x).comp
            (tangentSpaceCastModel I x).symm.toContinuousLinearMap))
        (range ↑I) p at hL0
      rw [extChartAt_model_space_eq_id ℝ (gL x), I.range_eq_univ] at hL0
      refine (hasFDerivWithinAt_univ.mp hL0).congr_fderiv ?_
      ext v
      change NormedSpace.fromTangentSpace (gL x)
          (mfderiv I 𝓘(ℝ) gL x ((tangentSpaceCastModel I x).symm v)) =
        L₁ ((tangentSpaceCastModel I x).symm v)
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, hmfL]
    have hchart_B : HasFDerivAt (unnormBusemann I r ∘ e.symm) L₁' p :=
      hasFDerivAt_sandwich (fun z ↦ hleL (e.symm z)) (fun z ↦ hleU (e.symm z))
        (by simp [p, e, hvalNeg]) (by simp [p, e, hvalPos]) hchart_L hchart_U
    refine ⟨(lipschitzWith_unnormBusemann I r).continuous.continuousAt, ?_⟩
    change HasFDerivWithinAt
      (↑(extChartAt 𝓘(ℝ) (unnormBusemann I r x)) ∘ unnormBusemann I r ∘ e.symm)
      ((tangentSpaceCastModel 𝓘(ℝ) (unnormBusemann I r x)).toContinuousLinearMap.comp
        (L.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap))
      (range ↑I) p
    rw [extChartAt_model_space_eq_id ℝ (unnormBusemann I r x), I.range_eq_univ]
    have hB' :
        ((tangentSpaceCastModel 𝓘(ℝ) (unnormBusemann I r x)).toContinuousLinearMap.comp
          (L.comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap)) = L₁' := by
      ext v
      change NormedSpace.fromTangentSpace (unnormBusemann I r x)
          ((NormedSpace.fromTangentSpace (unnormBusemann I r x)).symm
            (L₁ ((tangentSpaceCastModel I x).symm v))) =
        L₁ ((tangentSpaceCastModel I x).symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hB']
    exact hchart_B.hasFDerivWithinAt

/-- The Riemannian gradient of `unnormBusemann I r` at any `x : M` is
`-rayBoundaryEquivTangentSpace I x ⟦r⟧`. -/
theorem mgradient_unnormBusemann_along_ray (r : RayPoint I M) (x : M) :
    mgradient I (unnormBusemann I r) x =
      -rayBoundaryEquivTangentSpace I x (Quotient.mk (raySetoid I M) r) := by
  have hmf := hasMFDerivAt_unnormBusemann_along_ray I r x
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [mvfderiv_apply_eq_mfderiv_apply, hmf.mfderiv]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [NormedSpace.fromTangentSpace_symm_apply, innerSL_apply_apply]

/-- **Unnormalized Busemann functions of asymptotic rays differ by a constant** (`main.tex:921`):
if `RayAsymptotic I r₁ r₂`, then `b^{r₁}(x) - b^{r₁}(y) = b^{r₂}(x) - b^{r₂}(y)` for all
`x, y : M`. -/
theorem unnormBusemann_sub_eq_const_of_rayAsymptotic {r₁ r₂ : RayPoint I M}
    (h : RayAsymptotic I r₁ r₂) (x y : M) :
    unnormBusemann I r₁ x - unnormBusemann I r₁ y =
      unnormBusemann I r₂ x - unnormBusemann I r₂ y := by
  have hq : (⟦r₁⟧ : GeodesicRayBoundary I M) = ⟦r₂⟧ := Quotient.sound h
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • hadamardLog I x y)
  let g : ℝ → ℝ := fun t ↦ unnormBusemann I r₁ (γ t) - unnormBusemann I r₂ (γ t)
  have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I x) I ∞ (riemannianExp I M x) :=
    (hadamardExpDiffeomorph I x).contMDiff.congr fun v ↦ (coe_hadamardExpDiffeomorph I x v).symm
  have hγ_sm : ContMDiff 𝓘(ℝ) I ∞ γ :=
    hexp_sm.comp ((contDiff_id.smul contDiff_const).contMDiff)
  have hconst : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h1 := hasMFDerivAt_unnormBusemann_along_ray I r₁ (γ t)
    have h2 := hasMFDerivAt_unnormBusemann_along_ray I r₂ (γ t)
    have hγd : HasMFDerivAt 𝓘(ℝ) I γ t (mfderiv 𝓘(ℝ) I γ t) :=
      ((hγ_sm t).mdifferentiableAt (by simp)).hasMFDerivAt
    let w : TangentSpace I (γ t) := mfderiv 𝓘(ℝ) I γ t (1 : ℝ)
    have hγ_lin : mfderiv 𝓘(ℝ) I γ t = (1 : ℝ →L[ℝ] ℝ).smulRight w := by
      refine ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_
      calc mfderiv 𝓘(ℝ) I γ t x
          = mfderiv 𝓘(ℝ) I γ t (x • (1 : TangentSpace 𝓘(ℝ) t)) := by
            rw [show (x • (1 : TangentSpace 𝓘(ℝ) t)) = x from mul_one x]
        _ = x • w := (mfderiv 𝓘(ℝ) I γ t).map_smul x (1 : TangentSpace 𝓘(ℝ) t)
        _ = ((1 : ℝ →L[ℝ] ℝ).smulRight w) x := rfl
    rw [hγ_lin] at hγd
    have hd1 := TauCeti.Manifold.hasDerivAt_comp_curve h1.mdifferentiableAt hγd
    have hd2 := TauCeti.Manifold.hasDerivAt_comp_curve h2.mdifferentiableAt hγd
    have hmv : mvfderiv I (unnormBusemann I r₁) (γ t) w =
        mvfderiv I (unnormBusemann I r₂) (γ t) w := by
      rw [← inner_mgradient (I := I), ← inner_mgradient (I := I),
        mgradient_unnormBusemann_along_ray, mgradient_unnormBusemann_along_ray, hq]
    have hsub := hd1.sub hd2
    rw [hmv, sub_self] at hsub
    exact hsub
  have hg10 := is_const_of_deriv_eq_zero (fun t ↦ (hconst t).differentiableAt)
    (fun t ↦ (hconst t).deriv) 1 0
  have hg0 : g 0 = unnormBusemann I r₁ x - unnormBusemann I r₂ x := by simp [g, γ]
  have hg1 : g 1 = unnormBusemann I r₁ y - unnormBusemann I r₂ y := by simp [g, γ]
  linarith

end UnnormBusemann

/-! ### 3. Concrete Euclidean witness -/

section Witness

/-- Non-vacuity witness on the flat Hadamard manifold `EuclideanSpace ℝ (Fin 2)`: asymptotic
ray identification, explicit nonvanishing unnormalized Busemann evaluation, and gradient `-u`. -/
theorem euclideanSpace_fin_two_rayBoundary_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let x₀ : E := 0
    let u : E := EuclideanSpace.single 0 (1 : ℝ)
    let x₁ : E := EuclideanSpace.single 0 (1 : ℝ)
    let r : RayPoint 𝓘(ℝ, E) E := ⟨x₀, u⟩
    rayBoundaryEquivTangentSpace 𝓘(ℝ, E) x₀ ⟦r⟧ = u ∧
      unnormBusemann 𝓘(ℝ, E) r x₁ = -1 ∧
      mgradient 𝓘(ℝ, E) (unnormBusemann 𝓘(ℝ, E) r) x₁ = -u := by
  intro E x₀ u x₁ r
  let u₀ : TangentSpace 𝓘(ℝ, E) x₀ := (NormedSpace.fromTangentSpace x₀).symm u
  let u₁ : TangentSpace 𝓘(ℝ, E) x₁ := (NormedSpace.fromTangentSpace x₁).symm u
  have hu₀_eq : (u : TangentSpace 𝓘(ℝ, E) x₀) = u₀ :=
    (NormedSpace.fromTangentSpace_symm_apply x₀ u).symm
  have hu₁_eq : (u : TangentSpace 𝓘(ℝ, E) x₁) = u₁ :=
    (NormedSpace.fromTangentSpace_symm_apply x₁ u).symm
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq u]
      change ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), u⟫_ℝ = 1
      rw [EuclideanSpace.inner_single_left]
      simp [u]
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg u])
  have hu₀_norm : ‖u₀‖ = 1 := by
    have h1 : ‖u₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq u₀, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      simp only [u₀, ContinuousLinearEquiv.apply_symm_apply]
      rw [real_inner_self_eq_norm_sq u, hu_norm, one_pow]
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg u₀])
  have hr_eq : r = ⟨x₀, u₀⟩ := congrArg (RayPoint.mk x₀) hu₀_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hr_eq, rayBoundaryEquivTangentSpace_mk]
    exact hu₀_eq.symm
  · have h1 := unnormBusemann_riemannianExp_sub_self 𝓘(ℝ, E) r x₀ zero_le_one
    have h0 : unnormBusemann 𝓘(ℝ, E) r x₀ = 0 := by
      have hdir : r.dir ≠ 0 := by
        rw [hr_eq]
        intro h
        dsimp only at h
        rw [h, norm_zero] at hu₀_norm
        norm_num at hu₀_norm
      have hunit (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) := dist_unitRay 𝓘(ℝ, E) r hdir hs ht
      rw [unnormBusemann_of_dir_ne_zero 𝓘(ℝ, E) hdir x₀]
      have hb : TauCeti.busemannFun (fun t ↦ r.eval 𝓘(ℝ, E) (t / ‖r.dir‖)) x₀ = 0 := by
        have htend := TauCeti.tendsto_sub_busemannFun hunit x₀
        have heq : (fun t : ℝ ↦ dist x₀ (r.eval 𝓘(ℝ, E) (t / ‖r.dir‖)) - t) =ᶠ[atTop]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hr_eval : dist x₀ (r.eval 𝓘(ℝ, E) (t / ‖r.dir‖)) = t := by
            rw [dist_base_rayPoint_eval 𝓘(ℝ, E) r (t / ‖r.dir‖),
              abs_of_nonneg (div_nonneg ht (norm_nonneg _)), div_mul_cancel₀ _
                (norm_pos_iff.mpr hdir).ne']
          linarith
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' heq.symm)
      rw [hb, mul_zero]
    have hexp : riemannianExp 𝓘(ℝ, E) E x₀
        ((1 : ℝ) • rayBoundaryEquivTangentSpace 𝓘(ℝ, E) x₀ ⟦r⟧) = x₁ := by
      rw [hr_eq, rayBoundaryEquivTangentSpace_mk, one_smul,
        TauCeti.Manifold.riemannianExp_model_space, NormedSpace.fromTangentSpace_apply]
      rw [← hu₀_eq]
      simp [x₀, x₁, u]
    rw [hexp, h0, sub_zero] at h1
    have hdir_norm : ‖r.dir‖ = 1 := by
      rw [hr_eq]
      exact hu₀_norm
    rw [h1, hdir_norm, one_pow, one_mul]
  · rw [mgradient_unnormBusemann_along_ray]
    have hasym : RayAsymptotic 𝓘(ℝ, E) ⟨x₁, u₁⟩ r := by
      refine ⟨dist x₁ x₀, fun t _ ↦ ?_⟩
      rw [hr_eq]
      simp only [RayPoint.eval_apply, TauCeti.Manifold.riemannianExp_model_space]
      have h1' : (NormedSpace.fromTangentSpace x₁) (t • u₁) = t • u := by
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      have h0' : (NormedSpace.fromTangentSpace x₀) (t • u₀) = t • u := by
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
      rw [h1', h0', dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    have heq : rayBoundaryEquivTangentSpace 𝓘(ℝ, E) x₁ ⟦r⟧ = u₁ :=
      rayAsymptotic_unique_at 𝓘(ℝ, E) x₁
        ((equivalence_rayAsymptotic 𝓘(ℝ, E)).trans
          (rayAsymptotic_rayBoundaryEquivTangentSpace 𝓘(ℝ, E) x₁ r)
          ((equivalence_rayAsymptotic 𝓘(ℝ, E)).symm hasym))
    rw [heq]
    exact congrArg Neg.neg hu₁_eq.symm

end Witness

end Manifold
