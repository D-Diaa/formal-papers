/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.StationaryVarifoldMonotonicity
public import PaperLib.Geometry.Lie.SymmetricSpace.Basic
public import PaperLib.Geometry.Lie.SymmetricSpace.RankOne
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Regularity

/-!
# Small-Ball Mass Lower Bounds for Stationary Integral Varifolds

This module proves local normal-ball and uniform homogeneous / symmetric-space small-ball mass
lower bounds for stationary integral `k`-varifolds on smooth Riemannian manifolds, together with
Cartan's transitivity theorem for the Riemannian isometry group of any connected globally symmetric
Riemannian manifold.

## Main declarations

* `TauCeti.Manifold.stationaryVarifold_normalBall_mass_lower_bound`:
  explicit positive mass lower bound `‖S‖(B(x, r)) ≥ e^{-k b r₁² / 4} (r₁ / √2)^k ω_k` on any
  normal ball `B(x, r₀)` with radial sectional curvature bounded above by `b > 0` at a regular
  point `x` of a stationary integral `k`-varifold `S`.
* `TauCeti.Manifold.HasGeodesicSymmetries`,
  `TauCeti.Manifold.HasGeodesicSymmetries.isPretransitive_isom`:
  Cartan's transitivity theorem — on a connected Riemannian manifold admitting geodesic symmetries,
  `Isom I M` acts transitively on `M`.
* `TauCeti.Manifold.exists_stationaryVarifold_ball_lower_bound_of_isPretransitive`,
  `TauCeti.Manifold.exists_stationaryVarifold_ball_lower_bound_of_hasGeodesicSymmetries`,
  `TauCeti.Manifold.exists_stationaryVarifold_ball_lower_bound_of_rankOneHyperbolicType`:
  uniform positive lower bound `δ(r) > 0` for `‖S‖(B(x, r))` across all stationary integral
  `k`-varifolds `S` and regular points `x` on homogeneous, globally symmetric, or canonical
  rank-one symmetric spaces.
* `TauCeti.Manifold.euclideanSubspace_ball_lower_bound_witness`:
  concrete evaluation on `1`-planes in `ℝ²`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

open PaperLib.SymmetricSpace (RankOneHyperbolicType DamekRicciHalfSpace)

/-! ### 1. Local normal-ball curvature bounds and small-ball monotonicity -/

section SmallBallMonotonicity

private lemma mul_curvatureCotangent_ge_and_le_one {b t : ℝ} (hb : 0 < b)
    (ht : InRadialComparisonDomain b t) :
    1 - b / 2 * t ^ 2 ≤ t * TauCeti.curvatureCotangent b t ∧
      t * TauCeti.curvatureCotangent b t ≤ 1 := by
  set θ : ℝ := Real.sqrt b * t
  have hθ_pos : 0 < θ := mul_pos (Real.sqrt_pos.mpr hb) ht.pos
  have hθ_lt : θ < Real.pi / 2 := by
    have h := ht.lt_pi_div_two_sqrt hb
    rw [lt_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb))] at h
    rw [lt_div_iff₀ zero_lt_two]
    dsimp only [θ]
    linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcot_eq : t * TauCeti.curvatureCotangent b t = θ * Real.cos θ / Real.sin θ := by
    rw [TauCeti.curvatureCotangent_of_pos hb, Real.cot_eq_cos_div_sin]
    dsimp only [θ]
    ring
  rw [hcot_eq]
  constructor
  · have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
      have hhalf : 0 ≤ θ / 2 := by positivity
      have hs2 : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hhalf
      have hs2_nn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hhalf (by linarith [Real.pi_pos])
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have harg : 2 * (θ / 2) = θ := by ring
        rw [harg] at h
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      nlinarith
    have hθ2 : θ ^ 2 = b * t ^ 2 := by
      dsimp only [θ]
      rw [mul_pow, Real.sq_sqrt hb.le]
    calc 1 - b / 2 * t ^ 2 = 1 - θ ^ 2 / 2 := by rw [hθ2]; ring
      _ ≤ Real.cos θ := hcos_ge
      _ = θ * Real.cos θ / θ := by field_simp [hθ_pos.ne']
      _ ≤ θ * Real.cos θ / Real.sin θ :=
          div_le_div_of_nonneg_left (mul_pos hθ_pos hcos_pos).le hsin_pos hsin_le
  · let φ : ℝ → ℝ := fun u ↦ Real.sin u - u * Real.cos u
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (u * Real.sin u) u := fun u ↦
      ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul (Real.hasDerivAt_cos u))).congr_deriv
        (by ring)
    have hφ_mono : MonotoneOn φ (Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      have hu_mem : u ∈ Ioo 0 θ := by rwa [interior_Icc] at hu
      rw [(hφ_deriv u).deriv]
      exact mul_nonneg hu_mem.1.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hu_mem.1.le (by linarith [hu_mem.2, Real.pi_pos]))
    have h0 : φ 0 ≤ φ θ := hφ_mono (left_mem_Icc.mpr hθ_pos.le) (right_mem_Icc.mpr hθ_pos.le)
      hθ_pos.le
    have hle : θ * Real.cos θ ≤ Real.sin θ := by
      have hφ0 : φ 0 = 0 := by simp [φ]
      dsimp only [φ] at h0
      linarith
    exact (div_le_one hsin_pos).mpr hle

/-- Around any basepoint `o : M`, there exist `r₀ > 0` and `b > 0` such that `Metric.ball 0 r₀`
is a normal domain at `o` with compact closed ball `exp_o '' closedBall 0 r₀`,
`InRadialComparisonDomain b r₀`, and all sectional curvatures on `Metric.ball o r₀` bounded above
by `b`. -/
private theorem exists_normalBall_sectionalCurvature_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (o : M) :
    ∃ r₀ b : ℝ, 0 < r₀ ∧ 0 < b ∧ IsNormalDomain I M o (Metric.ball 0 r₀) ∧
      InRadialComparisonDomain b r₀ ∧
      IsCompact (riemannianExp I M o '' Metric.closedBall 0 r₀) ∧
      ∀ q ∈ Metric.ball o r₀, ∀ u v : TangentSpace I q, LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          q u v ≤ b := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let d := Module.finrank ℝ (TangentSpace I o)
  obtain ⟨V, U₁, hV_smooth, hU₁_open, hoU₁, hframe⟩ := exists_smooth_frame_nhds (I := I) o
  let Rcomp (i j l m : Fin d) (y : M) : ℝ :=
    inner ℝ ((leviCivitaConnection I M).curvatureOperator (V i) (V j) (V l) y) (V m y)
  have hR_cont : ∀ i j l m : Fin d, Continuous (Rcomp i j l m) := fun i j l m ↦ by
    have hinner : CMDiff ∞ (Rcomp i j l m) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        ((leviCivitaConnection I M).contMDiff_curvatureOperator (hV_smooth i) (hV_smooth j)
          (hV_smooth l)) (hV_smooth m)
    exact hinner.continuous
  let M₀ : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d, |Rcomp i j l m o|
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d, |Rcomp i j l m o| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let U₂ : Set M := ⋂ (i : Fin d) (j : Fin d) (l : Fin d) (m : Fin d), {y | |Rcomp i j l m y| < M₀}
  have hU₂_open : IsOpen U₂ :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun m ↦
        isOpen_lt (hR_cont i j l m).abs continuous_const
  have hoU₂ : o ∈ U₂ := by
    simp only [U₂, mem_iInter, mem_ofPred_eq]
    intro i j l m
    have h1 : |Rcomp i j l m o| ≤ ∑ m' : Fin d, |Rcomp i j l m' o| :=
      Finset.single_le_sum (f := fun m' ↦ |Rcomp i j l m' o|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ m)
    have h2 : ∑ m' : Fin d, |Rcomp i j l m' o| ≤
        ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i j l' m' o| :=
      Finset.single_le_sum (f := fun l' ↦ ∑ m' : Fin d, |Rcomp i j l' m' o|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have h3 : ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i j l' m' o| ≤
        ∑ j' : Fin d, ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i j' l' m' o| :=
      Finset.single_le_sum
        (f := fun j' ↦ ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i j' l' m' o|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    have h4 : ∑ j' : Fin d, ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i j' l' m' o| ≤
        ∑ i' : Fin d, ∑ j' : Fin d, ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i' j' l' m' o| :=
      Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin d, ∑ l' : Fin d, ∑ m' : Fin d, |Rcomp i' j' l' m' o|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  obtain ⟨r₁, R₁, hr₁, hr₁R₁, hN₁, _, _⟩ :=
    exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall (I := I) (M := M) o
  obtain ⟨r₂, hr₂, hball_U⟩ :=
    Metric.mem_nhds_iff.mp ((hU₁_open.inter hU₂_open).mem_nhds ⟨hoU₁, hoU₂⟩)
  let b : ℝ := 1 + 16 * (d : ℝ) ^ 4 * M₀
  have hb_pos : 0 < b := by positivity
  let r₀ : ℝ := min (min r₁ (r₂ / 2)) (Real.pi / (4 * Real.sqrt b))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (lt_min hr₁ (half_pos hr₂)) ?_
    exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hb_pos))
  have hr₀_le_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_lt_R₁ : r₀ < R₁ := hr₀_le_r₁.trans_lt hr₁R₁
  have hN₀ : IsNormalDomain I M o (Metric.ball 0 r₀) :=
    hN₁.ball (Metric.ball_subset_ball hr₀_lt_R₁.le) hr₀_pos
  have hdom : InRadialComparisonDomain b r₀ := by
    rw [inRadialComparisonDomain_iff]
    refine ⟨hr₀_pos, fun _ ↦ ?_⟩
    calc r₀ ≤ Real.pi / (4 * Real.sqrt b) := min_le_right _ _
      _ < Real.pi / (2 * Real.sqrt b) := by
          have hsq : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
  have hK₀ : IsCompact (riemannianExp I M o '' Metric.closedBall 0 r₀) := by
    have hcb : Metric.closedBall (0 : TangentSpace I o) r₀ ⊆ expDomain I M o :=
      (Metric.closedBall_subset_ball hr₀_lt_R₁).trans hN₁.subset_expDomain
    exact isCompact_riemannianExp_image_closedBall o hcb
  refine ⟨r₀, b, hr₀_pos, hb_pos, hN₀, hdom, hK₀, fun q hq u v huv ↦ ?_⟩
  have hq_r₂ : q ∈ Metric.ball o r₂ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))) hq
  obtain ⟨hq1, hq2⟩ := hball_U hq_r₂
  have hu_ne : u ≠ 0 := huv.ne_zero 0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let u₁ : TangentSpace I q := ‖u‖⁻¹ • u
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let w : TangentSpace I q := v - inner ℝ u₁ v • u₁
  have hw_ne : w ≠ 0 := by
    intro hw0
    set α : ℝ := inner ℝ u₁ v * ‖u‖⁻¹
    have hv_eq : v = α • u := by
      have h1 : v = inner ℝ u₁ v • (‖u‖⁻¹ • u) := sub_eq_zero.mp hw0
      exact h1.trans (smul_smul _ _ u)
    have hdep := Fintype.linearIndependent_iff.mp huv ![-α, 1] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      rw [hv_eq, neg_smul, neg_add_cancel])
    exact one_ne_zero (hdep 1)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v₁ : TangentSpace I q := ‖w‖⁻¹ • w
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
  have huv₁_orth : Orthonormal ℝ ![u₁, v₁] := by
    rw [orthonormal_iff_ite]
    intro a c
    fin_cases a <;> fin_cases c
    · simp [hu₁_norm]
    · have h0 : inner ℝ u₁ v₁ = 0 := by
        dsimp only [v₁, w]
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one, sub_self, mul_zero]
      simpa using h0
    · have h0 : inner ℝ v₁ u₁ = 0 := by
        rw [real_inner_comm]
        dsimp only [v₁, w]
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one, sub_self, mul_zero]
      simpa using h0
    · simp [hv₁_norm]
  have hsec_eq : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) q u v =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor q u₁ v₁ v₁) u₁ := by
    have h1 := (leviCivitaConnection I M).sectionalCurvature_smul_smul
      (isMetricCompatible_leviCivitaConnection I) q u v ‖u‖⁻¹ 1 (inv_ne_zero hu_pos.ne') one_ne_zero
    rw [one_smul] at h1
    have h2 := (leviCivitaConnection I M).sectionalCurvature_add_smul_right
      (isMetricCompatible_leviCivitaConnection I) q u₁ v (-inner ℝ u₁ v)
    have hw_eq : v + (-inner ℝ u₁ v) • u₁ = w := by simp [w, sub_eq_add_neg]
    rw [hw_eq] at h2
    have h3 := (leviCivitaConnection I M).sectionalCurvature_smul_smul
      (isMetricCompatible_leviCivitaConnection I) q u₁ w 1 ‖w‖⁻¹ one_ne_zero
        (inv_ne_zero hw_pos.ne')
    rw [one_smul] at h3
    rw [← h1, ← h2, ← h3, (leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal
      (isMetricCompatible_leviCivitaConnection I) q u₁ v₁ huv₁_orth]
  rw [hsec_eq]
  obtain ⟨cu, hcu_eq, hcu_le⟩ := hframe q hq1 u₁ hu₁_norm.le
  obtain ⟨cv, hcv_eq, hcv_le⟩ := hframe q hq1 v₁ hv₁_norm.le
  have hexp : inner ℝ ((leviCivitaConnection I M).curvatureTensor q u₁ v₁ v₁) u₁ =
      ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        cu i * cv j * cv l * cu m * Rcomp i j l m q := by
    let T := (leviCivitaConnection I M).curvatureTensor q
    change inner ℝ (T u₁ v₁ v₁) u₁ = _
    have hstep1 : T u₁ v₁ v₁ = ∑ i : Fin d, cu i • T (V i q) v₁ v₁ := by
      conv_lhs => rw [hcu_eq]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rfl
    have hstep2 : ∀ i, T (V i q) v₁ v₁ =
        ∑ j : Fin d, cv j • T (V i q) (V j q) v₁ := fun i ↦ by
      have hfn : T (V i q) v₁ = ∑ j : Fin d, cv j • T (V i q) (V j q) := by
        rw [hcv_eq, map_sum]
        simp only [map_smul]
        rfl
      rw [hfn, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    have hstep3 : ∀ i j, T (V i q) (V j q) v₁ =
        ∑ l : Fin d, cv l • T (V i q) (V j q) (V l q) := fun i j ↦ by
      conv_lhs => rw [hcv_eq]
      simp only [map_sum, map_smul]
      rfl
    rw [hstep1, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, hstep2 i, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, hstep3 i j, sum_inner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left]
    conv_lhs => rw [hcu_eq]
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_right]
    have hRop : T (V i q) (V j q) (V l q) =
        (leviCivitaConnection I M).curvatureOperator (V i) (V j) (V l) q :=
      (leviCivitaConnection I M).curvatureTensor_apply q (hV_smooth i) (hV_smooth j) (hV_smooth l)
    rw [hRop]
    dsimp only [Rcomp]
    ring
  rw [hexp]
  have hsum_le : ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d,
      cu i * cv j * cv l * cu m * Rcomp i j l m q ≤ 16 * (d : ℝ) ^ 4 * M₀ := by
    calc ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d,
          cu i * cv j * cv l * cu m * Rcomp i j l m q
        ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, ∑ m : Fin d,
            |cu i * cv j * cv l * cu m * Rcomp i j l m q| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ∑ _l : Fin d, ∑ _m : Fin d, (16 * M₀) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
          have hR_le : |Rcomp i j l m q| ≤ M₀ :=
            le_of_lt (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hq2 i) j) l) m)
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have hprod : |cu i| * |cv j| * |cv l| * |cu m| ≤ 16 := by
            have h1 : |cu i| * |cv j| ≤ 4 := by
              nlinarith [hcu_le i, hcv_le j, abs_nonneg (cu i), abs_nonneg (cv j)]
            have h2 : |cv l| * |cu m| ≤ 4 := by
              nlinarith [hcv_le l, hcu_le m, abs_nonneg (cv l), abs_nonneg (cu m)]
            have h1_nn : 0 ≤ |cu i| * |cv j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            have h2_nn : 0 ≤ |cv l| * |cu m| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            nlinarith
          exact mul_le_mul hprod hR_le (abs_nonneg _) (by norm_num)
      _ = 16 * (d : ℝ) ^ 4 * M₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  dsimp only [b]
  linarith

/-- **Local Normal-Ball Mass Lower Bound for Stationary Integral Varifolds.** -/
theorem stationaryVarifold_normalBall_mass_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M]
    {k : ℕ} {x : M} {r₀ b : ℝ} (hb : 0 < b)
    (hU : IsNormalDomain I M x (Metric.ball 0 r₀))
    (hr₀ : InRadialComparisonDomain b r₀)
    (hK : ∀ v : TangentSpace I x, ‖v‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r₀,
      ∀ w : TangentSpace I (riemannianExp I M x (t • v)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M x (τ • v)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M x (t • v)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M x (τ • v)) t) ≤ b)
    (S : RectifiableManifoldVarifold I M k) (hStat : S.IsStationary) (hInt : S.IsIntegral)
    (hReg : S.IsRegularPoint x) {r : ℝ} (hr : 0 < r) :
    let r₁ : ℝ := min (r / 2) (r₀ / 2)
    ENNReal.ofReal (Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * (r₁ / Real.sqrt 2) ^ k *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal) ≤
      S.weightMeasure (Metric.ball x r) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hr₀_pos : 0 < r₀ := hr₀.pos
  set r₁ : ℝ := min (r / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr) (half_pos hr₀_pos)
  have hr₁_lt_r : r₁ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hr₁_lt_r₀ : r₁ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_pos)
  let u : M → ℝ := radialPotentialOnNormalBall I M 0 x r₀
  have hu_smooth : ContMDiffOn I 𝓘(ℝ) ∞ u (Metric.ball x r₀) :=
    contMDiffOn_radialPotentialOnNormalBall hU
  have hu_eq : ∀ z ∈ Metric.ball x r₀, u z = (dist x z) ^ 2 := fun z hz ↦ by
    dsimp only [u]
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hz,
      TauCeti.radialDistancePotential_zero_left]
  have hu_grad_norm : ∀ z ∈ Metric.ball x r₀, ‖mgradient I u z‖ = 2 * dist x z := fun z hz ↦ by
    dsimp only [u]
    rw [norm_mgradient_radialPotentialOnNormalBall hU
      (TauCeti.InRadialComparisonDomain.of_nonpos le_rfl hr₀_pos) hz,
      TauCeti.radialDistancePotentialDeriv_zero_left]
  have hu_hess_ge : ∀ z ∈ Metric.ball x r₀, ∀ v : TangentSpace I z,
      (2 - b * u z) * ‖v‖ ^ 2 ≤ hessian I u z v v := by
    intro z hz v
    rcases eq_or_ne x z with hxz | hne
    · subst hxz
      rw [hu_eq x (Metric.mem_ball_self hr₀_pos), dist_self, zero_pow two_ne_zero, mul_zero,
        sub_zero]
      dsimp only [u]
      rw [hessian_radialPotentialOnNormalBall_self hU v,
        TauCeti.radialDistancePotentialSecondDeriv_zero_left]
    · have hpos : 0 < dist x z := dist_pos.mpr hne
      have hlt : dist x z < r₀ := by simpa only [dist_comm] using Metric.mem_ball.mp hz
      have hdom_z : InRadialComparisonDomain b (dist x z) := hr₀.mono_right hpos hlt.le
      have hu_c2 : ContMDiffAt I 𝓘(ℝ) 2 u z :=
        (hu_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp)
      have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist x) z :=
        (contMDiffAt_dist_of_mem_ball_ne hU hz hne.symm).of_le (by simp)
      have hsq_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun q ↦ (dist x q) ^ 2) z := hdist_c2.pow 2
      have hev : u =ᶠ[𝓝 z] fun q ↦ (dist x q) ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
        exact hu_eq q hq
      have hhess_congr : hessian I u z v v = hessian I (fun q ↦ (dist x q) ^ 2) z v v := by
        have hGu : MDiffAt (T% (mgradient I u)) z :=
          (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu_c2))
            |>.mdifferentiableAt one_ne_zero
        have hGsq : MDiffAt (T% (mgradient I (fun q ↦ (dist x q) ^ 2))) z :=
          (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hsq_c2))
            |>.mdifferentiableAt one_ne_zero
        have hgrad_ev : mgradient I u =ᶠ[𝓝 z] mgradient I (fun q ↦ (dist x q) ^ 2) := by
          filter_upwards [hev.eventuallyEq_nhds] with q hq
          refine ext_inner_right (E := TangentSpace I q) ℝ fun w ↦ ?_
          rw [inner_mgradient, inner_mgradient, hq.mvfderiv_eq]
        rw [hessian_def, hessian_def,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hGu hGsq Filter.univ_mem hgrad_ev]
      rw [hhess_congr, hessian_sq hdist_c2 v v, ← inner_mgradient, hu_eq z hz]
      have hK_z : let w₀ := riemannianLog I M x (Metric.ball 0 r₀) z
          let v₀ := ‖w₀‖⁻¹ • w₀
          ∀ t ∈ Ioo (0 : ℝ) (dist x z),
            ∀ w : TangentSpace I (riemannianExp I M x (t • v₀)),
              LinearIndependent ℝ
                ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M x (τ • v₀)) t] →
              (leviCivitaConnection I M).sectionalCurvature
                (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M x (t • v₀)) w
                (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M x (τ • v₀)) t) ≤ b := by
        intro w₀ v₀ t ht w hli
        have hw₀ : ‖w₀‖ = dist x z := norm_riemannianLog_eq_dist hU hz
        have hv₀ : ‖v₀‖ = 1 := by
          dsimp only [v₀]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hw₀, inv_mul_cancel₀ hpos.ne']
        exact hK v₀ hv₀ t ⟨ht.1, ht.2.trans hlt⟩ w hli
      have hcmp := hessian_dist_ge_curvatureCotangent_sub_sq hU hz hne.symm
        hdom_z.lt_pi_div_sqrt_of_pos hK_z v
      obtain ⟨hcot_ge, hcot_le⟩ := mul_curvatureCotangent_ge_and_le_one hb hdom_z
      have hmul := mul_le_mul_of_nonneg_left hcmp (mul_nonneg zero_le_two hpos.le)
      set c := inner ℝ (mgradient I (dist x) z) v
      have hcs : c ^ 2 ≤ ‖v‖ ^ 2 := by
        have h1 : |c| ≤ ‖mgradient I (dist x) z‖ * ‖v‖ := abs_real_inner_le_norm _ _
        rw [norm_mgradient_dist_eq_one hU hz hne.symm, one_mul] at h1
        rw [← sq_abs c]
        exact pow_le_pow_left₀ (abs_nonneg c) h1 2
      nlinarith [sq_nonneg c, sq_nonneg ‖v‖, hcot_ge, hcot_le, hmul]
  have hχ := isMonotoneCutoff_canonicalMonotoneCutoff
  let η : ℝ → ℝ := fun t ↦ canonicalMonotoneCutoff (2 * t - 1)
  have hη_smooth : ContDiff ℝ ∞ η :=
    hχ.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hη_nonneg : ∀ t, 0 ≤ η t := fun t ↦ hχ.nonneg _
  have hη_le_one : ∀ t, η t ≤ 1 := fun t ↦ hχ.le_one _
  have hη_one : ∀ t, t < 1 / 2 → η t = 1 := fun t ht ↦ hχ.eq_one_of_lt_zero (by linarith)
  have hη_zero : ∀ t, 1 < t → η t = 0 := fun t ht ↦ hχ.eq_zero_of_one_lt (by linarith)
  have hη_hasDeriv : ∀ t, HasDerivAt η (2 * deriv canonicalMonotoneCutoff (2 * t - 1)) t :=
    fun t ↦ by
      have h1 := (hχ.contDiff.differentiable (by simp) (2 * t - 1)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) (2 * 1) t :=
        ((hasDerivAt_id' t).const_mul 2).sub_const 1
      exact (HasDerivAt.comp t h1 h2).congr_deriv (by ring)
  have hη_deriv_nonpos : ∀ t, deriv η t ≤ 0 := fun t ↦ by
    rw [(hη_hasDeriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hχ.deriv_nonpos _)
  have hη_abs_deriv : ∀ t, |deriv η t| ≤ 4 := fun t ↦ by
    rw [(hη_hasDeriv t).deriv, abs_mul, abs_of_nonneg zero_le_two]
    linarith [hχ.abs_deriv_le_two (2 * t - 1)]
  have hη_deriv_zero : ∀ t, 1 < t → deriv η t = 0 := fun t ht ↦ by
    rw [(hη_hasDeriv t).deriv, hχ.deriv_eq_zero_of_one_lt (by linarith), mul_zero]
  have hcb_eq : ∀ σ, 0 ≤ σ → σ < r₀ →
      riemannianExp I M x '' Metric.closedBall 0 σ = Metric.closedBall x σ := by
    intro σ hσ0 hσ_lt
    rw [hU.image_riemannianExp_closedBall (Metric.closedBall_subset_ball hσ_lt) hσ0]
    ext z
    simp [Metric.mem_closedEBall, Metric.mem_closedBall, edist_dist, dist_comm,
      ENNReal.ofReal_le_ofReal_iff hσ0]
  have hcb_compact : ∀ σ, 0 ≤ σ → σ < r₀ → IsCompact (Metric.closedBall x σ) := by
    intro σ hσ0 hσ_lt
    rw [← hcb_eq σ hσ0 hσ_lt]
    exact isCompact_riemannianExp_image_closedBall x
      ((Metric.closedBall_subset_ball hσ_lt).trans hU.subset_expDomain)
  let ψ : ℝ → M → ℝ := fun σ z ↦ if z ∈ Metric.ball x r₀ then η (u z / σ ^ 2) else 0
  let Imass : ℝ → ℝ := fun σ ↦ ∫ z, ψ σ z ∂S.weightMeasure
  have hψ_smooth : ∀ {σ : ℝ}, 0 < σ → σ < r₀ → ContMDiff I 𝓘(ℝ) ∞ (ψ σ) := by
    intro σ hσ0 hσ_lt z
    by_cases hz : z ∈ Metric.ball x r₀
    · have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ η (u q / σ ^ 2)) z :=
        (hη_smooth.contMDiff.comp_contMDiffOn
          (hu_smooth.div_const (σ ^ 2))).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
      simp only [ψ, hq, ↓reduceIte]
    · have hz_out : z ∈ (Metric.closedBall x σ)ᶜ :=
        fun hcb ↦ hz (Metric.closedBall_subset_ball hσ_lt hcb)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with q hq
      dsimp only [ψ]
      split_ifs with hqb
      · apply hη_zero
        have hgt : σ < dist x q := by simpa [Metric.mem_closedBall, dist_comm] using hq
        rw [hu_eq q hqb, one_lt_div (pow_pos hσ0 2)]
        nlinarith
      · rfl
  have hψ_supp : ∀ {σ : ℝ}, 0 < σ → σ < r₀ → ∀ z, ψ σ z ≠ 0 → z ∈ Metric.closedBall x σ := by
    intro σ hσ0 _ z hne
    dsimp only [ψ] at hne
    split_ifs at hne with hzb
    · by_contra hz_cb
      have hgt : σ < dist x z := by simpa [Metric.mem_closedBall, dist_comm] using hz_cb
      refine hne (hη_zero _ ?_)
      rw [hu_eq z hzb, one_lt_div (pow_pos hσ0 2)]
      nlinarith
    · exact absurd rfl hne
  have hint_ψ : ∀ {σ : ℝ}, 0 < σ → σ < r₀ → Integrable (ψ σ) S.weightMeasure := fun hσ0 hσ_lt ↦
    (hψ_smooth hσ0 hσ_lt).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcb_compact _ hσ0.le hσ_lt)
        fun z hz ↦ hψ_supp hσ0 hσ_lt z hz)
  let dψ : ℝ → M → ℝ := fun σ z ↦
    if z ∈ Metric.ball x r₀ then -(2 * u z / σ ^ 3) * deriv η (u z / σ ^ 2) else 0
  have hdψ_int : ∀ {σ : ℝ}, 0 < σ → σ < r₀ → Integrable (dψ σ) S.weightMeasure := by
    intro σ hσ0 hσ_lt
    have hcont : Continuous (dψ σ) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Metric.ball x r₀
      · have hu_c : ContinuousAt u z :=
          hu_smooth.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
        have hd_c : Continuous (deriv η) :=
          (hη_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
        have h1 : ContinuousAt (fun q ↦ -(2 * u q / σ ^ 3) * deriv η (u q / σ ^ 2)) z :=
          (((continuousAt_const.mul hu_c).div_const (σ ^ 3)).neg).mul
            (hd_c.continuousAt.comp (hu_c.div_const (σ ^ 2)))
        refine h1.congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
        simp only [dψ, hq, ↓reduceIte]
      · have hz_out : z ∈ (Metric.closedBall x σ)ᶜ :=
          fun hcb ↦ hz (Metric.closedBall_subset_ball hσ_lt hcb)
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with q hq
        dsimp only [dψ]
        split_ifs with hqb
        · symm
          have hgt : σ < dist x q := by simpa [Metric.mem_closedBall, dist_comm] using hq
          rw [hη_deriv_zero _ (by rw [hu_eq q hqb, one_lt_div (pow_pos hσ0 2)]; nlinarith),
            mul_zero]
        · rfl
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hcb_compact σ hσ0.le hσ_lt) fun z hz ↦ ?_)
    change dψ σ z ≠ 0 at hz
    dsimp only [dψ] at hz
    split_ifs at hz with hzb
    · by_contra hz_cb
      have hgt : σ < dist x z := by simpa [Metric.mem_closedBall, dist_comm] using hz_cb
      refine hz ?_
      rw [hη_deriv_zero _ (by rw [hu_eq z hzb, one_lt_div (pow_pos hσ0 2)]; nlinarith), mul_zero]
    · exact absurd rfl hz
  have hImass_deriv : ∀ {σ₀ : ℝ}, 0 < σ₀ → σ₀ < r₀ →
      HasDerivAt Imass (∫ z, dψ σ₀ z ∂S.weightMeasure) σ₀ := by
    intro σ₀ hσ₀ hσ₀_lt
    let δ : ℝ := min (σ₀ / 2) ((r₀ - σ₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hσ₀) (half_pos (sub_pos.mpr hσ₀_lt))
    have hσ_lo : ∀ s ∈ Metric.ball σ₀ δ, σ₀ / 2 < s := fun s hs ↦ by
      have := abs_lt.mp (Real.dist_eq s σ₀ ▸ Metric.mem_ball.mp hs)
      have hle : δ ≤ σ₀ / 2 := min_le_left _ _
      linarith
    have hσ_hi : ∀ s ∈ Metric.ball σ₀ δ, s < (σ₀ + r₀) / 2 := fun s hs ↦ by
      have := abs_lt.mp (Real.dist_eq s σ₀ ▸ Metric.mem_ball.mp hs)
      have hle : δ ≤ (r₀ - σ₀) / 2 := min_le_right _ _
      linarith
    let R_mid : ℝ := (σ₀ + r₀) / 2
    have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
    have hR_mid_lt : R_mid < r₀ := by dsimp only [R_mid]; linarith
    let C_dom : ℝ := 8 * R_mid ^ 2 / (σ₀ / 2) ^ 3
    have hdom_int : Integrable ((Metric.closedBall x R_mid).indicator fun _ ↦ C_dom)
        S.weightMeasure :=
      (integrableOn_const (hs := (S.weightMeasure_lt_top_of_isCompact
        (hcb_compact R_mid hR_mid_pos.le hR_mid_lt)).ne))
        |>.integrable_indicator Metric.isClosed_closedBall.measurableSet
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := ψ) (F' := dψ)
      (bound := (Metric.closedBall x R_mid).indicator fun _ ↦ C_dom)
      (Metric.ball_mem_nhds σ₀ hδ_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds σ₀ hδ_pos] with s hs
        exact (hint_ψ ((half_pos hσ₀).trans (hσ_lo s hs))
          ((hσ_hi s hs).trans hR_mid_lt)).aestronglyMeasurable)
      (hint_ψ hσ₀ hσ₀_lt)
      (hdψ_int hσ₀ hσ₀_lt).aestronglyMeasurable
      (Eventually.of_forall fun z s hs ↦ ?_)
      hdom_int
      (Eventually.of_forall fun z s hs ↦ ?_)).2
    · have hs_lo := hσ_lo s hs
      have hs_pos : 0 < s := (half_pos hσ₀).trans hs_lo
      have hs_hi := hσ_hi s hs
      rw [Real.norm_eq_abs]
      by_cases hz_cb : z ∈ Metric.closedBall x R_mid
      · rw [indicator_of_mem hz_cb]
        dsimp only [dψ]
        split_ifs with hzb
        · have hu_le : u z ≤ R_mid ^ 2 := by
            rw [hu_eq z hzb]
            have hd : dist x z ≤ R_mid := by simpa [Metric.mem_closedBall, dist_comm] using hz_cb
            nlinarith [dist_nonneg (x := x) (y := z)]
          have hu_nn : 0 ≤ u z := by rw [hu_eq z hzb]; positivity
          rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (mul_nonneg zero_le_two hu_nn),
            abs_of_pos (pow_pos hs_pos 3)]
          have h1 : 2 * u z / s ^ 3 ≤ 2 * R_mid ^ 2 / (σ₀ / 2) ^ 3 :=
            div_le_div₀ (by positivity) (by linarith) (pow_pos (half_pos hσ₀) 3)
              (pow_le_pow_left₀ (by positivity) hs_lo.le 3)
          calc (2 * u z / s ^ 3) * |deriv η (u z / s ^ 2)|
              ≤ (2 * R_mid ^ 2 / (σ₀ / 2) ^ 3) * 4 :=
                mul_le_mul h1 (hη_abs_deriv _) (abs_nonneg _) (by positivity)
            _ = C_dom := by dsimp only [C_dom]; ring
        · rw [abs_zero]; dsimp only [C_dom]; positivity
      · rw [indicator_of_notMem hz_cb]
        dsimp only [dψ]
        split_ifs with hqb
        · have hgt : s < dist x z := by
            have hmid : R_mid < dist x z := by simpa [Metric.mem_closedBall, dist_comm] using hz_cb
            dsimp only [R_mid] at hmid
            linarith
          rw [hη_deriv_zero _ (by rw [hu_eq z hqb, one_lt_div (pow_pos hs_pos 2)]; nlinarith),
            mul_zero, abs_zero]
        · rw [abs_zero]
    · have hs_pos : 0 < s := (half_pos hσ₀).trans (hσ_lo s hs)
      dsimp only [ψ, dψ]
      split_ifs with hzb
      · have h1 : HasDerivAt η (deriv η (u z / s ^ 2)) (u z / s ^ 2) :=
          (hη_smooth.differentiable (by simp) _).hasDerivAt
        have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        have h2 : HasDerivAt (fun w : ℝ ↦ u z / w ^ 2) (-(2 * u z / s ^ 3)) s := by
          have hinv : HasDerivAt (fun w : ℝ ↦ u z * (w ^ 2)⁻¹) (-(2 * u z / s ^ 3)) s :=
            ((hp.inv (pow_ne_zero 2 hs_pos.ne')).const_mul (u z)).congr_deriv
              (by field_simp [hs_pos.ne'])
          simpa only [div_eq_mul_inv] using hinv
        exact (HasDerivAt.comp s h1 h2).congr_deriv (mul_comm _ _)
      · exact hasDerivAt_const s 0
  have hdiff_ineq : ∀ {σ : ℝ}, 0 < σ → σ < r₀ →
      ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * Imass σ ≤
        σ * ∫ z, dψ σ z ∂S.weightMeasure := by
    intro σ hσ0 hσ_lt
    let Wσ : (z : M) → TangentSpace I z := fun z ↦
      if z ∈ Metric.ball x r₀ then (((1 / 2 : ℝ) * η (u z / σ ^ 2)) • mgradient I u z) else 0
    have hWσ_supp_sub : Function.support (fun z ↦ (Wσ z : E)) ⊆ Metric.closedBall x σ := by
      intro z hz
      change (Wσ z : E) ≠ 0 at hz
      by_cases hzb : z ∈ Metric.ball x r₀
      · by_contra hz_cb
        have hgt : σ < dist x z := by simpa [Metric.mem_closedBall, dist_comm] using hz_cb
        have hηz : η (u z / σ ^ 2) = 0 :=
          hη_zero (u z / σ ^ 2) (by rw [hu_eq z hzb, one_lt_div (pow_pos hσ0 2)]; nlinarith)
        apply hz
        simp only [Wσ, hzb, ↓reduceIte, hηz, mul_zero, zero_smul]
      · exfalso
        apply hz
        simp only [Wσ, hzb, ↓reduceIte]
    have hWσ_tsupp_sub : tsupport (α := E) Wσ ⊆ Metric.closedBall x σ :=
      closure_minimal hWσ_supp_sub Metric.isClosed_closedBall
    have hWσ_supp : HasCompactSupport (β := E) Wσ :=
      (hcb_compact σ hσ0.le hσ_lt).of_isClosed_subset (isClosed_tsupport _) hWσ_tsupp_sub
    have hWσ_c1 : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, Wσ z⟩ : TangentBundle I M)) := by
      intro z
      by_cases hz : z ∈ Metric.ball x r₀
      · have hu_c2 : ContMDiffOn I 𝓘(ℝ) (1 + 1) u (Metric.ball x r₀) :=
          hu_smooth.of_le (by simp)
        have hGu : ContMDiffAt I I.tangent 1
            (fun q ↦ (⟨q, mgradient I u q⟩ : TangentBundle I M)) z :=
          contMDiffAt_mgradient (n := 1)
            (hu_c2.contMDiffAt (Metric.isOpen_ball.mem_nhds hz))
        have hsc : ContMDiffAt I 𝓘(ℝ) 1 (fun q ↦ (1 / 2 : ℝ) * η (u q / σ ^ 2)) z :=
          contMDiffAt_const.mul
            (((hη_smooth.contMDiff.comp_contMDiffOn (hu_smooth.div_const (σ ^ 2))).contMDiffAt
              (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp))
        refine (hsc.smul_section hGu).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
        simp only [Wσ, hq, ↓reduceIte]
        rfl
      · have hz_out : z ∈ (Metric.closedBall x σ)ᶜ :=
          fun hcb ↦ hz (Metric.closedBall_subset_ball hσ_lt hcb)
        have hzero : ContMDiffAt I I.tangent 1
            (fun q : M ↦ (⟨q, (0 : TangentSpace I q)⟩ : TangentBundle I M)) z :=
          (contMDiff_tangentBundle_mk_zero (I := I) (n := 1) contMDiff_id).contMDiffAt
        refine hzero.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with q hq
        have hq0 : (Wσ q : E) = 0 := by
          by_contra hne
          exact hq (hWσ_supp_sub (Function.mem_support.mpr hne))
        exact congrArg (TotalSpace.mk' E q) hq0
    have hstat0 : ∫ z, subspaceDivergence I (S.tangentSubspaceAt z) Wσ ∂S.weightMeasure = 0 := by
      simpa only [S.firstVariation_def] using S.isStationary_def.mp hStat Wσ hWσ_c1 hWσ_supp
    have hae_le : ∀ᵐ z ∂S.weightMeasure,
        ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * ψ σ z + (-σ * dψ σ z) ≤
          subspaceDivergence I (S.tangentSubspaceAt z) Wσ := by
      filter_upwards [S.ae_isRegularPoint] with z hz_reg
      have _ : CompleteSpace (S.tangentSubspaceAt z) := FiniteDimensional.completeSpace ℝ _
      by_cases hzb : z ∈ Metric.ball x r₀
      · let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * η (s / σ ^ 2)
        have hg_deriv : ∀ s : ℝ, HasDerivAt g ((1 / (2 * σ ^ 2)) * deriv η (s / σ ^ 2)) s :=
          fun s ↦ by
            have h1 := (hη_smooth.differentiable (by simp) (s / σ ^ 2)).hasDerivAt
            have h2 : HasDerivAt (fun w : ℝ ↦ w / σ ^ 2) (1 / σ ^ 2) s := by
              simpa using (hasDerivAt_id' s).div_const (σ ^ 2)
            exact ((HasDerivAt.comp s h1 h2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        have hW_ev : (fun q ↦ (Wσ q : E)) =ᶠ[𝓝 z]
            fun q ↦ (((g ∘ u) • mgradient I u) q : E) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with q hq
          simp only [Wσ, g, hq, ↓reduceIte]
          rfl
        have hT_ev : (fun q ↦ (⟨q, ((g ∘ u) • mgradient I u) q⟩ : TangentBundle I M)) =ᶠ[𝓝 z]
            fun q ↦ (⟨q, Wσ q⟩ : TangentBundle I M) :=
          hW_ev.symm.mono fun q hq ↦ congrArg (TotalSpace.mk' E q) hq
        have hu_c2_at : ContMDiffAt I 𝓘(ℝ) 2 u z :=
          (hu_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hzb)).of_le (by simp)
        have hW_md : MDiffAt (T% Wσ) z := hWσ_c1.mdifferentiableAt one_ne_zero
        have hgu_md : MDiffAt (T% ((g ∘ u) • mgradient I u)) z := hW_md.congr_of_eventuallyEq hT_ev
        have hdiv_congr : subspaceDivergence I (S.tangentSubspaceAt z) Wσ =
            subspaceDivergence I (S.tangentSubspaceAt z) ((g ∘ u) • mgradient I u) := by
          rw [subspaceDivergence_def, subspaceDivergence_def,
            (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
              hW_md hgu_md Filter.univ_mem hW_ev]
        rw [hdiv_congr, subspaceDivergence_comp_smul_mgradient (S.tangentSubspaceAt z)
          (hg_deriv (u z)).differentiableAt hu_c2_at, (hg_deriv (u z)).deriv]
        have hdim : Module.finrank ℝ (S.tangentSubspaceAt z) = k :=
          S.finrank_tangentSubspaceAt_of_isRegularPoint hz_reg
        let bP := stdOrthonormalBasis ℝ (S.tangentSubspaceAt z)
        have htr_ge : ((2 : ℝ) - b * u z) * (k : ℝ) ≤
            subspaceHessianTrace I (S.tangentSubspaceAt z) u := by
          rw [subspaceHessianTrace_eq_sum_orthonormalBasis _ u bP]
          calc ((2 : ℝ) - b * u z) * (k : ℝ)
              = ∑ _i : Fin (Module.finrank ℝ (S.tangentSubspaceAt z)), (2 - b * u z) := by
                  simp [hdim, Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ i, hessian I u z (bP i) (bP i) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have hb1 : ‖(bP i : TangentSpace I z)‖ = 1 :=
                    (Submodule.norm_coe (bP i)).trans (bP.orthonormal.1 i)
                  simpa [hb1] using hu_hess_ge z hzb (bP i)
        have hterm1 : ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * ψ σ z ≤
            g (u z) * subspaceHessianTrace I (S.tangentSubspaceAt z) u := by
          simp only [ψ, g, hzb, ↓reduceIte]
          by_cases hη0 : η (u z / σ ^ 2) = 0
          · simp [hη0]
          · have hu_le_σ2 : u z ≤ σ ^ 2 := by
              by_contra hgt
              exact hη0 (hη_zero _ ((one_lt_div (pow_pos hσ0 2)).mpr (not_le.mp hgt)))
            have h1 : (2 - b * σ ^ 2) * (k : ℝ) ≤ (2 - b * u z) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg k)
            have hη_pos : 0 ≤ η (u z / σ ^ 2) := hη_nonneg _
            nlinarith [htr_ge, h1]
        have hproj_le : ‖(S.tangentSubspaceAt z).starProjection (mgradient I u z)‖ ^ 2 ≤
            4 * u z := by
          have hle : ‖(S.tangentSubspaceAt z).starProjection (mgradient I u z)‖ ≤
              2 * dist x z :=
            (Submodule.norm_starProjection_apply_le _ _).trans (hu_grad_norm z hzb).le
          have hsq : ‖(S.tangentSubspaceAt z).starProjection (mgradient I u z)‖ ^ 2 ≤
              (2 * dist x z) ^ 2 := by
            nlinarith [norm_nonneg ((S.tangentSubspaceAt z).starProjection (mgradient I u z)),
              dist_nonneg (x := x) (y := z)]
          rw [hu_eq z hzb]
          linarith
        have hterm2 : -σ * dψ σ z ≤
            1 / (2 * σ ^ 2) * deriv η (u z / σ ^ 2) *
              ‖(S.tangentSubspaceAt z).starProjection (mgradient I u z)‖ ^ 2 := by
          simp only [dψ, hzb, ↓reduceIte]
          have hd_np : deriv η (u z / σ ^ 2) ≤ 0 := hη_deriv_nonpos _
          have hleft_eq : -σ * (-(2 * u z / σ ^ 3) * deriv η (u z / σ ^ 2)) =
              1 / (2 * σ ^ 2) * deriv η (u z / σ ^ 2) * (4 * u z) := by
            field_simp [hσ0.ne']
            ring
          rw [hleft_eq]
          have hfac : 1 / (2 * σ ^ 2) * deriv η (u z / σ ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hd_np
          exact mul_le_mul_of_nonpos_left hproj_le hfac
        linarith
      · have hz_tsupp : z ∉ tsupport (α := E) Wσ :=
          fun hmem ↦ hzb (Metric.closedBall_subset_ball hσ_lt (hWσ_tsupp_sub hmem))
        simp only [ψ, dψ, hzb, ↓reduceIte, mul_zero, add_zero,
          subspaceDivergence_eq_zero_of_notMem_tsupport _ hz_tsupp, le_refl]
    have hint1 : Integrable (fun z ↦ ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * ψ σ z)
        S.weightMeasure := (hint_ψ hσ0 hσ_lt).const_mul _
    have hint2 : Integrable (fun z ↦ -σ * dψ σ z) S.weightMeasure :=
      (hdψ_int hσ0 hσ_lt).const_mul _
    have hint_ineq : ∫ z, ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * ψ σ z + (-σ * dψ σ z)
        ∂S.weightMeasure ≤
        ∫ z, subspaceDivergence I (S.tangentSubspaceAt z) Wσ ∂S.weightMeasure :=
      integral_mono_ae (hint1.add hint2)
        (S.integrable_subspaceDivergence_of_hasCompactSupport hWσ_c1 hWσ_supp) hae_le
    rw [hstat0, integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hint_ineq
    dsimp only [Imass]
    linarith
  let Φfun : ℝ → ℝ := fun σ ↦
    Real.exp ((k : ℝ) * b / 4 * σ ^ 2) * σ ^ (-(k : ℝ)) * Imass σ
  have hΦ_deriv : ∀ {σ : ℝ}, 0 < σ → σ < r₀ →
      HasDerivAt Φfun
        (Real.exp ((k : ℝ) * b / 4 * σ ^ 2) * σ ^ (-(k : ℝ) - 1) *
          (σ * (∫ z, dψ σ z ∂S.weightMeasure) -
            ((k : ℝ) - (k : ℝ) * b / 2 * σ ^ 2) * Imass σ)) σ := by
    intro σ hσ0 hσ_lt
    have hp : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * b / 4 * s ^ 2)
        ((k : ℝ) * b / 4 * (2 * σ)) σ := by
      simpa using (hasDerivAt_pow 2 σ).const_mul ((k : ℝ) * b / 4)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((k : ℝ) * b / 4 * s ^ 2))
        (Real.exp ((k : ℝ) * b / 4 * σ ^ 2) * ((k : ℝ) * b / 2 * σ)) σ :=
      hp.exp.congr_deriv (by ring)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(k : ℝ)))
        (-(k : ℝ) * σ ^ (-(k : ℝ) - 1)) σ :=
      Real.hasDerivAt_rpow_const (Or.inl hσ0.ne')
    refine ((hexp.mul hrpow).mul (hImass_deriv hσ0 hσ_lt)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    have hpow_split : σ ^ (-(k : ℝ)) = σ ^ (-(k : ℝ) - 1) * σ := by
      have h1 : -(k : ℝ) - 1 + 1 = -(k : ℝ) := by ring
      rw [← Real.rpow_add_one hσ0.ne', h1]
    rw [hpow_split]
    ring
  have hΦ_mono : MonotoneOn Φfun (Ioo 0 r₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 r₀)
      (fun σ hσ ↦ (hΦ_deriv hσ.1 hσ.2).continuousAt.continuousWithinAt)
      (fun σ hσ ↦ (hΦ_deriv (interior_subset hσ).1
        (interior_subset hσ).2).differentiableAt.differentiableWithinAt) fun σ hσ ↦ ?_
    have hσ_mem : σ ∈ Ioo 0 r₀ := interior_subset hσ
    rw [(hΦ_deriv hσ_mem.1 hσ_mem.2).deriv]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hσ_mem.1.le _))
      (sub_nonneg.mpr (hdiff_ineq hσ_mem.1 hσ_mem.2))
  have hImass_r₁_le : Imass r₁ ≤ (S.weightMeasure (Metric.closedBall x r₁)).toReal := by
    have hfin : S.weightMeasure (Metric.closedBall x r₁) ≠ ⊤ :=
      (S.weightMeasure_lt_top_of_isCompact (hcb_compact r₁ hr₁_pos.le hr₁_lt_r₀)).ne
    calc Imass r₁
        ≤ ∫ z, (Metric.closedBall x r₁).indicator (fun _ ↦ (1 : ℝ)) z ∂S.weightMeasure := by
            refine integral_mono (hint_ψ hr₁_pos hr₁_lt_r₀)
              ((integrableOn_const (hs := hfin)).integrable_indicator
                Metric.isClosed_closedBall.measurableSet) fun z ↦ ?_
            by_cases hz : z ∈ Metric.closedBall x r₁
            · rw [indicator_of_mem hz]
              dsimp only [ψ]
              split_ifs
              · exact hη_le_one _
              · exact zero_le_one
            · rw [indicator_of_notMem hz]
              by_contra hlt
              exact hz (hψ_supp hr₁_pos hr₁_lt_r₀ z (ne_of_gt (not_le.mp hlt)))
      _ = (S.weightMeasure (Metric.closedBall x r₁)).toReal := by
            rw [integral_indicator Metric.isClosed_closedBall.measurableSet]
            simp [Measure.real]
  have hlim_le : (1 / Real.sqrt 2) ^ k *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal ≤ Φfun r₁ := by
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    have _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨R, hSR⟩ := S.exists_rep
    have hIntR : (RectifiableManifoldVarifold.mk R).IsIntegral := hSR ▸ hInt
    have hRegR : (RectifiableManifoldVarifold.mk R).IsRegularPoint x := hSR ▸ hReg
    have hΦmono : MonotoneOn
        (fun σ ↦ Real.exp ((k : ℝ) * b / 4 * σ ^ 2) * σ ^ (-(k : ℝ)) *
          ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure) (Ioo 0 r₀) := by
      simpa only [← hSR] using hΦ_mono
    suffices hgoal : (1 / Real.sqrt 2) ^ k *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal ≤
        Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2) * r₁ ^ (-(k : ℝ)) *
          ∫ z, ψ r₁ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure by
      simpa only [← hSR] using hgoal
    have hW := RectifiableManifoldVarifold.hasTangentPlaneAt_tangentSubspaceAt
      (S := RectifiableManifoldVarifold.mk R) hRegR
    rw [RectifiableManifoldVarifold.hasTangentPlaneAt_mk, isManifoldTangentPlaneAt_def] at hW
    set W := (RectifiableManifoldVarifold.mk R).tangentSubspaceAt x
    let φ : TangentSpace I x → ℝ := fun v ↦ η (‖v‖ ^ 2)
    have hφ_cont : Continuous φ := hη_smooth.continuous.comp (continuous_norm.pow 2)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : TangentSpace I x) 1) fun v hv ↦ ?_
      by_contra hgt
      have hv1 : 1 < ‖v‖ := by simpa [Metric.mem_closedBall] using hgt
      exact hv (hη_zero _ (by nlinarith))
    have htend := hW.2 hr₀_pos hU hφ_cont hφ_supp
    have hev_le : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        σ ^ (-(k : ℝ)) * ∫ z in R.supportSet ∩ Metric.ball x r₀,
          φ (σ⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k] ≤
        Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2) * r₁ ^ (-(k : ℝ)) *
          ∫ z, ψ r₁ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure := by
      filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with σ hσ
      have hσ_r₀ : σ < r₀ := hσ.2.trans hr₁_lt_r₀
      have hint_le : ∫ z in R.supportSet ∩ Metric.ball x r₀,
          φ (σ⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k] ≤
          ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure := by
        have hle_meas := RectifiableManifoldVarifold.restrict_le_weightMeasure_of_isIntegral hIntR
        have hψR_int : Integrable (ψ σ) (RectifiableManifoldVarifold.mk R).weightMeasure :=
          (hψ_smooth hσ.1 hσ_r₀).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hcb_compact σ hσ.1.le hσ_r₀)
              fun z hz ↦ hψ_supp hσ.1 hσ_r₀ z hz)
        have hψ_restr_int : Integrable (ψ σ) (μHE[k].restrict R.supportSet) :=
          hψR_int.mono_measure hle_meas
        have hpt_eq : ∀ z ∈ R.supportSet ∩ Metric.ball x r₀,
            φ (σ⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) = ψ σ z := fun z hz ↦ by
          simp only [φ, ψ, hz.2, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hσ.1, norm_riemannianLog_eq_dist hU hz.2, hu_eq z hz.2]
          field_simp [hσ.1.ne']
        have h1 : ∫ z in R.supportSet ∩ Metric.ball x r₀,
            φ (σ⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k] =
            ∫ z in Metric.ball x r₀, ψ σ z ∂(μHE[k].restrict R.supportSet) := by
          rw [setIntegral_congr_fun (R.measurableSet_supportSet.inter measurableSet_ball) hpt_eq,
            Measure.restrict_restrict measurableSet_ball, inter_comm]
        rw [h1]
        calc ∫ z in Metric.ball x r₀, ψ σ z ∂(μHE[k].restrict R.supportSet)
            ≤ ∫ z, ψ σ z ∂(μHE[k].restrict R.supportSet) :=
              setIntegral_le_integral hψ_restr_int (Eventually.of_forall fun z ↦ by
                dsimp only [ψ]; split_ifs <;> [exact hη_nonneg _; exact le_rfl])
          _ ≤ ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure :=
              integral_mono_measure hle_meas
                (Eventually.of_forall fun z ↦ by
                  dsimp only [ψ]; split_ifs <;> [exact hη_nonneg _; exact le_rfl])
                hψR_int
      have hexp1 : 1 ≤ Real.exp ((k : ℝ) * b / 4 * σ ^ 2) := Real.one_le_exp (by positivity)
      have hI_nn : 0 ≤ ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure :=
        integral_nonneg fun z ↦ by dsimp only [ψ]; split_ifs <;> [exact hη_nonneg _; exact le_rfl]
      calc σ ^ (-(k : ℝ)) * ∫ z in R.supportSet ∩ Metric.ball x r₀,
            φ (σ⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k]
          ≤ σ ^ (-(k : ℝ)) * ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure :=
            mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hσ.1.le _)
        _ ≤ Real.exp ((k : ℝ) * b / 4 * σ ^ 2) * σ ^ (-(k : ℝ)) *
              ∫ z, ψ σ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hσ.1.le _) hI_nn) hexp1
        _ ≤ Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2) * r₁ ^ (-(k : ℝ)) *
              ∫ z, ψ r₁ z ∂(RectifiableManifoldVarifold.mk R).weightMeasure :=
            hΦmono ⟨hσ.1, hσ_r₀⟩ ⟨hr₁_pos, hr₁_lt_r₀⟩ hσ.2.le
    have hW_int_le := le_of_tendsto htend hev_le
    have hφW_int : IntegrableOn φ (W : Set (TangentSpace I x)) μHE[k] := by
      let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
        ((stdOrthonormalBasis ℝ W).reindex (finCongr hW.1)).repr.symm
      let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] TangentSpace I x :=
        W.subtypeₗᵢ.comp eW.toLinearIsometry
      have hrange : range Φ = (W : Set (TangentSpace I x)) := Set.ext fun z ↦
        ⟨by rintro ⟨w, rfl⟩; exact (eW w).2, fun hz ↦ ⟨eW.symm ⟨z, hz⟩, by simp [Φ]⟩⟩
      have hmeas : μHE[k].restrict (W : Set (TangentSpace I x)) =
          Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
        rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      rw [IntegrableOn, hmeas, integrable_map_measure hφ_cont.aestronglyMeasurable
        Φ.continuous.aemeasurable]
      exact (hφ_cont.comp Φ.continuous).integrable_of_hasCompactSupport
        (hφ_supp.comp_isClosedEmbedding Φ.isometry.isClosedEmbedding)
    let δ₀ : ℝ := 1 / Real.sqrt 2
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hvol_eq : (μHE[k] ((W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀)).toReal =
        (1 / Real.sqrt 2) ^ k *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hb1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) δ₀ = univ :=
          eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0, hδ₀_pos]
        have hb2 : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ :=
          eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]
        rw [submodule_inter_ball_euclideanHausdorffMeasure_eq W hW.1 W.zero_mem δ₀,
          hb1, hb2, pow_zero, one_mul]
      · have _ : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
          ⟨0, EuclideanSpace.single ⟨0, hk_pos⟩ (1 : ℝ), fun h ↦
            zero_ne_one' ℝ
              (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk_pos⟩) h)⟩
        rw [submodule_inter_ball_euclideanHausdorffMeasure_eq W hW.1 W.zero_mem δ₀,
          Measure.addHaar_ball _ _ hδ₀_pos.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hδ₀_pos.le k)]
    have hW_ball_le : (μHE[k] ((W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀)).toReal ≤
        ∫ y in (W : Set (TangentSpace I x)), φ y ∂μHE[k] := by
      have hsub_b : (W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀ ⊆ W := inter_subset_left
      have hfin_b : μHE[k] ((W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀) ≠ ⊤ := by
        rw [submodule_inter_ball_euclideanHausdorffMeasure_eq W hW.1 W.zero_mem δ₀]
        exact measure_ball_lt_top.ne
      calc (μHE[k] ((W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀)).toReal
          = ∫ _y in (W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀, (1 : ℝ) ∂μHE[k] := by
              simp [Measure.real]
        _ ≤ ∫ y in (W : Set (TangentSpace I x)) ∩ Metric.ball 0 δ₀, φ y ∂μHE[k] := by
              refine setIntegral_mono_on (integrableOn_const (hs := hfin_b))
                (hφW_int.mono_set hsub_b)
                ((Submodule.isClosed_of_finiteDimensional W).measurableSet.inter measurableSet_ball)
                fun y hy ↦ ?_
              have hy_lt : ‖y‖ ^ 2 < 1 / 2 := by
                have hyb : ‖y‖ < 1 / Real.sqrt 2 := mem_ball_zero_iff.mp hy.2
                have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
                  rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
                nlinarith [norm_nonneg y]
              exact (hη_one _ hy_lt).ge
        _ ≤ ∫ y in (W : Set (TangentSpace I x)), φ y ∂μHE[k] :=
              setIntegral_mono_set hφW_int (Eventually.of_forall fun y ↦ hη_nonneg _)
                hsub_b.eventuallySubset
    linarith [hvol_eq, hW_ball_le, hW_int_le]
  have hreal_bound : Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * (r₁ / Real.sqrt 2) ^ k *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal ≤
      (S.weightMeasure (Metric.closedBall x r₁)).toReal := by
    have hmul := mul_le_mul_of_nonneg_left hlim_le
      (mul_nonneg (Real.exp_nonneg (-((k : ℝ) * b / 4 * r₁ ^ 2))) (pow_nonneg hr₁_pos.le k))
    have hrpow_inv : (r₁ : ℝ) ^ k * r₁ ^ (-(k : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr₁_pos, add_neg_cancel, Real.rpow_zero]
    have hexp_inv : Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) *
        Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hrhs_eq : Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * r₁ ^ k * Φfun r₁ = Imass r₁ := by
      dsimp only [Φfun]
      calc Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * r₁ ^ k *
            (Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2) * r₁ ^ (-(k : ℝ)) * Imass r₁)
          = (Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * Real.exp ((k : ℝ) * b / 4 * r₁ ^ 2)) *
              (r₁ ^ k * r₁ ^ (-(k : ℝ))) * Imass r₁ := by ring
        _ = Imass r₁ := by rw [hexp_inv, hrpow_inv, one_mul, one_mul]
    have hlhs_eq : Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * r₁ ^ k *
        ((1 / Real.sqrt 2) ^ k *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal) =
        Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * (r₁ / Real.sqrt 2) ^ k *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := by
      rw [div_eq_mul_one_div r₁ (Real.sqrt 2), mul_pow]
      ring
    linarith [hmul, hrhs_eq, hlhs_eq, hImass_r₁_le]
  calc ENNReal.ofReal (Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * (r₁ / Real.sqrt 2) ^ k *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal)
      ≤ ENNReal.ofReal (S.weightMeasure (Metric.closedBall x r₁)).toReal :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ ≤ S.weightMeasure (Metric.closedBall x r₁) := ENNReal.ofReal_toReal_le
    _ ≤ S.weightMeasure (Metric.ball x r) :=
        measure_mono (Metric.closedBall_subset_ball hr₁_lt_r)

private theorem isNormalDomain_ball_map_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (Φ : RiemannianIsometry I I M M) {o : M} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hU : IsNormalDomain I M o (Metric.ball 0 r₀)) :
    IsNormalDomain I M (Φ o) (Metric.ball 0 r₀) where
  isOpen := Metric.isOpen_ball
  zero_mem := Metric.mem_ball_self hr₀
  starConvex := convex_ball (0 : TangentSpace I (Φ o)) r₀ |>.starConvex (Metric.mem_ball_self hr₀)
  subset_expDomain w hw := by
    obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv o
    let v : TangentSpace I o := e.symm w
    have hvw : mfderiv I I Φ o v = w := by rw [← he v, e.apply_symm_apply]
    have hv_ball : v ∈ Metric.ball (0 : TangentSpace I o) r₀ := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hw
    rw [← hvw, Φ.mfderiv_mem_expDomain_iff]
    exact hU.subset_expDomain hv_ball
  injOn w₁ hw₁ w₂ hw₂ hexp := by
    obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv o
    let v₁ : TangentSpace I o := e.symm w₁
    let v₂ : TangentSpace I o := e.symm w₂
    have hv₁w : mfderiv I I Φ o v₁ = w₁ := by rw [← he v₁, e.apply_symm_apply]
    have hv₂w : mfderiv I I Φ o v₂ = w₂ := by rw [← he v₂, e.apply_symm_apply]
    have hv₁_ball : v₁ ∈ Metric.ball (0 : TangentSpace I o) r₀ := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hw₁
    have hv₂_ball : v₂ ∈ Metric.ball (0 : TangentSpace I o) r₀ := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp hw₂
    rw [← hv₁w, ← hv₂w, Φ.riemannianExp_mfderiv, Φ.riemannianExp_mfderiv] at hexp
    have hv_eq : v₁ = v₂ := hU.injOn hv₁_ball hv₂_ball (Φ.toDiffeomorph.injective hexp)
    rw [← hv₁w, ← hv₂w, hv_eq]
  isLocalDiffeomorphOn w := by
    obtain ⟨e, he⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv o
    have hfn : riemannianExp I M (Φ o) =
        Φ ∘ riemannianExp I M o ∘ e.symm.toContinuousLinearEquiv := by
      ext u
      have hu : mfderiv I I Φ o (e.symm u) = u := by rw [← he, e.apply_symm_apply]
      simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      conv_lhs => rw [← hu]
      exact Φ.riemannianExp_mfderiv o (e.symm u)
    rw [hfn]
    have he_loc := e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph w.val
    rw [ContinuousLinearEquiv.coe_toDiffeomorph] at he_loc
    have hv_ball : e.symm w.val ∈ Metric.ball (0 : TangentSpace I o) r₀ := by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp w.property
    have hexp_loc := hU.isLocalDiffeomorphOn ⟨e.symm w.val, hv_ball⟩
    have hΦ_loc := Φ.toDiffeomorph.isLocalDiffeomorph (riemannianExp I M o (e.symm w.val))
    exact IsLocalDiffeomorphAt.comp (K := I) (P := M)
      (IsLocalDiffeomorphAt.comp (K := I) (P := M) he_loc hexp_loc) hΦ_loc

/-- **Uniform Small-Ball Mass Lower Bound on Homogeneous Riemannian Manifolds.** -/
theorem exists_stationaryVarifold_ball_lower_bound_of_isPretransitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [Nonempty M]
    (htrans : MulAction.IsPretransitive (Isom I M) M)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : RectifiableManifoldVarifold I M k), S.IsStationary → S.IsIntegral →
        ∀ x : M, S.IsRegularPoint x →
          ENNReal.ofReal δ ≤ S.weightMeasure (Metric.ball x r) := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let o : M := Classical.arbitrary M
  obtain ⟨r₀, b, hr₀_pos, hb_pos, hU_o, hr₀_dom, _, hsec_o⟩ :=
    exists_normalBall_sectionalCurvature_le (I := I) o
  set r₁ : ℝ := min (r / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr) (half_pos hr₀_pos)
  let δ : ℝ := Real.exp (-((k : ℝ) * b / 4 * r₁ ^ 2)) * (r₁ / Real.sqrt 2) ^ k *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal
  have hω_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ_pos, fun S hStat hInt x hReg ↦ ?_⟩
  obtain ⟨Φ, hΦx⟩ := htrans.exists_smul_eq o x
  rw [RiemannianIsometry.smul_def] at hΦx
  subst hΦx
  have hU_x : IsNormalDomain I M (Φ o) (Metric.ball 0 r₀) :=
    isNormalDomain_ball_map_riemannianIsometry Φ hr₀_pos hU_o
  have hsec_x : ∀ v : TangentSpace I (Φ o), ‖v‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r₀,
      ∀ w : TangentSpace I (riemannianExp I M (Φ o) (t • v)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M (Φ o) (τ • v)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M (Φ o) (t • v)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M (Φ o) (τ • v)) t) ≤ b := by
    intro v hv1 t ht
    set q : M := riemannianExp I M (Φ o) (t • v)
    intro w hli
    have hq_ball : q ∈ Metric.ball (Φ o) r₀ := by
      have ht_ball : t • v ∈ Metric.ball (0 : TangentSpace I (Φ o)) r₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hv1, mul_one]
        exact ht.2
      rw [Metric.mem_ball, dist_comm, hU_x.dist_riemannianExp_eq_of_mem_ball Subset.rfl ht_ball]
      exact mem_ball_zero_iff.mp ht_ball
    set vel : TangentSpace I q := curveVelocity I (fun τ : ℝ ↦ riemannianExp I M (Φ o) (τ • v)) t
    have hq_pre : Φ.symm q ∈ Metric.ball o r₀ := by
      have hisom : Isometry Φ.symm := IsometryClass.isometry Φ.symm
      rw [Metric.mem_ball, ← Φ.symm_apply_apply o, hisom.dist_eq]
      exact Metric.mem_ball.mp hq_ball
    have hli_pre : LinearIndependent ℝ ![mfderiv I I Φ.symm q w, mfderiv I I Φ.symm q vel] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_smul, ← map_add] at hc
      have h0 := Φ.symm.isLocalRiemannianIsometry.mfderiv_injective q (hc.trans (map_zero _).symm)
      refine Fintype.linearIndependent_iff.mp hli c ?_
      rw [Fin.sum_univ_two]
      simpa using h0
    have hsec_pull := Φ.symm.isLocalRiemannianIsometry.sectionalCurvature_mfderiv q w vel
    rw [← hsec_pull]
    exact hsec_o (Φ.symm q) hq_pre _ _ hli_pre
  exact stationaryVarifold_normalBall_mass_lower_bound hb_pos hU_x hr₀_dom hsec_x S hStat hInt
    hReg hr

end SmallBallMonotonicity

/-! ### 2. Cartan transitivity and symmetric-space small-ball mass lower bounds -/

/-- Pointwise geodesic-symmetry predicate on `(I, M)`: every point `p : M` admits an isometric
geodesic symmetry `s : Isom I M` fixing `p` with `ds_p = -id`. -/
def HasGeodesicSymmetries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ s : Isom I M,
    s p = p ∧ mfderiv I I s p = -ContinuousLinearMap.id ℝ (TangentSpace I p)

theorem hasGeodesicSymmetries_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    HasGeodesicSymmetries I M ↔
      ∀ p : M, ∃ s : Isom I M,
        s p = p ∧ mfderiv I I s p = -ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  rfl

@[simp]
theorem hasGeodesicSymmetries_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    HasGeodesicSymmetries I M ↔
      ∀ p : M, ∃ s : Isom I M,
        s p = p ∧ mfderiv I I s p = -ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  rfl

/-- Euclidean space `ℝ^n` admits global geodesic symmetries `x ↦ 2p - x`. -/
theorem hasGeodesicSymmetries_euclideanSpace (n : ℕ) :
    HasGeodesicSymmetries 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := by
  rw [hasGeodesicSymmetries_def]
  intro p
  let negL : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := (-·), invFun := (-·), map_add' := neg_add,
      map_smul' := fun r x ↦ (smul_neg r x).symm, left_inv := neg_neg, right_inv := neg_neg,
      norm_map' := norm_neg }
  let f : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    negL.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ ((2 : ℝ) • p))
  have hfp : f p = p := by change (2 : ℝ) • p + (-p) = p; rw [two_smul]; abel
  refine ⟨f.toRiemannianIsometry, by simp [hfp], ?_⟩
  ext v
  have hf : HasFDerivAt (⇑f) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ) • p) p).add ((hasFDerivAt_id (𝕜 := ℝ) p).neg)
    rw [zero_add] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ext i; simp [f, negL])
  rw [AffineIsometryEquiv.coe_toRiemannianIsometry]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⇑f) p v = _
  rw [hf.hasMFDerivAt.mfderiv]; rfl

/-- **Cartan's Transitivity Theorem for Globally Symmetric Riemannian Spaces.** -/
theorem HasGeodesicSymmetries.isPretransitive_isom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [ConnectedSpace M]
    (hSym : HasGeodesicSymmetries I M) :
    MulAction.IsPretransitive (Isom I M) M := by
  rw [hasGeodesicSymmetries_def] at hSym
  refine ⟨fun x₀ y₀ ↦ ?_⟩
  have hlocal : ∀ p : M, ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
      ∃ Φ : Isom I M, Φ p = q := by
    intro p
    obtain ⟨r₀, hr₀, hU⟩ := Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
    refine ⟨r₀ / 2, half_pos hr₀, fun q hq ↦ ?_⟩
    have hq_r₀ : q ∈ Metric.ball p r₀ := Metric.ball_subset_ball (half_le_self hr₀.le) hq
    let v : TangentSpace I p := Manifold.riemannianLog I M p (Metric.ball 0 r₀) q
    have hq_img := Manifold.mem_image_riemannianExp_ball_of_mem_ball hU hq_r₀
    have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r₀ := Manifold.riemannianLog_mem hq_img
    have hexp_v : Manifold.riemannianExp I M p v = q := Manifold.riemannianExp_riemannianLog hq_img
    have hv_norm : ‖v‖ < r₀ / 2 := by
      rw [Manifold.norm_riemannianLog_eq_dist hU hq_r₀, dist_comm]
      exact Metric.mem_ball.mp hq
    let u : TangentSpace I p := (1 / 2 : ℝ) • v
    have hu_norm : ‖u‖ < r₀ / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hsub_Ioo : Ioo (-4 : ℝ) 4 ⊆ Manifold.geodesicInterval I M p u := by
      intro t ht
      rw [Manifold.mem_geodesicInterval_iff_smul_mem_expDomain]
      refine hU.subset_expDomain ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have habs : |t| < 4 := abs_lt.mpr ht
      nlinarith [norm_nonneg u]
    let γ : ℝ → M := Manifold.maximalGeodesic I M p u
    have hγ_geod : Manifold.IsGeodesicCurveOn I γ (Ioo (-4) 4) :=
      (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p u).isGeodesicCurveOn.mono
        isOpen_Ioo.uniqueDiffOn hsub_Ioo
    have hγ0 : γ 0 = p := by
      dsimp only [γ]
      rw [← Manifold.riemannianExp_smul, zero_smul, Manifold.riemannianExp_zero]
    have hγ2 : γ 2 = q := by
      dsimp only [γ, u]
      rw [← Manifold.riemannianExp_smul, smul_smul]
      norm_num
      exact hexp_v
    let m : M := γ 1
    let w : TangentSpace I m := Manifold.curveVelocity I γ 1
    have h1_mem : (1 : ℝ) ∈ Ioo (-4 : ℝ) 4 := by norm_num
    have h_pos_full := hγ_geod.isGeodesicCurveOnFrom_comp_add_const h1_mem
    have h_pos : Manifold.IsGeodesicCurveOnFrom I (γ ∘ fun t : ℝ ↦ t + 1)
        (Ioo (-2) 2) m w :=
      h_pos_full.mono isOpen_Ioo.uniqueDiffOn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num)
    have h_neg : Manifold.IsGeodesicCurveOnFrom I
        ((γ ∘ fun t : ℝ ↦ t + 1) ∘ fun t : ℝ ↦ (-1 : ℝ) * t)
        (Ioo (-2) 2) m ((-1 : ℝ) • w) :=
      h_pos.comp_mul_left (-1) isOpen_Ioo.uniqueDiffOn
        (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by norm_num)
    obtain ⟨s, hsm, hds⟩ := hSym m
    have h_sym : Manifold.IsGeodesicCurveOnFrom I
        (s ∘ ((γ ∘ fun t : ℝ ↦ t + 1) ∘ fun t : ℝ ↦ (-1 : ℝ) * t))
        (Ioo (-2) 2) m w := by
      have h := (s.isGeodesicCurveOnFrom_comp_iff (p := m) (v := (-1 : ℝ) • w)).mpr h_neg
      rw [hds, hsm] at h
      simpa only [neg_apply, ContinuousLinearMap.id_apply, neg_one_smul, neg_neg] using h
    have heq := (h_sym.eqOn_of_inter h_pos)
      (by norm_num : (1 : ℝ) ∈ Ioo (max (-2) (-2)) (min 2 2))
    refine ⟨s, ?_⟩
    dsimp only [Function.comp_apply] at heq
    have hleft : (-1 : ℝ) * 1 + 1 = 0 := by ring
    have hright : (1 : ℝ) + 1 = 2 := by ring
    rw [hleft, hγ0, hright, hγ2] at heq
    exact heq
  let O : Set M := MulAction.orbit (Isom I M) x₀
  have hO_open : IsOpen O := by
    rw [Metric.isOpen_iff]
    intro p ⟨Φ, hΦ⟩
    dsimp only at hΦ
    obtain ⟨δ, hδ, hstep⟩ := hlocal p
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    obtain ⟨Ψ, hΨ⟩ := hstep q hq
    exact ⟨Ψ * Φ, by dsimp only; rw [mul_smul, hΦ, RiemannianIsometry.smul_def, hΨ]⟩
  have hO_closed : IsClosed O := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    obtain ⟨δ, hδ, hstep⟩ := hlocal p
    refine ⟨δ, hδ, fun q hq hqO ↦ hp ?_⟩
    obtain ⟨Ψ, hΨ⟩ := hstep q hq
    obtain ⟨Φ, hΦ⟩ := hqO
    dsimp only at hΦ
    exact ⟨Ψ⁻¹ * Φ, by
      dsimp only; rw [mul_smul, hΦ, inv_smul_eq_iff, RiemannianIsometry.smul_def, hΨ]⟩
  have hO_univ : O = univ :=
    IsClopen.eq_univ ⟨hO_closed, hO_open⟩ ⟨x₀, MulAction.mem_orbit_self x₀⟩
  have hyO : y₀ ∈ O := hO_univ.symm ▸ mem_univ y₀
  exact hyO

/-- **Uniform Small-Ball Mass Lower Bound on Globally Symmetric Spaces.** -/
theorem exists_stationaryVarifold_ball_lower_bound_of_hasGeodesicSymmetries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [ConnectedSpace M]
    (hSym : HasGeodesicSymmetries I M)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : RectifiableManifoldVarifold I M k), S.IsStationary → S.IsIntegral →
        ∀ x : M, S.IsRegularPoint x →
          ENNReal.ofReal δ ≤ S.weightMeasure (Metric.ball x r) :=
  exists_stationaryVarifold_ball_lower_bound_of_isPretransitive I M hSym.isPretransitive_isom k hr

/-- **Uniform Small-Ball Mass Lower Bound on Canonical Rank-One Symmetric Spaces.** -/
theorem exists_stationaryVarifold_ball_lower_bound_of_rankOneHyperbolicType
    (T : RankOneHyperbolicType) [MeasurableSpace T.Space] [BorelSpace T.Space]
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    let _ : MetricSpace T.Space :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : RectifiableManifoldVarifold 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space k),
        S.IsStationary → S.IsIntegral →
        ∀ x : T.Space, S.IsRegularPoint x →
          ENNReal.ofReal δ ≤ S.weightMeasure (Metric.ball x r) := by
  let _ : MetricSpace T.Space :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
  exact exists_stationaryVarifold_ball_lower_bound_of_isPretransitive
    𝓘(ℝ, (T.HorizSpace × T.CenterSpace) × ℝ) T.Space
    (DamekRicciHalfSpace.isPretransitive_isom T.bracket) k hr

/-- Concrete nontrivial witness: every `1`-dimensional linear subspace of `ℝ²` has strictly
positive weight measure inside `Metric.ball 0 1` by combining `isStationary`, `isIntegral`, and
`isRegularPoint` with `exists_stationaryVarifold_ball_lower_bound_of_hasGeodesicSymmetries`. -/
theorem euclideanSubspace_ball_lower_bound_witness :
    ∃ (S : RectifiableManifoldVarifold
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1),
      S.IsStationary ∧ S.IsIntegral ∧ S.IsRegularPoint 0 ∧
      0 < S.weightMeasure (Metric.ball 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton he₀_ne
  let S := euclideanSubspaceVarifold W hW
  have hStat := isStationary_euclideanSubspaceVarifold W hW
  have hInt := isIntegral_euclideanSubspaceVarifold W hW
  have hReg := isRegularPoint_euclideanSubspaceVarifold W hW W.zero_mem
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_stationaryVarifold_ball_lower_bound_of_hasGeodesicSymmetries
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (hasGeodesicSymmetries_euclideanSpace 2) 1 zero_lt_one
  refine ⟨S, hStat, hInt, hReg, ?_⟩
  exact (ENNReal.ofReal_pos.mpr hδ).trans_le (hbound S hStat hInt 0 hReg)

end TauCeti.Manifold
