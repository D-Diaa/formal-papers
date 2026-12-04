/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.WorldFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Order-5 Taylor Expansion of Synge's Coordinate World Function

This module establishes the fifth-order Taylor expansion of Synge's coordinate world function
`coordWorldSq c x y` in a Riemann normal coordinate chart `c : NormalChart g p e` for a smooth
symmetric nondegenerate pseudo-Riemannian metric `g` of arbitrary signature:

* `PseudoRiemannian.NormalChart.coordWorldSq_taylor_bound`: uniform `O((‖x‖ + ‖y‖) ^ 6)` error
  bound on a small ball around `0` for
  `coordWorldSq c x y - (G_0(y - x, y - x) - (1/3) Rm_0(y - x, x, x, y - x) -`
  `(1/12) g_p((∇_{x + y} R)_p(y - x, x) x, y - x))`.
* `PseudoRiemannian.NormalChart.minkowskiMetric3_coordWorldSq_witness`: concrete flat-metric
  instantiation on `(ℝ^{2,1}, minkowskiMetric3)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace NormalChart

section WorldTaylorTheory

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F ≃L[ℝ] TangentSpace I p}

private lemma riemannTensor_line_const [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M)
    (u v : TangentSpace I p) (t : ℝ) :
    g.riemannTensor g.leviCivitaConnection p u (v + t • u) (v + t • u) u =
      g.riemannTensor g.leviCivitaConnection p u v v u := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have h1 : g.riemannTensor g.leviCivitaConnection p u u v u = 0 := by
    have h := g.riemannTensor_antisymm_first g.leviCivitaConnection p u u v u
    linarith
  have h2 : g.riemannTensor g.leviCivitaConnection p u u u u = 0 := by
    have h := g.riemannTensor_antisymm_first g.leviCivitaConnection p u u u u
    linarith
  have h3 : g.riemannTensor g.leviCivitaConnection p u v u u = 0 := by
    have h := hmc.riemannTensor_antisymm_last p u v u u
    linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h1, h2, h3, mul_zero, add_zero]

private lemma derivCurvatureTensor_line_eval [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M)
    (u v : TangentSpace I p) (t : ℝ) :
    g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
        (v + t • u) u (v + t • u) (v + t • u)) u =
      g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p v u v v) u +
        t * g p (g.leviCivitaConnection.derivCurvatureTensor
          g.leviCivitaConnection p u u v v) u := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hself (w a b : TangentSpace I p) :
      g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p w a b u) u = 0 := by
    have h := PseudoRiemannian.Conformal.apply_derivCurvatureTensor_eq_neg hmc
      g.leviCivitaConnection p w a b u u
    rw [g.apply_comm p u] at h; linarith
  have ha (w a b : TangentSpace I p) :
      g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p w u u b) a = 0 := by
    rw [g.leviCivitaConnection.derivCurvatureTensor_self g.leviCivitaConnection p w u]; simp
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
    smul_eq_mul, hself, ha, mul_zero, add_zero]

private lemma integral_cubic_poly_eq [T2Space M]
    (c : NormalChart g p e) (x y : F) :
    (∫ t in (0 : ℝ)..1,
      (c.metricAt 0 (y - x) (y - x) -
        (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
          (e (y - x)) (e (x + t • (y - x))) (e (x + t • (y - x))) (e (y - x)) -
        (1 / 6 : ℝ) * g p
          (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            (e (x + t • (y - x))) (e (y - x)) (e (x + t • (y - x))) (e (x + t • (y - x))))
          (e (y - x)))) =
      c.metricAt 0 (y - x) (y - x) -
        (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
          (e (y - x)) (e x) (e x) (e (y - x)) -
        (1 / 12 : ℝ) * g p
          (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            (e (x + y)) (e (y - x)) (e x) (e x))
          (e (y - x)) := by
  let u := y - x
  let A : ℝ := c.metricAt 0 u u -
    (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e x) (e x) (e u) -
    (1 / 6 : ℝ) * g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
      (e x) (e u) (e x) (e x)) (e u)
  let B : ℝ := g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
    (e u) (e u) (e x) (e x)) (e u)
  have hcongr : (fun t : ℝ ↦ c.metricAt 0 u u -
      (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
        (e u) (e (x + t • u)) (e (x + t • u)) (e u) -
      (1 / 6 : ℝ) * g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
        (e (x + t • u)) (e u) (e (x + t • u)) (e (x + t • u))) (e u)) =
      fun t : ℝ ↦ A - (1 / 6 : ℝ) * (t * B) := funext fun t ↦ by
    rw [show e (x + t • u) = e x + t • e u by simp,
      riemannTensor_line_const g p (e u) (e x) t,
      derivCurvatureTensor_line_eval g p (e u) (e x) t]
    dsimp only [A, B]
    ring
  rw [hcongr]
  have hid_int : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hid_int.mul_const B).const_mul (1 / 6 : ℝ)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, integral_id]
  have hlin : g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
      (e (x + y)) (e u) (e x) (e x)) (e u) =
      2 * g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
        (e x) (e u) (e x) (e x)) (e u) + B := by
    have hxy : x + y = (2 : ℝ) • x + u := by dsimp [u]; module
    rw [hxy]
    simp [B]
  rw [hlin]; dsimp only [A]; norm_num only; change _ = _; ring

private lemma chord_deviation_bound {η η' η'' : ℝ → F} {B : ℝ} (hB : 0 ≤ B)
    (hη_cont : ContinuousOn η (Icc (0 : ℝ) 1))
    (hη_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η (η' t) (Icc (0 : ℝ) 1) t)
    (hη'_cont : ContinuousOn η' (Icc (0 : ℝ) 1))
    (hη'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt η' (η'' t) (Icc (0 : ℝ) 1) t)
    (hη0 : η 0 = 0) (hη1 : η 1 = 0)
    (hη''_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖η'' t‖ ≤ B) :
    (∀ t ∈ Icc (0 : ℝ) 1, ‖η' t‖ ≤ B) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖η t‖ ≤ B) ∧
      (∫ s in (0 : ℝ)..1, η' s) = 0 := by
  have hint : (∫ s in (0 : ℝ)..1, η' s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hη_cont
      (fun s hs ↦ (hη_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hη'_cont.intervalIntegrable_of_Icc zero_le_one)
    rw [hη0, hη1, sub_zero] at hftc
    exact hftc
  have hdiff' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖η' t - η' s‖ ≤ B := fun t ht s hs ↦ by
    have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hη'_d hη''_b hs ht
    have hts : ‖t - s‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      exact ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
    exact hle.trans ((mul_le_mul_of_nonneg_left hts hB).trans_eq (mul_one B))
  have hη'_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖η' t‖ ≤ B := fun t ht ↦ by
    have hsub : η' t = ∫ s in (0 : ℝ)..1, (η' t - η' s) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hη'_cont.intervalIntegrable_of_Icc zero_le_one),
        intervalIntegral.integral_const, hint]
      simp
    rw [hsub]
    have hnorm : ‖∫ s in (0 : ℝ)..1, (η' t - η' s)‖ ≤ ∫ s in (0 : ℝ)..1, B :=
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one
          ((continuousOn_const.sub hη'_cont).norm.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun s hs ↦ hdiff' t ht s hs)
    simpa using hnorm
  have hη_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖η t‖ ≤ B := fun t ht ↦ by
    have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hη_d hη'_b ⟨le_rfl, zero_le_one⟩ ht
    have ht1 : ‖t - 0‖ ≤ 1 := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    rw [hη0, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left ht1 hB).trans_eq (mul_one B))
  exact ⟨hη'_b, hη_b, hint⟩

private lemma exists_metricAt_taylor_constants [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (r₁ : ℝ) (hr₁ : 0 < r₁) (hr₁_le : r₁ < c.radius) :
    ∃ M_G L_G2 L_Γ : ℝ, 0 ≤ M_G ∧ 0 ≤ L_G2 ∧ 0 ≤ L_Γ ∧
      (∀ z ∈ Metric.closedBall (0 : F) r₁, ‖c.metricAt z‖ ≤ M_G) ∧
      (∀ z ∈ Metric.closedBall (0 : F) r₁, ‖c.metricAt z - c.metricAt 0‖ ≤ L_G2 * ‖z‖ ^ 2) ∧
      (∀ z₁ ∈ Metric.closedBall (0 : F) r₁, ∀ z₂ ∈ Metric.closedBall (0 : F) r₁,
        ‖c.metricAt z₁ - c.metricAt z₂‖ ≤ L_G2 * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.closedBall (0 : F) r₁, ‖christoffelSecondKind c.metricAt z‖ ≤ L_Γ * ‖z‖) := by
  have hK : Metric.closedBall (0 : F) r₁ ⊆ Metric.ball (0 : F) c.radius :=
    Metric.closedBall_subset_ball hr₁_le
  have hG_cd : ContDiffOn ℝ ∞ c.metricAt (Metric.closedBall (0 : F) r₁) :=
    c.contDiffOn_metricAt.mono hK
  obtain ⟨M_G0, hM_G0⟩ := (isCompact_closedBall (0 : F) r₁).exists_bound_of_continuousOn
    hG_cd.continuousOn
  have hDG_cont : ContinuousOn (fderiv ℝ c.metricAt) (Metric.closedBall (0 : F) r₁) :=
    (c.contDiffOn_metricAt.fderiv_of_isOpen (m := ∞) Metric.isOpen_ball (by simp)).continuousOn.mono
      hK
  have hD2G_cont : ContinuousOn (iteratedFDeriv ℝ 2 c.metricAt) (Metric.closedBall (0 : F) r₁) :=
    (ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_metricAt Metric.isOpen_ball
      (by simp : ((2 : ℕ) : ℕ∞ω) ≤ ∞)).mono hK
  obtain ⟨L_G20, hL_G20⟩ := (isCompact_closedBall (0 : F) r₁).exists_bound_of_continuousOn hD2G_cont
  have hΓ_sm : ContDiffOn ℝ ∞ (christoffelSecondKind c.metricAt) (Metric.ball (0 : F) c.radius) :=
    contDiffOn_christoffelSecondKind Metric.isOpen_ball c.contDiffOn_metricAt (by simp)
      fun _ hz ↦ c.nondegenerate_metricAt hz
  have hDΓ_cont : ContinuousOn (fderiv ℝ (christoffelSecondKind c.metricAt))
      (Metric.closedBall (0 : F) r₁) :=
    (hΓ_sm.fderiv_of_isOpen (m := ∞) Metric.isOpen_ball (by simp)).continuousOn.mono hK
  obtain ⟨L_Γ0, hL_Γ0⟩ := (isCompact_closedBall (0 : F) r₁).exists_bound_of_continuousOn hDΓ_cont
  let M_G := max M_G0 0; let L_G2 := max L_G20 0; let L_Γ := max L_Γ0 0
  have hM_nn : 0 ≤ M_G := le_max_right _ _
  have hLG_nn : 0 ≤ L_G2 := le_max_right _ _
  have hLΓ_nn : 0 ≤ L_Γ := le_max_right _ _
  have hDG_b : ∀ z ∈ Metric.closedBall (0 : F) r₁, ‖fderiv ℝ c.metricAt z‖ ≤ L_G2 * ‖z‖ :=
    fun z hz ↦ by
      have h0 : (0 : F) ∈ Metric.closedBall (0 : F) r₁ := Metric.mem_closedBall_self hr₁.le
      have hdiff : ∀ w ∈ Metric.closedBall (0 : F) r₁,
          DifferentiableAt ℝ (fderiv ℝ c.metricAt) w := fun w hw ↦
        ((c.contDiffAt_metricAt (hK hw)).fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)
      have hbd2 : ∀ w ∈ Metric.closedBall (0 : F) r₁,
          ‖fderiv ℝ (fderiv ℝ c.metricAt) w‖ ≤ L_G2 := fun w hw ↦ by
        rw [← norm_iteratedFDeriv_one (fderiv ℝ c.metricAt), norm_iteratedFDeriv_fderiv]
        exact (hL_G20 w hw).trans (le_max_left _ _)
      have hmvt := (convex_closedBall (0 : F) r₁).norm_image_sub_le_of_norm_fderiv_le
        hdiff hbd2 h0 hz
      rw [c.fderiv_metricAt_zero, sub_zero, sub_zero] at hmvt
      exact hmvt
  have hdiff_G : ∀ z₁ ∈ Metric.closedBall (0 : F) r₁, ∀ z₂ ∈ Metric.closedBall (0 : F) r₁,
      ‖c.metricAt z₁ - c.metricAt z₂‖ ≤ L_G2 * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    let R := max ‖z₁‖ ‖z₂‖
    have hR1 : z₁ ∈ Metric.closedBall (0 : F) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _
    have hR2 : z₂ ∈ Metric.closedBall (0 : F) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _
    have hR_le : R ≤ r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂
      exact max_le hz₁ hz₂
    have hR_sub : Metric.closedBall (0 : F) R ⊆ Metric.closedBall (0 : F) r₁ :=
      Metric.closedBall_subset_closedBall hR_le
    have hd : ∀ w ∈ Metric.closedBall (0 : F) R,
        HasFDerivWithinAt c.metricAt (fderiv ℝ c.metricAt w) (Metric.closedBall (0 : F) R) w :=
      fun w hw ↦ ((c.contDiffAt_metricAt (hK (hR_sub hw))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hle := (convex_closedBall (0 : F) R).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (fun w hw ↦ (hDG_b w (hR_sub hw)).trans (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hLG_nn)) hR2 hR1
    simpa [R, mul_assoc] using hle
  refine ⟨M_G, L_G2, L_Γ, hM_nn, hLG_nn, hLΓ_nn, fun z hz ↦ (hM_G0 z hz).trans (le_max_left _ _),
    fun z hz ↦ ?_, hdiff_G, fun z hz ↦ ?_⟩
  · have h0 : (0 : F) ∈ Metric.closedBall (0 : F) r₁ := Metric.mem_closedBall_self hr₁.le
    have hm := hdiff_G z hz 0 h0
    simpa [norm_nonneg, max_eq_left (norm_nonneg z), sq, mul_assoc] using hm
  · have h0 : (0 : F) ∈ Metric.closedBall (0 : F) r₁ := Metric.mem_closedBall_self hr₁.le
    have hd : ∀ w ∈ Metric.closedBall (0 : F) r₁,
        HasFDerivWithinAt (christoffelSecondKind c.metricAt)
          (fderiv ℝ (christoffelSecondKind c.metricAt) w) (Metric.closedBall (0 : F) r₁) w :=
      fun w hw ↦ ((hΓ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds (hK hw))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hmvt := (convex_closedBall (0 : F) r₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (C := L_Γ) hd (fun w hw ↦ (hL_Γ0 w hw).trans (le_max_left L_Γ0 0)) h0 hz
    simpa [c.christoffelSecondKind_zero] using hmvt

private lemma exists_coordExpLog_lipschitz [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) :
    ∃ r_log r_exp L_log L_exp : ℝ, 0 < r_log ∧ 0 < r_exp ∧ 0 ≤ L_log ∧ 0 ≤ L_exp ∧
      (∀ x y : F, ‖x‖ ≤ r_log → ‖y‖ ≤ r_log →
        ‖coordLog c x y‖ ≤ L_log * ‖y - x‖) ∧
      (∀ x v : F, ‖x‖ ≤ r_exp → ‖v‖ ≤ r_exp →
        ∃ hx : x ∈ Metric.ball (0 : F) c.radius,
          ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
            ((NormedSpace.fromTangentSpace x).symm v)) ∈
            c.pullbackMetric.expDomain ⟨x, hx⟩ ∧
          ‖coordExp c x v‖ ≤ L_exp * ‖v‖ + ‖x‖ ∧
          ContDiffAt ℝ ∞ (fun w : F ↦ coordExp c x w) v ∧
          ‖fderiv ℝ (fun w : F ↦ coordExp c x w) v‖ ≤ L_exp) := by
  obtain ⟨S, T, hS_open, hT_open, hS0, hT0, hS_ball, hS_dom, hS_cd, hT_cd, _, _,
    hlog_self, _⟩ := c.exists_coordExpLog_nbhd
  obtain ⟨δ_T, hδT_pos, hδT⟩ := Metric.isOpen_iff.mp hT_open ((0 : F), (0 : F)) hT0
  obtain ⟨δ_S, hδS_pos, hδS⟩ := Metric.isOpen_iff.mp hS_open ((0 : F), (0 : F)) hS0
  let r_exp : ℝ := δ_S / 2
  let r_log : ℝ := min (δ_T / 2) r_exp
  have hrexp_pos : 0 < r_exp := half_pos hδS_pos
  have hrlog_pos : 0 < r_log := lt_min (half_pos hδT_pos) hrexp_pos
  have hKT : Metric.closedBall ((0 : F), (0 : F)) r_log ⊆ T := fun q hq ↦ hδT <| by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_zero_right] at hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨hq.1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδT_pos)),
      hq.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδT_pos))⟩
  have hKS : Metric.closedBall ((0 : F), (0 : F)) r_exp ⊆ S := fun q hq ↦ hδS <| by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_zero_right] at hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨hq.1.trans_lt (half_lt_self hδS_pos), hq.2.trans_lt (half_lt_self hδS_pos)⟩
  have hDT_cont : ContinuousOn (fderiv ℝ fun q : F × F ↦ coordLog c q.1 q.2)
      (Metric.closedBall ((0 : F), (0 : F)) r_log) :=
    (hT_cd.fderiv_of_isOpen (m := ∞) hT_open (by simp)).continuousOn.mono hKT
  let exp₂ : F × F → F := fun q ↦ coordExp c q.1 q.2
  have hexp₂_cd : ContDiffOn ℝ ∞ exp₂ S := contDiff_snd.comp_contDiffOn hS_cd
  have hDS_cont : ContinuousOn (fderiv ℝ exp₂) (Metric.closedBall ((0 : F), (0 : F)) r_exp) :=
    (hexp₂_cd.fderiv_of_isOpen (m := ∞) hS_open (by simp)).continuousOn.mono hKS
  obtain ⟨L_log0, hL_log0⟩ :=
    (isCompact_closedBall ((0 : F), (0 : F)) r_log).exists_bound_of_continuousOn hDT_cont
  obtain ⟨L_exp0, hL_exp0⟩ :=
    (isCompact_closedBall ((0 : F), (0 : F)) r_exp).exists_bound_of_continuousOn hDS_cont
  let L_log := max L_log0 0
  let L_exp := max L_exp0 0
  refine ⟨r_log, r_exp, L_log, L_exp, hrlog_pos, hrexp_pos, le_max_right _ _, le_max_right _ _,
    fun x y hx hy ↦ ?_, fun x v hx hv ↦ ?_⟩
  · have hmemT (a b : F) (ha : ‖a‖ ≤ r_log) (hb : ‖b‖ ≤ r_log) :
        ((a, b) : F × F) ∈ Metric.closedBall ((0 : F), (0 : F)) r_log := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_zero_right]
      exact ⟨ha, hb⟩
    have hd : ∀ q ∈ Metric.closedBall ((0 : F), (0 : F)) r_log,
        HasFDerivWithinAt (fun p : F × F ↦ coordLog c p.1 p.2)
          (fderiv ℝ (fun p : F × F ↦ coordLog c p.1 p.2) q)
          (Metric.closedBall ((0 : F), (0 : F)) r_log) q := fun q hq ↦
      ((hT_cd.contDiffAt (hT_open.mem_nhds (hKT hq))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hmvt :=
      (convex_closedBall ((0 : F), (0 : F)) r_log).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (C := L_log) hd (fun q hq ↦ (hL_log0 q hq).trans (le_max_left L_log0 0))
        (hmemT x x hx hx) (hmemT x y hx hy)
    have hxx_S : (x, (0 : F)) ∈ S := hKS <| by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_zero_right,
        norm_zero]
      exact ⟨hx.trans (min_le_right _ _), hrexp_pos.le⟩
    rw [hlog_self x hxx_S, sub_zero, show (x, y) - (x, x) = ((0 : F), y - x) by ext <;> simp,
      Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hmvt
    exact hmvt
  · have hmemS (a b : F) (ha : ‖a‖ ≤ r_exp) (hb : ‖b‖ ≤ r_exp) :
        ((a, b) : F × F) ∈ Metric.closedBall ((0 : F), (0 : F)) r_exp := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, dist_zero_right]
      exact ⟨ha, hb⟩
    have hxv_mem := hmemS x v hx hv
    have hxv_S : (x, v) ∈ S := hKS hxv_mem
    have hx_ball : x ∈ Metric.ball (0 : F) c.radius := hS_ball x v hxv_S
    have hexp_at : ContDiffAt ℝ ∞ exp₂ (x, v) := hexp₂_cd.contDiffAt (hS_open.mem_nhds hxv_S)
    have hslice_cd : ContDiffAt ℝ ∞ (fun w : F ↦ coordExp c x w) v :=
      hexp_at.comp v (contDiffAt_const.prodMk contDiffAt_id)
    have hinr_norm : ‖ContinuousLinearMap.inr ℝ F F‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simp [Prod.norm_def]
    have hfd_eq : fderiv ℝ (fun w : F ↦ coordExp c x w) v =
        (fderiv ℝ exp₂ (x, v)).comp (ContinuousLinearMap.inr ℝ F F) := by
      have hcomp := (hexp_at.differentiableAt (by simp)).hasFDerivAt.comp v
        ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
      have hinr_eq : ((0 : F →L[ℝ] F).prod (ContinuousLinearMap.id ℝ F)) =
          ContinuousLinearMap.inr ℝ F F := by ext <;> simp
      rw [hinr_eq] at hcomp
      exact hcomp.fderiv
    have hfd_norm : ‖fderiv ℝ (fun w : F ↦ coordExp c x w) v‖ ≤ L_exp := by
      rw [hfd_eq]
      calc ‖(fderiv ℝ exp₂ (x, v)).comp (ContinuousLinearMap.inr ℝ F F)‖
          ≤ ‖fderiv ℝ exp₂ (x, v)‖ * ‖ContinuousLinearMap.inr ℝ F F‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L_exp * 1 := mul_le_mul ((hL_exp0 (x, v) hxv_mem).trans (le_max_left _ _))
            hinr_norm (norm_nonneg _) (le_max_right _ _)
        _ = L_exp := mul_one _
    have hdS : ∀ q ∈ Metric.closedBall ((0 : F), (0 : F)) r_exp,
        HasFDerivWithinAt exp₂ (fderiv ℝ exp₂ q) (Metric.closedBall ((0 : F), (0 : F)) r_exp) q :=
      fun q hq ↦ ((hexp₂_cd.contDiffAt (hS_open.mem_nhds (hKS hq))).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hmvt :=
      (convex_closedBall ((0 : F), (0 : F)) r_exp).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (C := L_exp) hdS (fun q hq ↦ (hL_exp0 q hq).trans (le_max_left L_exp0 0))
        (hmemS x 0 hx (by simpa using hrexp_pos.le)) hxv_mem
    have hexp_diff : ‖coordExp c x v - x‖ ≤ L_exp * ‖v‖ := by
      simpa [exp₂, c.coordExp_zero_vel x, Prod.norm_def] using hmvt
    have hexp_norm : ‖coordExp c x v‖ ≤ L_exp * ‖v‖ + ‖x‖ := by
      calc ‖coordExp c x v‖ = ‖(coordExp c x v - x) + x‖ := by congr 1; abel
        _ ≤ ‖coordExp c x v - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ L_exp * ‖v‖ + ‖x‖ := by gcongr
    exact ⟨hx_ball, hS_dom x hx_ball v hxv_S, hexp_norm, hslice_cd, hfd_norm⟩

private lemma extChartAt_ballOpens_eq_wt (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) x = extChartAt 𝓘(ℝ, F) c.zeroPt := by
  simp [extChartAt, Opens.chartAt_eq]

private lemma extChartAt_ballOpens_apply_wt (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) c.zeroPt x = (x : F) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma curveVelocityWithin_ballOpens_coe_wt (c : NormalChart g p e)
    {γ_B : ℝ → c.ballOpens} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ_B s t) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (γ_B t) (curveVelocityWithin 𝓘(ℝ, F) γ_B s t) =
      (NormedSpace.fromTangentSpace (γ_B t : F)).symm (derivWithin (Subtype.val ∘ γ_B) s t) := by
  have hmap := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hs hγ
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    curveVelocityWithin_eq_derivWithin] at hmap
  exact hmap.symm

private lemma coordGeodesic_energy_and_ode
    (c : NormalChart g p e) {x v : F} (hx : x ∈ Metric.ball (0 : F) c.radius)
    (hv : ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
      ((NormedSpace.fromTangentSpace x).symm v)) ∈ c.pullbackMetric.expDomain ⟨x, hx⟩) :
    let γ : ℝ → F := fun t ↦ coordExp c x (t • v)
    (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : F) c.radius) ∧
      ContDiffOn ℝ 2 γ (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        c.metricAt (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t) (derivWithin γ (Icc (0 : ℝ) 1) t) =
          c.metricAt x v v) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (derivWithin γ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t +
          christoffelSecondKind c.metricAt (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t)
            (derivWithin γ (Icc (0 : ℝ) 1) t) = 0) := by
  intro γ
  let x₀ : c.ballOpens := ⟨x, hx⟩
  let v₀ : TangentSpace 𝓘(ℝ, F) x₀ :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀).symm ((NormedSpace.fromTangentSpace x).symm v)
  let γ_B : ℝ → c.ballOpens := c.pullbackMetric.maximalPseudoGeodesic x₀ v₀
  have h1 := c.pullbackMetric.mem_expDomain_iff.mp hv
  have h0 : (0 : ℝ) ∈ c.pullbackMetric.pseudoGeodesicInterval x₀ v₀ :=
    c.pullbackMetric.zero_mem_pseudoGeodesicInterval
  have hsub : Icc (0 : ℝ) 1 ⊆ c.pullbackMetric.pseudoGeodesicInterval x₀ v₀ :=
    (c.pullbackMetric.ordConnected_pseudoGeodesicInterval x₀ v₀).out h0 h1
  have hfrom := (c.pullbackMetric.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic x₀ v₀).mono
    (uniqueDiffOn_Icc zero_lt_one) hsub ⟨le_rfl, zero_le_one⟩
  have hgeo_B := hfrom.isPseudoGeodesicCurveOn
  have hB_cd : ContDiffOn ℝ 2 (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_subtype_val (n := 2)).comp_contMDiffOn
      hgeo_B.contMDiffOn)
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, (γ_B t : F) = γ t := fun t _ ↦ by
    dsimp only [γ_B, x₀, v₀, γ]
    rw [c.coordExp_apply_of_mem hx, map_smul, map_smul, c.pullbackMetric.exp_smul]
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : F) c.radius := fun t ht ↦
    hval t ht ▸ (γ_B t).2
  have hγ_cd : ContDiffOn ℝ 2 γ (Icc (0 : ℝ) 1) := hB_cd.congr fun t ht ↦ (hval t ht).symm
  have hdw_eq : EqOn (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1))
      (derivWithin γ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := fun r hr ↦
    derivWithin_congr hval (hval r hr)
  have henergy : ∀ t ∈ Icc (0 : ℝ) 1,
      c.metricAt (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t) (derivWithin γ (Icc (0 : ℝ) 1) t) =
        c.metricAt x v v := fun t ht ↦ by
    have hconst := hfrom.apply_curveVelocityWithin_eq_initial isPreconnected_Icc ht
    rw [← c.metricAt_eq_pullbackMetric hx v v] at hconst
    have hv_eq := c.curveVelocityWithin_ballOpens_coe_wt
      ((uniqueDiffOn_Icc zero_lt_one) t ht) (hgeo_B.mdifferentiableOn t ht)
    have hv_symm : curveVelocityWithin 𝓘(ℝ, F) γ_B (Icc (0 : ℝ) 1) t =
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (γ_B t)).symm
          ((NormedSpace.fromTangentSpace (γ_B t : F)).symm
            (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) t)) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (γ_B t)).injective (by
        rw [hv_eq, ContinuousLinearEquiv.apply_symm_apply])
    have hpb := c.metricAt_eq_pullbackMetric (γ_B t).2
      (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) t)
      (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) t)
    rw [Subtype.eta (γ_B t) (γ_B t).2, ← hv_symm] at hpb
    rw [← hconst, ← hpb, hval t ht, hdw_eq ht]
  have hode : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin γ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t +
        christoffelSecondKind c.metricAt (γ t) (derivWithin γ (Icc (0 : ℝ) 1) t)
          (derivWithin γ (Icc (0 : ℝ) 1) t) = 0 := fun t ht ↦ by
    have heq := ((isPseudoGeodesicCurveOn_iff_chart (uniqueDiffOn_Icc zero_lt_one)).mp
      hgeo_B).2 t ht
    have hchart : extChartAt 𝓘(ℝ, F) (γ_B t) ∘ γ_B = Subtype.val ∘ γ_B := funext fun r ↦ by
      rw [Function.comp_apply, c.extChartAt_ballOpens_eq_wt, c.extChartAt_ballOpens_apply_wt]; rfl
    have hcr := c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
      |>.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ F)
        (x₀ := γ_B t) (y := γ_B t) (mem_extChartAt_source _)
        (by rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _)
        (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) t)
        (derivWithin (Subtype.val ∘ γ_B) (Icc (0 : ℝ) 1) t)
    have hcm := c.chartMetric_ballOpens_eq (γ_B t)
    have hpt : (extChartAt 𝓘(ℝ, F) (γ_B t)) (γ_B t) = (γ_B t : F) := by
      rw [c.extChartAt_ballOpens_eq_wt, c.extChartAt_ballOpens_apply_wt]
    rw [hchart] at heq
    rw [hcr, hpt, christoffelSecondKind_def, hcm.self_of_nhds, hcm.fderiv_eq,
      ← christoffelSecondKind_def] at heq
    rw [derivWithin_congr hdw_eq (hdw_eq ht), hdw_eq ht, hval t ht] at heq
    exact heq
  exact ⟨hγ_ball, hγ_cd, henergy, hode⟩

/-- **Order-5 Taylor expansion of Synge's coordinate world function.** On a sufficiently small ball
`Metric.ball 0 r` (`r > 0`) in a normal coordinate chart `c`, `coordWorldSq c x y` satisfies the
uniform `O((‖x‖ + ‖y‖) ^ 6)` error bound against
`G_0(y - x, y - x) - (1/3) Rm_0(y - x, x, x, y - x) -`
`(1/12) g_p((∇_{x + y} R)_p(y - x, x) x, y - x)`. -/
theorem coordWorldSq_taylor_bound [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    ∃ r > 0, ∃ C > 0, ∀ x y : F, ‖x‖ < r → ‖y‖ < r →
      |coordWorldSq c x y -
        (c.metricAt 0 (y - x) (y - x) -
          (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
            (e (y - x)) (e x) (e x) (e (y - x)) -
          (1 / 12 : ℝ) * g p
            (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
              (e (x + y)) (e (y - x)) (e x) (e x))
            (e (y - x)))| ≤ C * (‖x‖ + ‖y‖) ^ 6 := by
  obtain ⟨r_log, r_exp, L_log, L_exp, hrlog_pos, hrexp_pos, hLlog_nn, hLexp_nn,
    hlog_lip, hexp_prop⟩ := c.exists_coordExpLog_lipschitz
  obtain ⟨S, T, _, hT_open, _, hT0, _, _, _, _, _, hexp_log, _, _⟩ := c.exists_coordExpLog_nbhd
  obtain ⟨δ_T, hδT_pos, hδT⟩ := Metric.isOpen_iff.mp hT_open ((0 : F), (0 : F)) hT0
  obtain ⟨r₀, hr₀_mem, C₄, hC₄_pos, hcubic⟩ := c.exists_cubic_taylor_bound
  let r₁ : ℝ := min (c.radius / 2) r₀
  have hr₁_pos : 0 < r₁ := lt_min (half_pos c.radius_pos) hr₀_mem.1
  have hr₁_lt : r₁ < c.radius := (min_le_left _ _).trans_lt (half_lt_self c.radius_pos)
  obtain ⟨M_G, L_G2, L_Γ, hMG_nn, hLG2_nn, hLΓ_nn, hMG_b, hG_quad, hG_lip, hΓ_b⟩ :=
    c.exists_metricAt_taylor_constants r₁ hr₁_pos hr₁_lt
  let K_γ : ℝ := L_exp * L_log + 1
  let K_v : ℝ := L_exp * L_log
  let K_B : ℝ := L_Γ * K_γ * K_v ^ 2
  have hKγ_pos : 0 < K_γ := by dsimp [K_γ]; positivity
  have hKv_nn : 0 ≤ K_v := by dsimp [K_v]; positivity
  have hKB_nn : 0 ≤ K_B := by dsimp [K_B]; positivity
  let r : ℝ := min r_log (min (r_exp / (2 * L_log + 1)) (min (δ_T / 2) (r₁ / (2 * K_γ))))
  have hr_pos : 0 < r :=
    lt_min hrlog_pos (lt_min (div_pos hrexp_pos (by positivity))
      (lt_min (half_pos hδT_pos) (div_pos hr₁_pos (by positivity))))
  let C : ℝ := max (2 * L_G2 * K_γ ^ 2 * K_B + M_G * K_B ^ 2 + L_G2 * K_γ * K_B + C₄) 1
  refine ⟨r, hr_pos, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y hx hy ↦ ?_⟩
  let C_x : ℝ := ‖x‖ + ‖y‖
  have hCx_nn : 0 ≤ C_x := add_nonneg (norm_nonneg x) (norm_nonneg y)
  have hCx_lt : C_x < 2 * r := by dsimp [C_x]; linarith
  have hx_rlog : ‖x‖ ≤ r_log := hx.le.trans (min_le_left _ _)
  have hy_rlog : ‖y‖ ≤ r_log := hy.le.trans (min_le_left _ _)
  have hr_rexp : r ≤ r_exp := by
    have h1 : r ≤ r_exp / (2 * L_log + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r_exp / (2 * L_log + 1) ≤ r_exp := div_le_self hrexp_pos.le (by linarith)
    exact h1.trans h2
  have hx_rexp : ‖x‖ ≤ r_exp := hx.le.trans hr_rexp
  let u : F := y - x
  have hu_le : ‖u‖ ≤ C_x := by
    dsimp [u, C_x]; exact (norm_sub_le y x).trans (by linarith [norm_nonneg x, norm_nonneg y])
  let v : F := coordLog c x y
  have hv_le_Cx : ‖v‖ ≤ L_log * C_x := (hlog_lip x y hx_rlog hy_rlog).trans
    (mul_le_mul_of_nonneg_left hu_le hLlog_nn)
  have hv_rexp : ‖v‖ ≤ r_exp := by
    have h1 : r ≤ r_exp / (2 * L_log + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 2 * r * (2 * L_log + 1) / 2 ≤ r_exp := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L_log + 1)] at h1; linarith
    calc ‖v‖ ≤ L_log * C_x := hv_le_Cx
      _ ≤ L_log * (2 * r) := mul_le_mul_of_nonneg_left hCx_lt.le hLlog_nn
      _ ≤ (2 * L_log + 1) * r := by nlinarith [hr_pos]
      _ ≤ r_exp := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L_log + 1)] at h1; linarith
  have hxy_T : (x, y) ∈ T := hδT <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    have hr_T : r ≤ δ_T / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hx.trans_le (hr_T.trans_lt (half_lt_self hδT_pos)).le,
      hy.trans_le (hr_T.trans_lt (half_lt_self hδT_pos)).le⟩
  obtain ⟨hx_ball, hv_dom, -, -, -⟩ := hexp_prop x v hx_rexp hv_rexp
  obtain ⟨hγ_ball, hγ_cd, henergy, hode⟩ := c.coordGeodesic_energy_and_ode hx_ball hv_dom
  let γ : ℝ → F := fun t ↦ coordExp c x (t • v)
  let γ' : ℝ → F := derivWithin γ (Icc (0 : ℝ) 1)
  let γ'' : ℝ → F := derivWithin γ' (Icc (0 : ℝ) 1)
  let ℓ : ℝ → F := fun t ↦ x + t • u
  let η : ℝ → F := fun t ↦ γ t - ℓ t
  let η' : ℝ → F := fun t ↦ γ' t - u
  let η'' : ℝ → F := γ''
  have htv_rexp : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • v‖ ≤ r_exp := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv_rexp
  have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ K_γ * C_x := fun t ht ↦ by
    obtain ⟨_, _, hexp_b, _, _⟩ := hexp_prop x (t • v) hx_rexp (htv_rexp t ht)
    have htv_le : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    have hx_Cx : ‖x‖ ≤ C_x := le_add_of_nonneg_right (norm_nonneg y)
    calc ‖γ t‖ ≤ L_exp * ‖t • v‖ + ‖x‖ := hexp_b
      _ ≤ L_exp * ‖v‖ + ‖x‖ := by gcongr
      _ ≤ L_exp * (L_log * C_x) + C_x :=
          add_le_add (mul_le_mul_of_nonneg_left hv_le_Cx hLexp_nn) hx_Cx
      _ = K_γ * C_x := by dsimp [K_γ]; ring
  have hγ'_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ K_v * C_x := fun t ht ↦ by
    obtain ⟨_, _, _, hcd_at, hfd_b⟩ := hexp_prop x (t • v) hx_rexp (htv_rexp t ht)
    have hcurve : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hcomp : HasDerivAt γ (fderiv ℝ (fun w : F ↦ coordExp c x w) (t • v) v) t :=
      (hcd_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hcurve
    have hdw : γ' t = fderiv ℝ (fun w : F ↦ coordExp c x w) (t • v) v :=
      (hcomp.hasDerivWithinAt).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
    rw [hdw]
    calc ‖fderiv ℝ (fun w : F ↦ coordExp c x w) (t • v) v‖
        ≤ ‖fderiv ℝ (fun w : F ↦ coordExp c x w) (t • v)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L_exp * (L_log * C_x) := mul_le_mul hfd_b hv_le_Cx (norm_nonneg v) hLexp_nn
      _ = K_v * C_x := by dsimp [K_v]; ring
  have hγ_r1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : F) r₁ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hr_r1 : r ≤ r₁ / (2 * K_γ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖γ t‖ ≤ K_γ * C_x := hγ_norm t ht
      _ ≤ K_γ * (2 * r) := mul_le_mul_of_nonneg_left hCx_lt.le hKγ_pos.le
      _ ≤ K_γ * (2 * (r₁ / (2 * K_γ))) := by gcongr
      _ = r₁ := by field_simp [hKγ_pos.ne']
  have hℓ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖ℓ t‖ ≤ C_x := fun t ht ↦ by
    have hℓ_eq : ℓ t = (1 - t) • x + t • y := by dsimp [ℓ, u]; module
    rw [hℓ_eq]
    calc ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ 1 * ‖x‖ + 1 * ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg x))
            (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y))
      _ = C_x := by simp [C_x]
  have hℓ_r1 : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ Metric.closedBall (0 : F) r₁ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hr_r1 : r ≤ r₁ / (2 * K_γ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : 1 ≤ K_γ := by dsimp [K_γ]; linarith [mul_nonneg hLexp_nn hLlog_nn]
    calc ‖ℓ t‖ ≤ C_x := hℓ_norm t ht
      _ ≤ K_γ * C_x := le_mul_of_one_le_left hCx_nn h1
      _ ≤ r₁ := by
          calc K_γ * C_x ≤ K_γ * (2 * r) := mul_le_mul_of_nonneg_left hCx_lt.le hKγ_pos.le
            _ ≤ K_γ * (2 * (r₁ / (2 * K_γ))) := by gcongr
            _ = r₁ := by field_simp [hKγ_pos.ne']
  have hℓ_r0 : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ Metric.ball (0 : F) r₀ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hℓ_lt : ‖ℓ t‖ < 2 * r := (hℓ_norm t ht).trans_lt hCx_lt
    have hr_r1 : r ≤ r₁ / (2 * K_γ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : 1 ≤ K_γ := by dsimp [K_γ]; linarith [mul_nonneg hLexp_nn hLlog_nn]
    have hr2 : 2 * r ≤ r₁ := by
      calc 2 * r ≤ 2 * (r₁ / (2 * K_γ)) := by gcongr
        _ = r₁ / K_γ := by field_simp [hKγ_pos.ne']
        _ ≤ r₁ := div_le_self hr₁_pos.le h1
    have hr1_r0 : r₁ ≤ r₀ := min_le_right _ _
    linarith
  have hγ'_cd : ContDiffOn ℝ 1 γ' (Icc (0 : ℝ) 1) :=
    hγ_cd.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by norm_num)
  have hℓ_d : ∀ t : ℝ, HasDerivAt ℓ u t := fun t ↦ by
    simpa [ℓ] using (((hasDerivAt_id t).smul_const u).const_add x)
  let B : ℝ := K_B * C_x ^ 3
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hη''_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖η'' t‖ ≤ B := fun t ht ↦ by
    have h1 : η'' t = -christoffelSecondKind c.metricAt (γ t) (γ' t) (γ' t) := by
      dsimp [η'', γ'', γ']; rw [eq_neg_iff_add_eq_zero]; exact hode t ht
    rw [h1, norm_neg]
    calc ‖christoffelSecondKind c.metricAt (γ t) (γ' t) (γ' t)‖
        ≤ ‖christoffelSecondKind c.metricAt (γ t)‖ * ‖γ' t‖ * ‖γ' t‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (L_Γ * ‖γ t‖) * ‖γ' t‖ ^ 2 := by
          rw [sq, ← mul_assoc]; gcongr; exact hΓ_b (γ t) (hγ_r1 t ht)
      _ ≤ (L_Γ * (K_γ * C_x)) * (K_v * C_x) ^ 2 := by
          gcongr
          · exact hγ_norm t ht
          · exact hγ'_norm t ht
      _ = B := by dsimp [B, K_B]; ring
  obtain ⟨hη'_b, hη_b, hη'_int⟩ := chord_deviation_bound hB_nn
    (hγ_cd.continuousOn.sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ (hγ_cd.differentiableOn (by simp) t ht).hasDerivWithinAt.sub
      (hℓ_d t).hasDerivWithinAt)
    (hγ'_cd.continuousOn.sub continuousOn_const)
    (fun t ht ↦ (hγ'_cd.differentiableOn (by simp) t ht).hasDerivWithinAt.sub_const u)
    (by simp [ℓ, zero_smul, c.coordExp_zero_vel])
    (by simp [ℓ, v, one_smul, hexp_log x y hxy_T, u])
    hη''_b
  let f_exact : ℝ → ℝ := fun t ↦ c.metricAt (γ t) (γ' t) (γ' t)
  let f_lin : ℝ → ℝ := fun t ↦ 2 * c.metricAt 0 u (η' t)
  let f_poly : ℝ → ℝ := fun t ↦
    c.metricAt 0 u u -
      (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
        (e u) (e (ℓ t)) (e (ℓ t)) (e u) -
      (1 / 6 : ℝ) * g p
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
          (e (ℓ t)) (e u) (e (ℓ t)) (e (ℓ t))) (e u)
  have hf_exact_int : (∫ t in (0 : ℝ)..1, f_exact t) = coordWorldSq c x y := by
    have hcongr : EqOn f_exact (fun _ ↦ coordWorldSq c x y) (Icc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp [f_exact]; rw [henergy t ht, coordWorldSq_apply]
    rw [intervalIntegral.integral_congr (by simpa only [Set.uIcc_of_le zero_le_one] using hcongr)]
    simp
  have hf_lin_int : (∫ t in (0 : ℝ)..1, f_lin t) = 0 := by
    let L : F →L[ℝ] ℝ := (2 : ℝ) • c.metricAt 0 u
    have hL_eq : f_lin = fun t ↦ L (η' t) := funext fun t ↦ by simp [L, f_lin]
    have hint : IntervalIntegrable η' volume 0 1 :=
      (hγ'_cd.continuousOn.sub continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    rw [hL_eq, L.intervalIntegral_comp_comm hint, hη'_int, map_zero]
  have hf_poly_int : (∫ t in (0 : ℝ)..1, f_poly t) =
      c.metricAt 0 (y - x) (y - x) -
        (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
          (e (y - x)) (e x) (e x) (e (y - x)) -
        (1 / 12 : ℝ) * g p
          (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            (e (x + y)) (e (y - x)) (e x) (e x))
          (e (y - x)) :=
    c.integral_cubic_poly_eq x y
  have hf_exact_i : IntervalIntegrable f_exact volume 0 1 := by
    have hcongr : EqOn f_exact (fun _ ↦ coordWorldSq c x y) (uIcc (0 : ℝ) 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      dsimp [f_exact]; rw [henergy t ht, coordWorldSq_apply]
    exact intervalIntegrable_const.congr fun t ht ↦ (hcongr (Set.uIoc_subset_uIcc ht)).symm
  have hf_lin_i : IntervalIntegrable f_lin volume 0 1 :=
    (continuousOn_const.mul (continuousOn_const.clm_apply
      (hγ'_cd.continuousOn.sub continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
  have hf_poly_cont : ContinuousOn f_poly (Icc (0 : ℝ) 1) := by
    have hf_poly_eq : f_poly = fun t : ℝ ↦
        (c.metricAt 0 u u -
          (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e x) (e x) (e u) -
          (1 / 6 : ℝ) * g p (g.leviCivitaConnection.derivCurvatureTensor
            g.leviCivitaConnection p (e x) (e u) (e x) (e x)) (e u)) -
        (1 / 6 : ℝ) * (t * g p (g.leviCivitaConnection.derivCurvatureTensor
          g.leviCivitaConnection p (e u) (e u) (e x) (e x)) (e u)) := funext fun t ↦ by
      dsimp [f_poly, ℓ]
      rw [show e (x + t • u) = e x + t • e u by simp,
        riemannTensor_line_const g p (e u) (e x) t,
        derivCurvatureTensor_line_eval g p (e u) (e x) t]
      ring
    rw [hf_poly_eq]
    exact (Continuous.continuousOn (by fun_prop))
  have hf_poly_i : IntervalIntegrable f_poly volume 0 1 :=
    hf_poly_cont.intervalIntegrable_of_Icc zero_le_one
  have hdiff_eq : coordWorldSq c x y -
      (c.metricAt 0 (y - x) (y - x) -
        (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p
          (e (y - x)) (e x) (e x) (e (y - x)) -
        (1 / 12 : ℝ) * g p
          (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            (e (x + y)) (e (y - x)) (e x) (e x))
          (e (y - x))) =
      ∫ t in (0 : ℝ)..1, (f_exact t - f_lin t - f_poly t) := by
    rw [intervalIntegral.integral_sub (hf_exact_i.sub hf_lin_i) hf_poly_i,
      intervalIntegral.integral_sub hf_exact_i hf_lin_i,
      hf_exact_int, hf_lin_int, hf_poly_int, sub_zero]
  have hpt_b : ∀ t ∈ Icc (0 : ℝ) 1, ‖f_exact t - f_lin t - f_poly t‖ ≤ C * C_x ^ 6 := fun t ht ↦ by
    have hsymm := c.isSymm_metricAt (hγ_ball t ht)
    have hγ'_eq : γ' t = u + η' t := by dsimp [η']; abel
    have hsymm_u : c.metricAt (γ t) (η' t) u = c.metricAt (γ t) u (η' t) := hsymm.eq (η' t) u
    have hsplit : f_exact t - f_lin t - f_poly t =
        2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t) +
        c.metricAt (γ t) (η' t) (η' t) +
        (c.metricAt (γ t) u u - c.metricAt (ℓ t) u u) +
        (c.metricAt (ℓ t) u u - f_poly t) := by
      dsimp [f_exact, f_lin]
      rw [hγ'_eq]
      simp only [map_add, add_apply, sub_apply, hsymm_u]
      ring
    have ht1 : |2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t)| ≤
        2 * L_G2 * K_γ ^ 2 * K_B * C_x ^ 6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.norm_eq_abs]
      calc 2 * ‖(c.metricAt (γ t) - c.metricAt 0) u (η' t)‖
          ≤ 2 * (‖c.metricAt (γ t) - c.metricAt 0‖ * ‖u‖ * ‖η' t‖) := by
            gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ 2 * ((L_G2 * ‖γ t‖ ^ 2) * C_x * B) := by
            gcongr
            · exact hG_quad (γ t) (hγ_r1 t ht)
            · exact hη'_b t ht
        _ ≤ 2 * ((L_G2 * (K_γ * C_x) ^ 2) * C_x * B) := by
            gcongr; exact hγ_norm t ht
        _ = 2 * L_G2 * K_γ ^ 2 * K_B * C_x ^ 6 := by dsimp [B]; ring
    have ht2 : |c.metricAt (γ t) (η' t) (η' t)| ≤ M_G * K_B ^ 2 * C_x ^ 6 := by
      rw [← Real.norm_eq_abs]
      calc ‖c.metricAt (γ t) (η' t) (η' t)‖
          ≤ ‖c.metricAt (γ t)‖ * ‖η' t‖ * ‖η' t‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ M_G * B * B := by
            gcongr
            · exact hMG_b (γ t) (hγ_r1 t ht)
            · exact hη'_b t ht
            · exact hη'_b t ht
        _ = M_G * K_B ^ 2 * C_x ^ 6 := by dsimp [B]; ring
    have ht3 : |c.metricAt (γ t) u u - c.metricAt (ℓ t) u u| ≤ L_G2 * K_γ * K_B * C_x ^ 6 := by
      rw [← Real.norm_eq_abs]
      change ‖(c.metricAt (γ t) - c.metricAt (ℓ t)) u u‖ ≤ _
      have hmax_le : max ‖γ t‖ ‖ℓ t‖ ≤ K_γ * C_x := by
        have h1 : 1 ≤ K_γ := by dsimp [K_γ]; linarith [mul_nonneg hLexp_nn hLlog_nn]
        exact max_le (hγ_norm t ht) ((hℓ_norm t ht).trans (le_mul_of_one_le_left hCx_nn h1))
      calc ‖(c.metricAt (γ t) - c.metricAt (ℓ t)) u u‖
          ≤ ‖c.metricAt (γ t) - c.metricAt (ℓ t)‖ * ‖u‖ * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (L_G2 * max ‖γ t‖ ‖ℓ t‖ * ‖γ t - ℓ t‖) * C_x * C_x := by
            gcongr; exact hG_lip (γ t) (hγ_r1 t ht) (ℓ t) (hℓ_r1 t ht)
        _ ≤ (L_G2 * (K_γ * C_x) * B) * C_x * C_x := by
            gcongr; exact hη_b t ht
        _ = L_G2 * K_γ * K_B * C_x ^ 6 := by dsimp [B]; ring
    have ht4 : |c.metricAt (ℓ t) u u - f_poly t| ≤ C₄ * C_x ^ 6 := by
      calc |c.metricAt (ℓ t) u u - f_poly t|
          ≤ C₄ * ‖ℓ t‖ ^ 4 * ‖u‖ * ‖u‖ := hcubic (ℓ t) (hℓ_r0 t ht) u u
        _ ≤ C₄ * C_x ^ 4 * C_x * C_x := by gcongr; exact hℓ_norm t ht
        _ = C₄ * C_x ^ 6 := by ring
    rw [hsplit, Real.norm_eq_abs]
    calc |2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t) +
            c.metricAt (γ t) (η' t) (η' t) +
            (c.metricAt (γ t) u u - c.metricAt (ℓ t) u u) +
            (c.metricAt (ℓ t) u u - f_poly t)|
        ≤ |2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t)| +
            |c.metricAt (γ t) (η' t) (η' t)| +
            |c.metricAt (γ t) u u - c.metricAt (ℓ t) u u| +
            |c.metricAt (ℓ t) u u - f_poly t| := by
          linarith [abs_add_le (2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t) +
              c.metricAt (γ t) (η' t) (η' t) + (c.metricAt (γ t) u u - c.metricAt (ℓ t) u u))
              (c.metricAt (ℓ t) u u - f_poly t),
            abs_add_le (2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t) +
              c.metricAt (γ t) (η' t) (η' t)) (c.metricAt (γ t) u u - c.metricAt (ℓ t) u u),
            abs_add_le (2 * (c.metricAt (γ t) - c.metricAt 0) u (η' t))
              (c.metricAt (γ t) (η' t) (η' t))]
      _ ≤ (2 * L_G2 * K_γ ^ 2 * K_B + M_G * K_B ^ 2 + L_G2 * K_γ * K_B + C₄) * C_x ^ 6 := by
          linarith
      _ ≤ C * C_x ^ 6 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hCx_nn 6)
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have hnorm := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      ((hf_exact_i.sub hf_lin_i).sub hf_poly_i).norm intervalIntegrable_const
      fun t ht ↦ hpt_b t ht)
  simpa [C_x] using hnorm

end WorldTaylorTheory

section MinkowskiWitness

/-- **3D Minkowski world-function Taylor witness**: in any normal coordinate chart of
`(ℝ^{2,1}, minkowskiMetric3)` adapted to a Minkowski frame `e`, `coordWorldSq c x y` satisfies
the uniform `O((‖x‖ + ‖y‖) ^ 6)` bound against `minkowskiBilin3CLM (y - x) (y - x)`. -/
theorem minkowskiMetric3_coordWorldSq_witness (p : EuclideanSpace ℝ (Fin 3))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : F ≃L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p)
    (c : NormalChart TauCeti.Manifold.minkowskiMetric3 p e) :
    ∃ r > 0, ∃ C > 0, ∀ x y : F, ‖x‖ < r → ‖y‖ < r →
      |coordWorldSq c x y - c.metricAt 0 (y - x) (y - x)| ≤ C * (‖x‖ + ‖y‖) ^ 6 := by
  have hflat : ∀ z : EuclideanSpace ℝ (Fin 3),
      TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection.curvatureTensor z = 0 := fun z ↦ by
    let m := TauCeti.Manifold.minkowskiMetric3
    have h0 : m.IsLeviCivitaConnection (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
      ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
        ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
          minkowskiMetric3_parallelBilin_witnesses.1), torsion_leviCivitaConnection_eq_zero _⟩
    exact (m.leviCivitaConnection.curvatureTensor_congr (fun _ hσ y ↦
      ContinuousLinearMap.ext fun v ↦ m.isLeviCivitaConnection_leviCivitaConnection.uniqueness h0
        ((hσ y).mdifferentiableAt (by simp)) v) z).trans
      (curvatureTensor_leviCivitaConnection_model_space z)
  obtain ⟨r, hr, C, hC, hbd⟩ := c.coordWorldSq_taylor_bound
  refine ⟨r, hr, C, hC, fun x y hx hy ↦ ?_⟩
  have h := hbd x y hx hy
  have hRm : TauCeti.Manifold.minkowskiMetric3.riemannTensor
      TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection p
      (e (y - x)) (e x) (e x) (e (y - x)) = 0 := by
    rw [riemannTensor_apply, hflat p]; simp
  have hdRm : TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection.derivCurvatureTensor
      TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection p
      (e (x + y)) (e (y - x)) (e x) (e x) = 0 := by
    let lc := TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection
    rw [lc.derivCurvatureTensor_eq_zero_of_curvatureTensor_eq_zero lc hflat p]
    simp
  rw [hRm, hdRm] at h
  simpa only [map_zero, zero_apply, mul_zero, sub_zero] using h

end MinkowskiWitness

end NormalChart

end PseudoRiemannian

end
