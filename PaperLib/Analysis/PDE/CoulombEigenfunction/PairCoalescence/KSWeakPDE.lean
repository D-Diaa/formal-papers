/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSPullback
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Kustaanheimo–Stiefel Pullback Weak PDE

This module derives the weak elliptic PDE `ksLift_weakPDE_on_ball` satisfied by the
Kustaanheimo–Stiefel pullback family `v l` constructed in
`PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSPullback`.

## Main declarations

* `ksLift_weakPDE_on_ball`: weak elliptic PDE on `ball p₀ δ` for the KS-pulled-back family `v l`.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

section KSWeakPDE

private lemma list_map_sum_congr {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ b ∈ L, f b = g b) : (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons b L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h b (List.mem_cons_self ..), ih fun t ht ↦ h t (List.mem_cons_of_mem b ht)]

private lemma ae_forall_mem_list {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List β) (f g : β → α → ℝ) (h : ∀ b ∈ L, f b =ᵐ[μ] g b) :
    ∀ᵐ x ∂μ, ∀ b ∈ L, f b x = g b x := by
  induction L with
  | nil => simp
  | cons b L ih =>
      filter_upwards [h b (List.mem_cons_self ..),
        ih fun t ht ↦ h t (List.mem_cons_of_mem b ht)] with x h1 h2 t ht
      rcases List.mem_cons.mp ht with rfl | htL
      · exact h1
      · exact h2 t htL

private lemma integrable_list_map_sum {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List β) (f : β → α → ℝ) (hf : ∀ b ∈ L, Integrable (f b) μ) :
    Integrable (fun x ↦ (L.map fun b ↦ f b x).sum) μ := by
  induction L with
  | nil => simp
  | cons b L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf b (List.mem_cons_self ..)).add
        (ih fun t ht ↦ hf t (List.mem_cons_of_mem b ht))

private lemma tendsto_list_map_sum {β : Type*} (L : List β) (f : β → ℕ → ℝ) (a : β → ℝ)
    (hf : ∀ b ∈ L, Tendsto (f b) atTop (𝓝 (a b))) :
    Tendsto (fun n ↦ (L.map fun b ↦ f b n).sum) atTop (𝓝 (L.map a).sum) := by
  induction L with
  | nil => simp
  | cons b L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf b (List.mem_cons_self ..)).add
        (ih fun t ht ↦ hf t (List.mem_cons_of_mem b ht))

private lemma inv_norm_proj3_mul_contDiff' {d : ℕ} {φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε) (hzero : ∀ x, ‖proj3 x‖ < ε → φ x = 0) :
    ContDiff ℝ ∞ (fun x ↦ ‖proj3 x‖⁻¹ * φ x) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : ‖proj3 x‖ < ε
  · have hev : (fun y ↦ ‖proj3 y‖⁻¹ * φ y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have hc_norm : Continuous fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 y‖ := by
        simpa only [proj3CLM_apply] using (proj3CLM d).continuous.norm
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (3 + d)) | ‖proj3 y‖ < ε} :=
        isOpen_lt hc_norm continuous_const
      exact Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by simp [hzero y hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : proj3 x ≠ 0 := fun h0 ↦ hx (by simp [h0, hε])
    have hne' : (proj3CLM d) x ≠ 0 := by simpa only [proj3CLM_apply] using hne
    have hinv : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 y‖⁻¹) x := by
      have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦
          ‖(proj3CLM d) y‖⁻¹) x :=
        ((contDiffAt_norm ℝ (n := ∞) hne').inv (norm_ne_zero_iff.mpr hne')).comp x
          ((proj3CLM d).contDiff (n := ∞)).contDiffAt
      simpa only [proj3CLM_apply] using h1
    exact hinv.mul hφ.contDiffAt

private lemma ksLift_weakPDE_err_tend {d : ℕ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))}
    {δ : ℝ}
    {F_zgrad : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin 4)}
    (hfz_mem : MemLp F_zgrad 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))))
    {Ψ_avg : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ_avg_cd : ContDiff ℝ ∞ Ψ_avg) (hΨ_avg_cs : HasCompactSupport Ψ_avg)
    (hΨ_avg_sub : tsupport Ψ_avg ⊆ ball p₀ δ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    (∀ n, Integrable (fun p ↦
        ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) volume) ∧
      Tendsto (fun n ↦ ∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ)
        atTop (𝓝 0) := by
  obtain ⟨C_rad, _, hC_rad⟩ := exists_norm_gradient_radialCutoff4_le
  obtain ⟨K_Ψ0, hK_Ψ0_mem⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn
    hΨ_avg_cd.continuous.continuousOn
  let K_Ψ : ℝ := max K_Ψ0 0
  have hK_Ψ : ∀ p, ‖Ψ_avg p‖ ≤ K_Ψ := fun p ↦ by
    by_cases hp : p ∈ ball p₀ δ
    · exact (hK_Ψ0_mem p (ball_subset_closedBall hp)).trans (le_max_left _ _)
    · have h0 : Ψ_avg p = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hΨ_avg_sub h))
      rw [h0, norm_zero]
      exact le_max_right K_Ψ0 0
  have hK_Ψ0 : 0 ≤ K_Ψ := le_max_right _ _
  have hmem_g : ∀ n, MemLp (fun p ↦ Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) := fun n ↦ by
    have hc : Continuous (fun p ↦ Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)) :=
      hΨ_avg_cd.continuous.smul ((contDiff_radialCutoff4.continuous_gradient
        (by simp)).comp (proj4CLM d).continuous)
    exact hc.memLp_of_hasCompactSupport hΨ_avg_cs.smul_right
  have h_cut_int : ∀ n, Integrable (fun p ↦
      ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) volume := fun n ↦
    hfz_mem.integrable_inner (𝕜 := ℝ) (hmem_g n)
  refine ⟨h_cut_int, ?_⟩
  let C_fz : ℝ := ∫ p, ‖F_zgrad p‖ ^ 2
  have hC_fz0 : 0 ≤ C_fz := integral_nonneg fun _ ↦ sq_nonneg _
  let vol_y : ℝ := volume.real (closedBall (projY4 p₀) δ)
  let vol_4 : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hvoly0 : 0 ≤ vol_y := ENNReal.toReal_nonneg
  let e4 : EuclideanSpace ℝ (Fin (4 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) :=
    (split4dEquiv d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hm4 : MeasurePreserving e4 volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).comp (split4dEquiv d).measurePreserving
  have h_norm_sq_le : ∀ n, ∫ p, ‖Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)‖ ^ 2 ≤
      (K_Ψ * C_rad) ^ 2 * 16 * vol_4 * vol_y * (ε n) ^ 2 := fun n ↦ by
    let S : Set (EuclideanSpace ℝ (Fin (4 + d))) :=
      {p | ‖proj4 p‖ ≤ 2 * ε n ∧ dist (projY4 p) (projY4 p₀) ≤ δ}
    have hS_eq : S = e4 ⁻¹'
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) (2 * ε n) ×ˢ closedBall (projY4 p₀) δ) := by
      ext p
      change (‖proj4 p‖ ≤ 2 * ε n ∧ dist (projY4 p) (projY4 p₀) ≤ δ) ↔
        ((e4 p).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) (2 * ε n) ∧
          (e4 p).2 ∈ closedBall (projY4 p₀) δ)
      simp only [mem_closedBall, dist_zero_right]
      rfl
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      exact (measurableSet_closedBall.prod measurableSet_closedBall).preimage e4.measurable
    have hS_vol : volume.real S ≤ (2 * ε n) ^ 4 * vol_4 * vol_y := by
      rw [hS_eq, Measure.real_def, hm4.measure_preimage
        (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
      exact mul_le_mul_of_nonneg_right (volume_closedBall_euc4_le (hε_pos n)) hvoly0
    have hS_lt_top : volume S < ⊤ := by
      rw [hS_eq, hm4.measure_preimage
        (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (isCompact_closedBall _ _).measure_lt_top
        (isCompact_closedBall _ _).measure_lt_top
    have hle_ind : (fun p ↦ ‖Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)‖ ^ 2) ≤
        S.indicator (fun _ ↦ (K_Ψ * (C_rad / ε n)) ^ 2) := fun p ↦ by
      by_cases hp_in : p ∈ ball p₀ δ ∧ ‖proj4 p‖ ≤ 2 * ε n
      · have hpS : p ∈ S := by
          refine ⟨hp_in.2, ?_⟩
          rw [dist_eq_norm, ← projY4CLM_apply, ← projY4CLM_apply, ← map_sub,
            projY4CLM_apply]
          exact (norm_projY4_le (p - p₀)).trans (mem_ball.mp hp_in.1).le
        dsimp only
        rw [indicator_of_mem hpS, norm_smul, Real.norm_eq_abs]
        have h1 : |Ψ_avg p| ≤ K_Ψ := by simpa [Real.norm_eq_abs] using hK_Ψ p
        have h2 : ‖∇ (radialCutoff4 (ε n)) (proj4 p)‖ ≤ C_rad / ε n :=
          hC_rad (hε_pos n) (proj4 p)
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul h1 h2 (norm_nonneg _) hK_Ψ0) 2
      · have h0 : Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p) = 0 := by
          by_cases hpb : p ∈ ball p₀ δ
          · have hz : 2 * ε n < ‖proj4 p‖ := not_le.mp fun hle ↦ hp_in ⟨hpb, hle⟩
            have hev : radialCutoff4 (ε n) =ᶠ[𝓝 (proj4 p)] 0 := by
              have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 4) | 2 * ε n < ‖w‖} :=
                isOpen_lt continuous_const continuous_norm
              exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
                radialCutoff4_zero_of_le (hε_pos n) hw.le
            have hgr0 : ∇ (radialCutoff4 (ε n)) (proj4 p) = 0 :=
              TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
            rw [hgr0, smul_zero]
          · have hψ0 : Ψ_avg p = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h ↦ hpb (hΨ_avg_sub h))
            rw [hψ0, zero_smul]
        dsimp only
        rw [h0, norm_zero, zero_pow (by norm_num)]
        exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    have hc_int : Integrable (fun p ↦ ‖Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)‖ ^ 2)
        volume := (hmem_g n).norm.integrable_sq
    have hind_int : Integrable (S.indicator fun _ ↦ (K_Ψ * (C_rad / ε n)) ^ 2) volume :=
      (integrableOn_const hS_lt_top.ne).integrable_indicator hS_meas
    calc ∫ p, ‖Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)‖ ^ 2
        ≤ ∫ p, S.indicator (fun _ ↦ (K_Ψ * (C_rad / ε n)) ^ 2) p :=
          integral_mono hc_int hind_int hle_ind
      _ = volume.real S * (K_Ψ * (C_rad / ε n)) ^ 2 := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
      _ ≤ ((2 * ε n) ^ 4 * vol_4 * vol_y) * (K_Ψ * (C_rad / ε n)) ^ 2 :=
          mul_le_mul_of_nonneg_right hS_vol (sq_nonneg _)
      _ = (K_Ψ * C_rad) ^ 2 * 16 * vol_4 * vol_y * (ε n) ^ 2 := by
          field_simp [(hε_pos n).ne']; ring
  have h_sq_le : ∀ n, (∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) ^ 2 ≤
      C_fz * ((K_Ψ * C_rad) ^ 2 * 16 * vol_4 * vol_y * (ε n) ^ 2) := fun n ↦ by
    let n_f : Lp ℝ 2 volume := hfz_mem.norm.toLp _
    let n_g : Lp ℝ 2 volume := (hmem_g n).norm.toLp _
    have hle_abs : |∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ| ≤
        ⟪n_f, n_g⟫_ℝ := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hint1 : Integrable (fun p ↦ |⟪F_zgrad p, Ψ_avg p •
          ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ|) volume :=
        (h_cut_int n).abs
      have hint2 : Integrable (fun p ↦ n_f p * n_g p) volume :=
        (Lp.memLp n_f).integrable_mul (Lp.memLp n_g)
      have hle_ae : (fun p ↦ |⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ|) ≤ᵐ[
          volume] fun p ↦ n_f p * n_g p := by
        filter_upwards [hfz_mem.norm.coeFn_toLp, (hmem_g n).norm.coeFn_toLp] with p hf_p hg_p
        rw [hf_p, hg_p]
        exact abs_real_inner_le_norm _ _
      refine (integral_mono_ae hint1 hint2 hle_ae).trans_eq ?_
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp [mul_comm]
    have hcs := hle_abs.trans (real_inner_le_norm n_f n_g)
    have hcs_sq : (∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) ^ 2 ≤
        ‖n_f‖ ^ 2 * ‖n_g‖ ^ 2 := by
      have h1 : (∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) ^ 2 =
          |∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ| ^ 2 :=
        (sq_abs _).symm
      rw [h1]
      calc |∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ| ^ 2
          ≤ (‖n_f‖ * ‖n_g‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖n_f‖ ^ 2 * ‖n_g‖ ^ 2 := by ring
    have hnf_sq : ‖n_f‖ ^ 2 = C_fz := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfz_mem.norm.coeFn_toLp] with p hp
      dsimp only [n_f]; simp [hp]
    have hng_sq : ‖n_g‖ ^ 2 = ∫ p, ‖Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_g n).norm.coeFn_toLp] with p hp
      dsimp only [n_g]; simp [hp]
    rw [hnf_sq, hng_sq] at hcs_sq
    exact hcs_sq.trans (mul_le_mul_of_nonneg_left (h_norm_sq_le n) hC_fz0)
  have hε_sq_tend : Tendsto (fun n ↦ C_fz * ((K_Ψ * C_rad) ^ 2 * 16 * vol_4 * vol_y *
      (ε n) ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hε_tend.pow 2))))
  have hsq_tend : Tendsto (fun n ↦
      (∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_sq_tend
      (fun _ ↦ sq_nonneg _) h_sq_le
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h_sqrt
  exact h_sqrt

private lemma ksLift_weakPDE_proj3_loc {d : ℕ} {c : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (3 + d))} {r_loc : ℝ}
    {B2 : Opens (EuclideanSpace ℝ (Fin (3 + d)))} (hsub_B2 : ball x₀ r_loc ⊆ B2)
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (htW_cont : ∀ s : List (Fin d), ContinuousOn (tangDeriv W s) (ball x₀ r_loc))
    (D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) B2 2)
    (hD_wd : ∀ l m, HasWeakLineDerivOn volume B2 (W1p.value (D l)) (W1p.value (D (m :: l)))
      (tangBasis m))
    (hD_pde : ∀ l (φ : 𝓓(B2, ℝ)),
      (∫ x in B2, ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in B2, (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x) =
        ∫ x in B2, (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (D p.2) x).sum) * φ x)
    (l : List (Fin d)) (φ : 𝓓(B2, ℝ)) (hφ_sub : tsupport (φ : _ → ℝ) ⊆ ball x₀ r_loc) :
    (∫ x in ball x₀ r_loc, ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ) +
      (∫ x in ball x₀ r_loc, (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x) =
      ∫ x in ball x₀ r_loc, ((∑ m : Fin d, W1p.value (D (m :: m :: l)) x) -
        ((tangProperSplits l).map fun s ↦
          tangDeriv W s.1 x * W1p.value (D s.2) x).sum) * φ x := by
  have hsplit : ∫ x in B2, ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
      (∫ x in B2, ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ) +
        ∑ m : Fin d, ∫ x in B2, W1p.value (D (m :: l)) x *
          lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) := by
    have hgradφ_c : Continuous (∇ (φ : _ → ℝ)) :=
      φ.contDiff.continuous_gradient (by simp)
    have hint3 : IntegrableOn (fun x ↦ ⟪proj3 (W1p.gradient (D l) x),
        proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ) B2 volume := by
      have h1 : MemLp (fun x ↦ proj3 (W1p.gradient (D l) x)) 2 (volume.restrict B2) := by
        simpa only [Function.comp_def, proj3CLM_apply] using
          (proj3CLM d).comp_memLp' (Lp.memLp (W1p.gradient (D l)))
      have h2_all : MemLp (fun x ↦ (proj3CLM d) (∇ (φ : _ → ℝ) x)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
        ((proj3CLM d).continuous.comp hgradφ_c).memLp_of_hasCompactSupport
          (φ.hasCompactSupport.gradient.comp_left (map_zero (proj3CLM d)))
      have h2 : MemLp (fun x ↦ proj3 (∇ (φ : _ → ℝ) x)) 2 (volume.restrict B2) := by
        simpa only [proj3CLM_apply] using h2_all.restrict _
      exact h1.integrable_inner h2
    have hintm : ∀ m : Fin d, IntegrableOn (fun x ↦ W1p.value (D (m :: l)) x *
        lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m)) B2 volume := fun m ↦ by
      have h1 : MemLp (W1p.value (D (m :: l)) : _ → ℝ) 2 (volume.restrict B2) :=
        Lp.memLp (W1p.value (D (m :: l)))
      have h2_all : MemLp (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) := by
        have hld : (fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m)) =
            fun x ↦ fderiv ℝ (φ : _ → ℝ) x (tangBasis m) :=
          funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        rw [hld]
        exact ((φ.contDiff.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
          continuous_const).memLp_of_hasCompactSupport
            ((φ.hasCompactSupport.fderiv ℝ).comp_left
              (g := fun L : _ →L[ℝ] ℝ ↦ L (tangBasis m)) (by simp))
      exact h1.integrable_mul (h2_all.restrict _)
    have hpw : (fun x ↦ ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict B2]
        fun x ↦ ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ +
          ∑ m : Fin d, W1p.value (D (m :: l)) x * lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) := by
      have hae_m : ∀ᵐ x ∂volume.restrict B2, ∀ m : Fin d,
          innerSL ℝ (W1p.gradient (D l) x) (tangBasis m) = W1p.value (D (m :: l)) x :=
        ae_all_iff.mpr fun m ↦ ((W1p.hasWeakFDerivOn (D l)).hasWeakLineDerivOn
          (tangBasis m)).ae_eq (hD_wd l m)
      filter_upwards [hae_m] with x hx
      rw [inner_eq_proj3_add_projY]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcomp1 : projY (W1p.gradient (D l) x) m = W1p.value (D (m :: l)) x := by
        have hm := hx m
        simp only [innerSL_apply_apply] at hm
        rw [← hm, inner_eq_proj3_add_projY, proj3_tangBasis, inner_zero_right, zero_add,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial, projY_apply, tangBasis_apply, Fin.natAdd_inj, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hcomp2 : projY (∇ (φ : _ → ℝ) x) m = lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) := by
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
          inner_eq_proj3_add_projY, proj3_tangBasis, inner_zero_right, zero_add,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial, projY_apply, tangBasis_apply, Fin.natAdd_inj, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [hcomp1, hcomp2, star_trivial, mul_comm]
    rw [integral_congr_ae hpw, integral_add hint3 (integrable_finsetSum _ fun m _ ↦ hintm m),
      integral_finsetSum _ fun m _ ↦ hintm m]
  have hibp : ∀ m : Fin d,
      ∫ x in B2, W1p.value (D (m :: l)) x * lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) =
        -∫ x in B2, W1p.value (D (m :: m :: l)) x * φ x := fun m ↦ by
    have hwd := (hD_wd (m :: l) m).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h1 : ∫ x in B2, W1p.value (D (m :: l)) x * lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) =
        ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (tangBasis m) * W1p.value (D (m :: l)) x := by
      rw [setIntegral_congr_ae B2.isOpen.measurableSet (ae_of_all _ fun x _ ↦ mul_comm _ _),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hev : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (φ.tsupport_subset h))
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
    have h2 : ∫ x in B2, W1p.value (D (m :: m :: l)) x * φ x =
        ∫ x, (φ : _ → ℝ) x * W1p.value (D (m :: m :: l)) x := by
      rw [setIntegral_congr_ae B2.isOpen.measurableSet (ae_of_all _ fun x _ ↦ mul_comm _ _),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_mul]
    rw [h1, h2]
    simpa [smul_eq_mul] using hwd
  have hpde := hD_pde l φ
  rw [hsplit] at hpde
  simp_rw [hibp, Finset.sum_neg_distrib] at hpde
  have hres : ∀ F : EuclideanSpace ℝ (Fin (3 + d)) → ℝ,
      (∀ x ∉ ball x₀ r_loc, F x * φ x = 0) →
      ∫ x in B2, F x * φ x = ∫ x in ball x₀ r_loc, F x * φ x := fun F hF0 ↦
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero B2.isOpen.measurableSet hsub_B2
      fun x hx ↦ hF0 x hx.2
  have hres_grad : ∫ x in B2, ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ =
      ∫ x in ball x₀ r_loc, ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ (φ : _ → ℝ) x)⟫_ℝ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero B2.isOpen.measurableSet hsub_B2
      fun x hx ↦ ?_
    have hev : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx.2 (hφ_sub h))
    have hgr0 : ∇ (φ : _ → ℝ) x = 0 :=
      TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
    rw [hgr0, show proj3 (0 : EuclideanSpace ℝ (Fin (3 + d))) = 0 by
      rw [← proj3CLM_apply, map_zero], inner_zero_right]
  have hzero_φ : ∀ x ∉ ball x₀ r_loc, (φ : _ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_sub h))
  have hφ_mem_all : MemLp (φ : _ → ℝ) 2 (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hintm : ∀ m : Fin d, IntegrableOn (fun x ↦ W1p.value (D (m :: m :: l)) x * φ x)
      (ball x₀ r_loc) volume := fun m ↦
    ((Lp.memLp (W1p.value (D (m :: m :: l)))).mono_measure
      (Measure.restrict_mono hsub_B2 le_rfl)).integrable_mul (hφ_mem_all.restrict _)
  have hsplits_int : IntegrableOn (fun x ↦ ((tangProperSplits l).map fun s ↦
      tangDeriv W s.1 x * W1p.value (D s.2) x).sum * φ x) (ball x₀ r_loc) volume := by
    have hterm : ∀ s ∈ tangProperSplits l, IntegrableOn (fun x ↦
        (tangDeriv W s.1 x * φ x) * W1p.value (D s.2) x) (ball x₀ r_loc) volume := fun s _ ↦ by
      have hc : Continuous (fun x ↦ tangDeriv W s.1 x * φ x) := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ ball x₀ r_loc
        · exact ((htW_cont s.1).continuousAt (isOpen_ball.mem_nhds hx)).mul
            φ.contDiff.continuous.continuousAt
        · have hev : (fun y ↦ tangDeriv W s.1 y * φ y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hφ_sub h))] with
              y hy
            exact mul_eq_zero_of_right _ (by simpa using hy)
          exact continuousAt_const.congr hev.symm
      have hcm : MemLp (fun x ↦ tangDeriv W s.1 x * φ x) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
        hc.memLp_of_hasCompactSupport φ.hasCompactSupport.mul_left
      exact (hcm.restrict _).integrable_mul
        ((Lp.memLp (W1p.value (D s.2))).mono_measure (Measure.restrict_mono hsub_B2 le_rfl))
    have h1 : (fun x ↦ ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 x * W1p.value (D s.2) x).sum * φ x) =
        fun x ↦ ((tangProperSplits l).map fun s ↦
          (tangDeriv W s.1 x * φ x) * W1p.value (D s.2) x).sum := by
      ext x
      induction tangProperSplits l with
      | nil => simp
      | cons s L ihL => simp only [List.map_cons, List.sum_cons, add_mul, ihL]; ring
    rw [h1]
    exact integrable_list_map_sum _ _ hterm
  rw [hres_grad, hres _ (fun x hx ↦ by rw [hzero_φ x hx, mul_zero])] at hpde
  have hrhs_eq : ∫ x in B2, (-((tangProperSplits l).map fun p ↦
      tangDeriv W p.1 x * W1p.value (D p.2) x).sum) * φ x =
      -∫ x in ball x₀ r_loc, ((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (D p.2) x).sum * φ x := by
    have h1 : (fun x ↦ (-((tangProperSplits l).map fun p ↦
        tangDeriv W p.1 x * W1p.value (D p.2) x).sum) * φ x) =
        fun x ↦ -(((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (D p.2) x).sum * φ x) := funext fun x ↦ by ring
    rw [h1, integral_neg, hres _ (fun x hx ↦ by rw [hzero_φ x hx, mul_zero])]
  rw [hrhs_eq] at hpde
  have hsum_eq : (∑ m : Fin d, ∫ x in B2, W1p.value (D (m :: m :: l)) x * φ x) =
      ∫ x in ball x₀ r_loc, (∑ m : Fin d, W1p.value (D (m :: m :: l)) x) * φ x := by
    have h1 : ∀ m : Fin d, ∫ x in B2, W1p.value (D (m :: m :: l)) x * φ x =
        ∫ x in ball x₀ r_loc, W1p.value (D (m :: m :: l)) x * φ x :=
      fun m ↦ hres _ (fun x hx ↦ by rw [hzero_φ x hx, mul_zero])
    simp_rw [h1, ← integral_finsetSum _ fun m _ ↦ hintm m]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hsum_eq] at hpde
  have hsub_int : ∫ x in ball x₀ r_loc, ((∑ m : Fin d, W1p.value (D (m :: m :: l)) x) -
      ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 x * W1p.value (D s.2) x).sum) * φ x =
      (∫ x in ball x₀ r_loc, (∑ m : Fin d, W1p.value (D (m :: m :: l)) x) * φ x) -
        ∫ x in ball x₀ r_loc, ((tangProperSplits l).map fun s ↦
          tangDeriv W s.1 x * W1p.value (D s.2) x).sum * φ x := by
    have h1 : (fun x ↦ ((∑ m : Fin d, W1p.value (D (m :: m :: l)) x) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 x * W1p.value (D s.2) x).sum) * φ x) =
        fun x ↦ (∑ m : Fin d, W1p.value (D (m :: m :: l)) x) * φ x -
          ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 x * W1p.value (D s.2) x).sum * φ x := funext fun x ↦ by ring
    rw [h1, integral_sub ((integrable_finsetSum _ fun m _ ↦ hintm m).congr
      (ae_restrict_of_forall_mem measurableSet_ball fun x _ ↦ by rw [Finset.sum_mul]))
      hsplits_int]
  linarith

private lemma memLp_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert has
      rw [heq]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_mul_of_continuousOn_closedBall {n : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin n)} {δ : ℝ} {φ u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closedBall p₀ δ)) (hu : MemLp u 2 (volume.restrict (ball p₀ δ))) :
    MemLp (fun p ↦ φ p * u p) 2 (volume.restrict (ball p₀ δ)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn hφ
  refine hu.of_le_mul (c := max M 0) ?_ ?_
  · exact ((hφ.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).mul
      hu.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hbd1 : |φ p| ≤ M := by simpa [Real.norm_eq_abs] using hM p (ball_subset_closedBall hp)
    exact mul_le_mul_of_nonneg_right (hbd1.trans (le_max_left _ _)) (abs_nonneg _)

private lemma ksLift_weakPDE_R_tend {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0)
    {δ : ℝ} {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (htW_cl : ∀ s : List (Fin d), ContinuousOn (fun p ↦ tangDeriv W s (ksLift p)) (closedBall p₀ δ))
    (htW_ball : ∀ s : List (Fin d), ContinuousOn (fun p ↦ tangDeriv W s (ksLift p)) (ball p₀ δ))
    (F_val : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ)
    (hfv_all : ∀ q : List (Fin d), MemLp (F_val q) 2 volume)
    (hfv_mem : ∀ q : List (Fin d), MemLp (F_val q) 2 (volume.restrict (ball p₀ δ)))
    (hfv_rot : ∀ q θ p, F_val q (ksLiftRot θ p) = F_val q p)
    (Ψ : 𝓓(⟨ball p₀ δ, isOpen_ball⟩, ℝ))
    {Ψ_avg : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hΨ_avg_eq : Ψ_avg = ksAvg (Ψ : _ → ℝ))
    (hΨ_avg_cd : ContDiff ℝ ∞ Ψ_avg)
    (hΨ_avg_cs : HasCompactSupport Ψ_avg)
    (hΨ_avg_sub : tsupport Ψ_avg ⊆ ball p₀ δ)
    {ε : ℕ → ℝ} (hε_eq : ∀ n, ε n = 1 / ((n : ℝ) + 2))
    (l : List (Fin d)) :
    Tendsto (fun n ↦
      ∫ p, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) *
        ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p)) atTop
      (𝓝 (∫ p in ball p₀ δ, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) *
        Ψ p)) := by
  let u_rhs : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := fun p ↦
    4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
      ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum)
  have h_m_tend : ∀ m : Fin d, Tendsto (fun n ↦
      ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) * (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) *
        F_val (m :: m :: l) p) atTop
      (𝓝 (∫ p, (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p)) := fun m ↦ by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 * Ψ_avg p :=
      (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).mul hΨ_avg_cd.continuous
    have hcm : MemLp (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
      hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left
    have hint : Integrable (fun p ↦ (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p)
        volume :=
      hcm.integrable_mul (hfv_all (m :: m :: l))
    simpa only [← hε_eq] using tendsto_one_sub_radialCutoff4_mul hint hc.aestronglyMeasurable
      (hfv_all (m :: m :: l)).aestronglyMeasurable
  have h_s_tend : ∀ s ∈ tangProperSplits l, Tendsto (fun n ↦
      ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p) atTop
      (𝓝 (∫ p, (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) *
        F_val s.2 p)) := fun s _ ↦ by
    let f_s : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
      fun p ↦ 4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p
    have hc : Continuous f_s := by
      rw [continuous_iff_continuousAt]; intro p
      by_cases hp : p ∈ ball p₀ δ
      · have hns : Continuous fun q : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 q‖ ^ 2 :=
          ((proj4CLM d).continuous.norm).pow 2
        exact (((continuousAt_const.mul hns.continuousAt).mul
          ((htW_ball s.1).continuousAt (isOpen_ball.mem_nhds hp))).mul
            hΨ_avg_cd.continuous.continuousAt)
      · have hev : f_s =ᶠ[𝓝 p] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (hΨ_avg_sub h))] with
            q hq
          exact mul_eq_zero_of_right _ (by simpa using hq)
        exact continuousAt_const.congr hev.symm
    have hcm : MemLp f_s 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
      hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left
    have hint : Integrable (fun p ↦ f_s p * F_val s.2 p) volume :=
      hcm.integrable_mul (hfv_all s.2)
    simpa only [f_s, ← hε_eq] using tendsto_one_sub_radialCutoff4_mul hint hc.aestronglyMeasurable
      (hfv_all s.2).aestronglyMeasurable
  have hu_mem : MemLp u_rhs 2 (volume.restrict (ball p₀ δ)) := by
    have hc4 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2)
        (closedBall p₀ δ) :=
      (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).continuousOn
    have hm_mem : MemLp (fun p ↦ ∑ m : Fin d, F_val (m :: m :: l) p) 2
        (volume.restrict (ball p₀ δ)) :=
      memLp_finset_sum fun m _ ↦ hfv_mem (m :: m :: l)
    have hs_mem : MemLp (fun p ↦ ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) 2 (volume.restrict (ball p₀ δ)) := by
      have hlist : ∀ s ∈ tangProperSplits l, MemLp (fun p ↦
          tangDeriv W s.1 (ksLift p) * F_val s.2 p) 2 (volume.restrict (ball p₀ δ)) := fun s _ ↦
        memLp_mul_of_continuousOn_closedBall (htW_cl s.1) (hfv_mem s.2)
      clear * - hlist
      generalize tangProperSplits l = L at hlist ⊢
      induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact (hlist s (List.mem_cons_self ..)).add
            (ihL fun t ht ↦ hlist t (List.mem_cons_of_mem s ht))
    exact memLp_mul_of_continuousOn_closedBall hc4 (hm_mem.sub hs_mem)
  have hu_rot : ∀ θ p, u_rhs (ksLiftRot θ p) = u_rhs p := fun θ p ↦ by
    simp only [u_rhs, proj4_ksLiftRot, norm_ksRot, ksLift_ksLiftRot, hfv_rot]
  have havg := integral_ksAvg_mul_eq hp₀ Ψ.contDiff.continuous Ψ.hasCompactSupport
    Ψ.tsupport_subset hu_mem hu_rot
  rw [← hΨ_avg_eq] at havg
  have h_m_int : ∀ (n : ℕ) (m : Fin d), Integrable (fun p ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
      (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p) volume := fun n m ↦ by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
        (1 - radialCutoff4 (ε n) (proj4 p)) * (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) :=
      (continuous_const.sub (contDiff_radialCutoff4.continuous.comp
        (proj4CLM d).continuous)).mul
          ((continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).mul hΨ_avg_cd.continuous)
    have hcm : MemLp (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
        (1 - radialCutoff4 (ε n) (proj4 p)) * (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
      hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left.mul_left
    exact hcm.integrable_mul (hfv_all (m :: m :: l))
  have h_s_int : ∀ n, ∀ s ∈ tangProperSplits l, Integrable (fun p ↦
      (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p) volume :=
    fun n s _ ↦ by
      have hc : Continuous fun p ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) := by
        rw [continuous_iff_continuousAt]; intro p
        by_cases hp : p ∈ ball p₀ δ
        · exact ((continuous_const.sub (contDiff_radialCutoff4.continuous.comp
            (proj4CLM d).continuous)).continuousAt).mul
              (((continuousAt_const.mul ((proj4CLM d).continuous.norm.pow 2).continuousAt).mul
                ((htW_ball s.1).continuousAt (isOpen_ball.mem_nhds hp))).mul
                  hΨ_avg_cd.continuous.continuousAt)
        · have hev : (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) *
              (4 * ‖proj4 q‖ ^ 2 * tangDeriv W s.1 (ksLift q) * Ψ_avg q)) =ᶠ[𝓝 p] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (hΨ_avg_sub h))] with
              q hq
            exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (by simpa using hq))
          exact continuousAt_const.congr hev.symm
      have hcm : MemLp (fun p ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
        hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left.mul_left
      exact hcm.integrable_mul (hfv_all s.2)
  have h_sum_tend := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun m _ ↦ h_m_tend m).sub
    (tendsto_list_map_sum (tangProperSplits l) _ _ h_s_tend)
  have h_congr_n : ∀ n, (∑ m : Fin d, ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p) -
      ((tangProperSplits l).map fun s ↦ ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
      ∫ p, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) *
        ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p) := fun n ↦ by
    rw [← integral_finsetSum _ fun m _ ↦ h_m_int n m]
    have hs_int : ∫ p, ((tangProperSplits l).map fun s ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
        ((tangProperSplits l).map fun s ↦ ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) *
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum := by
      have h_sn := h_s_int n
      clear * - h_sn
      generalize tangProperSplits l = L at h_sn ⊢
      induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons]
          rw [integral_add (h_sn s (List.mem_cons_self ..)) (integrable_list_map_sum _ _
            fun t ht ↦ h_sn t (List.mem_cons_of_mem s ht)),
            ihL fun t ht ↦ h_sn t (List.mem_cons_of_mem s ht)]
    rw [← hs_int, ← integral_sub (integrable_finsetSum _ fun m _ ↦ h_m_int n m)
      (integrable_list_map_sum _ _ fun s hs ↦ h_s_int n s hs)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    have h_s_fac : ((tangProperSplits l).map fun s ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
        (1 - radialCutoff4 (ε n) (proj4 p)) * (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) *
          ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum := by
      clear * -
      induction tangProperSplits l with
      | nil => simp
      | cons s L ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
    rw [h_s_fac, ← Finset.mul_sum]; ring
  have h_lim_eq : (∑ m : Fin d, ∫ p, (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p) -
      ((tangProperSplits l).map fun s ↦ ∫ p,
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
      ∫ p in ball p₀ δ, u_rhs p * Ψ p := by
    have hm_int0 : ∀ m : Fin d, Integrable (fun p ↦ (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) *
        F_val (m :: m :: l) p) volume := fun m ↦ by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦
          4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) :=
        (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).mul hΨ_avg_cd.continuous
      have hcm : MemLp (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
        hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left
      exact hcm.integrable_mul (hfv_all (m :: m :: l))
    have hs_int0 : ∀ s ∈ tangProperSplits l, Integrable (fun p ↦
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p) volume :=
      fun s _ ↦ by
        let f_s : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
          fun p ↦ 4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p
        have hc : Continuous f_s := by
          rw [continuous_iff_continuousAt]; intro p
          by_cases hp : p ∈ ball p₀ δ
          · have hns : Continuous fun q : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 q‖ ^ 2 :=
              ((proj4CLM d).continuous.norm).pow 2
            exact (((continuousAt_const.mul hns.continuousAt).mul
              ((htW_ball s.1).continuousAt (isOpen_ball.mem_nhds hp))).mul
                hΨ_avg_cd.continuous.continuousAt)
          · have hev : f_s =ᶠ[𝓝 p] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (hΨ_avg_sub h))]
                with q hq
              exact mul_eq_zero_of_right _ (by simpa using hq)
            exact continuousAt_const.congr hev.symm
        have hcm : MemLp f_s 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
          hc.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left
        exact hcm.integrable_mul (hfv_all s.2)
    rw [← integral_finsetSum _ fun m _ ↦ hm_int0 m]
    have hs_sum : ∫ p, ((tangProperSplits l).map fun s ↦
        (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
        ((tangProperSplits l).map fun s ↦ ∫ p,
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum := by
      clear * - hs_int0
      generalize tangProperSplits l = L at hs_int0 ⊢
      induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons]
          rw [integral_add (hs_int0 s (List.mem_cons_self ..)) (integrable_list_map_sum _ _
            fun t ht ↦ hs_int0 t (List.mem_cons_of_mem s ht)),
            ihL fun t ht ↦ hs_int0 t (List.mem_cons_of_mem s ht)]
    rw [← hs_sum, ← integral_sub (integrable_finsetSum _ fun m _ ↦ hm_int0 m)
      (integrable_list_map_sum _ _ fun s hs ↦ hs_int0 s hs)]
    have h_avg_eq : ∫ p, (∑ m : Fin d, (4 * ‖proj4 p‖ ^ 2 * Ψ_avg p) * F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
        ∫ p, Ψ_avg p * u_rhs p := by
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      have h_s_fac : ((tangProperSplits l).map fun s ↦
          (4 * ‖proj4 p‖ ^ 2 * tangDeriv W s.1 (ksLift p) * Ψ_avg p) * F_val s.2 p).sum =
          4 * ‖proj4 p‖ ^ 2 * Ψ_avg p *
            ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum := by
        clear * -
        induction tangProperSplits l with
        | nil => simp
        | cons s L ihL => simp only [List.map_cons, List.sum_cons, ihL]; ring
      rw [h_s_fac, ← Finset.mul_sum]; dsimp only [u_rhs]; ring
    rw [h_avg_eq, havg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball p₀ δ)
      fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (Ψ.tsupport_subset h)), zero_mul]]
    exact setIntegral_congr_ae measurableSet_ball (ae_of_all _ fun p _ ↦ mul_comm _ _)
  rw [h_lim_eq] at h_sum_tend
  exact h_sum_tend.congr h_congr_n

theorem ksLift_weakPDE_on_ball {d : ℕ} {c : ℝ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} (hp₀ : proj4 p₀ = 0)
    {δ r_loc : ℝ}
    (hlift_cl : ksLift '' closedBall p₀ δ ⊆ ball (pair3d 0 (projY4 p₀)) r_loc)
    {B2 : Opens (EuclideanSpace ℝ (Fin (3 + d)))}
    (hsub_B2 : ball (pair3d 0 (projY4 p₀)) r_loc ⊆ B2)
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ}
    (hW_cont : ContinuousOn W (ball (pair3d 0 (projY4 p₀)) r_loc))
    (htW_cont : ∀ s : List (Fin d),
      ContinuousOn (tangDeriv W s) (ball (pair3d 0 (projY4 p₀)) r_loc))
    (w : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) ⊤ 2)
    (D : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) B2 2)
    (hw_eq : ∀ l, (W1p.value (w l) : _ → ℝ) =ᵐ[volume.restrict (ball (pair3d 0 (projY4 p₀)) r_loc)]
      W1p.value (D l))
    (hw_grad_eq : ∀ l, (W1p.gradient (w l) : _ → EuclideanSpace ℝ (Fin (3 + d))) =ᵐ[
      volume.restrict (ball (pair3d 0 (projY4 p₀)) r_loc)] W1p.gradient (D l))
    (hD_wd : ∀ l m, HasWeakLineDerivOn volume B2 (W1p.value (D l)) (W1p.value (D (m :: l)))
      (tangBasis m))
    (hD_pde : ∀ l (φ : 𝓓(B2, ℝ)),
      (∫ x in B2, ⟪W1p.gradient (D l) x, ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in B2, (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x) =
        ∫ x in B2, (-((tangProperSplits l).map fun p ↦
          tangDeriv W p.1 x * W1p.value (D p.2) x).sum) * φ x)
    (v : List (Fin d) → W1p (volume : Measure (EuclideanSpace ℝ (Fin (4 + d))))
      ⟨ball p₀ δ, isOpen_ball⟩ 2)
    (hv_val : ∀ l, (W1p.value (v l) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)]
      fun p ↦ W1p.value (w l) (ksLift p))
    (hv_grad : ∀ l, (W1p.gradient (v l) : _ → EuclideanSpace ℝ (Fin (4 + d))) =ᵐ[
      volume.restrict (ball p₀ δ)] fun p ↦
        pair4d (ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p))))
          (WithLp.toLp 2 fun m ↦ W1p.value (w (m :: l)) (ksLift p)))
    (l : List (Fin d)) (Ψ : 𝓓(⟨ball p₀ δ, isOpen_ball⟩, ℝ)) :
    ∫ p in ball p₀ δ, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ =
      ∫ p in ball p₀ δ,
        ((4 * ‖proj4 p‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
          4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
          (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p) * Ψ p := by
  let x₀ : EuclideanSpace ℝ (Fin (3 + d)) := pair3d 0 (projY4 p₀)
  let V4 : Opens (EuclideanSpace ℝ (Fin (4 + d))) := ⟨ball p₀ δ, isOpen_ball⟩
  have hlift : ksLift '' ball p₀ δ ⊆ ball x₀ r_loc :=
    (image_mono ball_subset_closedBall).trans hlift_cl
  let F_val : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
    fun q p ↦ W1p.value (w q) (ksLift p)
  let F_zgrad : EuclideanSpace ℝ (Fin (4 + d)) → EuclideanSpace ℝ (Fin 4) :=
    fun p ↦ ksAdjoint (proj4 p) (proj3 (W1p.gradient (w l) (ksLift p)))
  have hfz_mem_all : MemLp F_zgrad 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
    (ksLift_pullback_memLp_and_bound (w l)).2.1
  have hfz_mem : MemLp F_zgrad 2 (volume.restrict (ball p₀ δ)) := hfz_mem_all.restrict _
  have hfv_all : ∀ q, MemLp (F_val q) 2 volume := fun q ↦ (ksLift_pullback_memLp_and_bound (w q)).1
  have hfv_mem : ∀ q, MemLp (F_val q) 2 (volume.restrict (ball p₀ δ)) := fun q ↦
    (hfv_all q).restrict _
  have hfz_rot : ∀ θ p, F_zgrad (ksLiftRot θ p) = ksRot θ (F_zgrad p) := fun θ p ↦ by
    simp only [F_zgrad, proj4_ksLiftRot, ksLift_ksLiftRot, ← ksRot_ksAdjoint]
  have hfv_rot : ∀ q θ p, F_val q (ksLiftRot θ p) = F_val q p := fun q θ p ↦ by
    simp only [F_val, ksLift_ksLiftRot]
  have hW_cl : ContinuousOn (fun p ↦ W (ksLift p)) (closedBall p₀ δ) :=
    hW_cont.comp (contDiff_ksLift d).continuous.continuousOn fun _ hp ↦
      hlift_cl (mem_image_of_mem _ hp)
  have htW_cl : ∀ s : List (Fin d), ContinuousOn (fun p ↦ tangDeriv W s (ksLift p))
      (closedBall p₀ δ) := fun s ↦
    (htW_cont s).comp (contDiff_ksLift d).continuous.continuousOn fun _ hp ↦
      hlift_cl (mem_image_of_mem _ hp)
  have hW_ball : ContinuousOn (fun p ↦ W (ksLift p)) (ball p₀ δ) :=
    hW_cl.mono ball_subset_closedBall
  have htW_ball : ∀ s : List (Fin d), ContinuousOn (fun p ↦ tangDeriv W s (ksLift p)) (ball p₀ δ) :=
    fun s ↦ (htW_cl s).mono ball_subset_closedBall
  obtain ⟨K_W, hK_W⟩ := (isCompact_closedBall p₀ δ).exists_bound_of_continuousOn hW_cl
  -- Tangential integration by parts on `V4` for `v l`.
  have hY_ibp : ∫ p in ball p₀ δ, ⟪projY4 (W1p.gradient (v l) p), projY4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ =
      -∫ p in ball p₀ δ, (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) * Ψ p := by
    have hcomp_eq : (fun p ↦ ⟪projY4 (W1p.gradient (v l) p), projY4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ) =ᵐ[
        volume.restrict (ball p₀ δ)] fun p ↦ ∑ m : Fin d,
          W1p.value (v (m :: l)) p * lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) := by
      have hae_m : ∀ᵐ p ∂volume.restrict (ball p₀ δ), ∀ m : Fin d,
          W1p.value (w (m :: l)) (ksLift p) = W1p.value (v (m :: l)) p :=
        ae_all_iff.mpr fun m ↦ (hv_val (m :: l)).symm
      filter_upwards [hv_grad l, hae_m] with p hgp hmp
      rw [hgp, projY4_pair4d, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_eq : projY4 (∇ (Ψ : _ → ℝ) p) m = lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) := by
        rw [(Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv, ← inner_gradient_left,
          ← (split4dEquiv d).inner_map_map]
        change _ = ⟪WithLp.toLp 2 (proj4 (∇ (Ψ : _ → ℝ) p), projY4 (∇ (Ψ : _ → ℝ) p)),
          WithLp.toLp 2 (proj4 (tangBasis4 (d := d) m), projY4 (tangBasis4 (d := d) m))⟫_ℝ
        rw [WithLp.prod_inner_apply, proj4_tangBasis4, inner_zero_right, zero_add,
          projY4_tangBasis4, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
        simp
      simp only [star_trivial, hm_eq, hmp m, mul_comm]
    have hint_m : ∀ m : Fin d, IntegrableOn (fun p ↦ W1p.value (v (m :: l)) p *
        lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) (ball p₀ δ) volume := fun m ↦ by
      have hld : (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) =
          fun p ↦ fderiv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) :=
        funext fun p ↦ (Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv
      have h2_all : MemLp (fun p ↦ lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) := by
        rw [hld]
        exact ((Ψ.contDiff.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuous.clm_apply
          continuous_const).memLp_of_hasCompactSupport
            ((Ψ.hasCompactSupport.fderiv ℝ).comp_left
              (g := fun L : _ →L[ℝ] ℝ ↦ L (tangBasis4 m)) (by simp))
      exact (Lp.memLp (W1p.value (v (m :: l)))).integrable_mul (h2_all.restrict _)
    have hwd_v : ∀ m : Fin d, ∫ p in ball p₀ δ, W1p.value (v (m :: l)) p *
        lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) =
        -∫ p in ball p₀ δ, W1p.value (v (m :: m :: l)) p * Ψ p := fun m ↦ by
      have hwd : HasWeakLineDerivOn volume V4 (W1p.value (v (m :: l)))
          (W1p.value (v (m :: m :: l))) (tangBasis4 m) := by
        have h1 : HasWeakLineDerivOn volume V4 (W1p.value (v (m :: l)))
            (fun p ↦ innerSL ℝ (W1p.gradient (v (m :: l)) p) (tangBasis4 m)) (tangBasis4 m) :=
          (W1p.hasWeakFDerivOn (v (m :: l))).hasWeakLineDerivOn (tangBasis4 m)
        refine h1.congr_ae_deriv ?_
        filter_upwards [hv_grad (m :: l), hv_val (m :: m :: l)] with p hgp hvp
        rw [hgp, innerSL_apply_apply, inner_pair4d_left, proj4_tangBasis4, inner_zero_right,
          zero_add, projY4_tangBasis4, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_right]
        simp [hvp]
      have h_eq := hwd.integral_lineDeriv_smul_eq_neg_integral_smul Ψ
      have h1 : ∫ p in ball p₀ δ, W1p.value (v (m :: l)) p *
          lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) =
          ∫ p, lineDeriv ℝ (Ψ : _ → ℝ) p (tangBasis4 m) * W1p.value (v (m :: l)) p := by
        rw [setIntegral_congr_ae measurableSet_ball (ae_of_all _ fun p _ ↦ mul_comm _ _),
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro p hp
        have hev : (Ψ : _ → ℝ) =ᶠ[𝓝 p] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (Ψ.tsupport_subset h))
        rw [(Ψ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
      have h2 : ∫ p in ball p₀ δ, W1p.value (v (m :: m :: l)) p * Ψ p =
          ∫ p, (Ψ : _ → ℝ) p * W1p.value (v (m :: m :: l)) p := by
        rw [setIntegral_congr_ae measurableSet_ball (ae_of_all _ fun p _ ↦ mul_comm _ _),
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro p hp
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (Ψ.tsupport_subset h)), zero_mul]
      rw [h1, h2]
      simpa [smul_eq_mul] using h_eq
    have hΨ_mem_all : MemLp (Ψ : _ → ℝ) 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
      Ψ.contDiff.continuous.memLp_of_hasCompactSupport Ψ.hasCompactSupport
    have hint_mm : ∀ m : Fin d, IntegrableOn (fun p ↦ W1p.value (v (m :: m :: l)) p * Ψ p)
        (ball p₀ δ) volume := fun m ↦
      (Lp.memLp (W1p.value (v (m :: m :: l)))).integrable_mul (hΨ_mem_all.restrict _)
    rw [integral_congr_ae hcomp_eq, integral_finsetSum _ fun m _ ↦ hint_m m]
    simp_rw [hwd_v, Finset.sum_neg_distrib, ← integral_finsetSum _ fun m _ ↦ hint_mm m]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun p _ ↦ ?_
    rw [Finset.sum_mul]
  -- Localized `proj3`-split PDE on `ball x₀ r_loc`.
  let Ψ_avg : EuclideanSpace ℝ (Fin (4 + d)) → ℝ := ksAvg Ψ
  have hΨ_avg_cd : ContDiff ℝ ∞ Ψ_avg := contDiff_ksAvg Ψ.contDiff
  obtain ⟨hΨ_avg_cs, hΨ_avg_sub⟩ := tsupport_ksAvg_subset_ball Ψ.hasCompactSupport hp₀
    Ψ.tsupport_subset
  have hD_proj3_loc := ksLift_weakPDE_proj3_loc hsub_B2 htW_cont D hD_wd hD_pde l
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have h_cut_eq : ∀ n,
      (∫ p, ⟪F_zgrad p, proj4 (∇ (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg q) p)⟫_ℝ) +
        ∫ p, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p *
          ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p) =
        ∫ p, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
          ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) *
          ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p) := fun n ↦ by
    let Φ : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
      fun p ↦ (1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      (contDiff_const.sub (contDiff_radialCutoff4.comp (proj4CLM d).contDiff)).mul
        hΨ_avg_cd
    have hΦ_rot : ∀ θ p, Φ (ksLiftRot θ p) = Φ p := fun θ p ↦ by
      simp only [Φ, proj4_ksLiftRot, radialCutoff4_ksRot, Ψ_avg, ksAvg_ksLiftRot]
    have hΦ_zero : ∀ p, ‖proj4 p‖ < ε n → Φ p = 0 := fun p hp ↦ by
      simp only [Φ, radialCutoff4_one_of_le (hε_pos n) hp.le, sub_self, zero_mul]
    have hΦ_ts : tsupport Φ ⊆ ball p₀ δ :=
      (tsupport_mul_subset_right (f := fun p ↦ 1 - radialCutoff4 (ε n) (proj4 p))
        (g := Ψ_avg)).trans hΨ_avg_sub
    have hΦ_cs : HasCompactSupport Φ := hΨ_avg_cs.mul_left
    let φ : EuclideanSpace ℝ (Fin (3 + d)) → ℝ := ksDescend Φ
    have hφ_cd : ContDiff ℝ ∞ φ := contDiff_ksDescend hΦ_cd hΦ_rot (hε_pos n) hΦ_zero
    obtain ⟨hφ_cs, hφ_sub⟩ := tsupport_ksDescend_subset hΦ_cs hΦ_rot
      (fun p hp ↦ hΦ_zero p (by simp [hp, hε_pos n])) ((image_mono hΦ_ts).trans hlift)
    have hφ_zero : ∀ x, ‖proj3 x‖ < (ε n) ^ 2 → φ x = 0 := fun x hx ↦ by
      by_cases hx0 : proj3 x = 0
      · simp [φ, ksDescend_of_proj3_eq_zero _ hx0]
      · obtain ⟨z, hz⟩ := ksMap_surjective (proj3 x)
        let p := pair4d z (projY x)
        have hp : ksLift p = x := by simp [p, hz, pair3d_proj]
        dsimp only [φ]
        rw [← hp, ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε_pos n]))]
        apply hΦ_zero
        simp only [p, proj4_pair4d]
        have hsq : ‖z‖ ^ 2 < (ε n) ^ 2 := by rw [← norm_ksMap, hz]; exact hx
        nlinarith [norm_nonneg z, hε_pos n]
    let φ_t : 𝓓(B2, ℝ) := ⟨φ, hφ_cd, hφ_cs, hφ_sub.trans hsub_B2⟩
    have h_loc := congrArg (Real.pi * ·) (hD_proj3_loc φ_t hφ_sub)
    have hgrad_lift : ∫ p, ⟪F_zgrad p, proj4 (∇ Φ p)⟫_ℝ =
        Real.pi * ∫ x in ball x₀ r_loc, ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ φ x)⟫_ℝ := by
      have hpw_g : ∀ p, ⟪F_zgrad p, proj4 (∇ Φ p)⟫_ℝ =
          4 * ‖proj3 (ksLift p)‖ * ⟪proj3 (W1p.gradient (w l) (ksLift p)),
            proj3 (∇ φ (ksLift p))⟫_ℝ := fun p ↦ by
        have hΦ_eq : Φ = fun q ↦ φ (ksLift q) := funext fun q ↦
          (ksDescend_ksLift hΦ_rot (fun r hr ↦ hΦ_zero r (by simp [hr, hε_pos n])) q).symm
        have hdiff : DifferentiableAt ℝ φ (ksLift p) :=
          hφ_cd.differentiable (by simp) _
        have hgr := gradient_comp_ksLift hdiff
        rw [← hΦ_eq] at hgr
        rw [hgr, proj4_pair4d]
        simp only [F_zgrad, inner_ksAdjoint_ksAdjoint, ← norm_ksMap, proj3_ksLift]
      have hint_x : Integrable (fun x ↦ ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ *
          ⟪proj3 (W1p.gradient (w l) x), proj3 (∇ φ x)⟫_ℝ)) volume := by
        have h1 : MemLp (fun x ↦ proj3 (W1p.gradient (w l) x)) 2 volume := by
          have hw_g_all : MemLp (W1p.gradient (w l) : _ → EuclideanSpace ℝ (Fin (3 + d))) 2
              volume := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient (w l))
          simpa only [Function.comp_def, proj3CLM_apply] using (proj3CLM d).comp_memLp' hw_g_all
        have h2 : MemLp (fun x ↦ proj3 (∇ φ x)) 2 volume := by
          have hgrc : Continuous (∇ φ) := hφ_cd.continuous_gradient (by simp)
          have h2_all : MemLp (fun x ↦ (proj3CLM d) (∇ φ x)) 2
              (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
            ((proj3CLM d).continuous.comp hgrc).memLp_of_hasCompactSupport
              (hφ_cs.gradient.comp_left (map_zero (proj3CLM d)))
          simpa only [proj3CLM_apply] using h2_all
        refine ((h1.integrable_inner (𝕜 := ℝ) h2).const_mul (4 : ℝ)).congr ?_
        exact ae_of_all _ fun x ↦ by
          dsimp only
          by_cases hx0 : proj3 x = 0
          · have hev : φ =ᶠ[𝓝 x] 0 := by
              have hc_norm : Continuous fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 y‖ := by
                simpa only [proj3CLM_apply] using (proj3CLM d).continuous.norm
              have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (3 + d)) | ‖proj3 y‖ < (ε n) ^ 2} :=
                isOpen_lt hc_norm continuous_const
              exact Filter.eventually_of_mem (hopen.mem_nhds (by simp [hx0, hε_pos n]))
                fun y hy ↦ hφ_zero y hy
            have hgr0 : ∇ φ x = 0 := TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
            rw [hgr0, show proj3 (0 : EuclideanSpace ℝ (Fin (3 + d))) = 0 by
              rw [← proj3CLM_apply, map_zero], inner_zero_right]
            simp
          · have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
            rw [smul_eq_mul]; field_simp [hp.ne']
      have heq_f : ∫ p, ⟪F_zgrad p, proj4 (∇ Φ p)⟫_ℝ =
          ∫ p, (fun x ↦ 4 * ‖proj3 x‖ * ⟪proj3 (W1p.gradient (w l) x),
            proj3 (∇ φ x)⟫_ℝ) (ksLift p) :=
        integral_congr_ae (ae_of_all _ hpw_g)
      rw [heq_f, integral_comp_ksLift hint_x, smul_eq_mul]
      have hae_x : (fun x ↦ ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ *
          ⟪proj3 (W1p.gradient (w l) x), proj3 (∇ φ x)⟫_ℝ)) =ᵐ[volume]
          (ball x₀ r_loc).indicator
            (fun x ↦ 4 * ⟪proj3 (W1p.gradient (D l) x), proj3 (∇ φ x)⟫_ℝ) := by
        filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp (hw_grad_eq l)] with x hx
        by_cases hx_mem : x ∈ ball x₀ r_loc
        · rw [indicator_of_mem hx_mem, hx hx_mem]
          by_cases hx0 : proj3 x = 0
          · have hev : φ =ᶠ[𝓝 x] 0 := by
              have hc_norm : Continuous fun y : EuclideanSpace ℝ (Fin (3 + d)) ↦ ‖proj3 y‖ := by
                simpa only [proj3CLM_apply] using (proj3CLM d).continuous.norm
              have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (3 + d)) | ‖proj3 y‖ < (ε n) ^ 2} :=
                isOpen_lt hc_norm continuous_const
              exact Filter.eventually_of_mem (hopen.mem_nhds (by simp [hx0, hε_pos n]))
                fun y hy ↦ hφ_zero y hy
            have hgr0 : ∇ φ x = 0 := TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
            rw [hgr0, show proj3 (0 : EuclideanSpace ℝ (Fin (3 + d))) = 0 by
              rw [← proj3CLM_apply, map_zero], inner_zero_right, mul_zero, smul_zero, mul_zero]
          · have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
            rw [smul_eq_mul]; field_simp [hp.ne']
        · have hev : φ =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx_mem (hφ_sub h))
          have hgr0 : ∇ φ x = 0 := TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
          rw [indicator_of_notMem hx_mem, hgr0,
            show proj3 (0 : EuclideanSpace ℝ (Fin (3 + d))) = 0 by
              rw [← proj3CLM_apply, map_zero],
            inner_zero_right, mul_zero, smul_zero]
      rw [integral_congr_ae hae_x, integral_indicator isOpen_ball.measurableSet,
        integral_const_mul, ← mul_assoc, show (Real.pi / 4) * 4 = Real.pi by ring]
    have hpot_lift : ∫ p, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p * Φ p =
        Real.pi * ∫ x in ball x₀ r_loc, (c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x := by
      have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
        rw [ae_iff]; simpa using volume_proj3_eq_zero d
      have hint_x : Integrable (fun x ↦ ‖proj3 x‖⁻¹ • ((4 * c + 4 * ‖proj3 x‖ * W x) *
          W1p.value (w l) x * φ x)) volume := by
        have h1 : (fun x ↦ ‖proj3 x‖⁻¹ • ((4 * c + 4 * ‖proj3 x‖ * W x) *
            W1p.value (w l) x * φ x)) =ᵐ[volume]
            fun x ↦ (4 * (c * (‖proj3 x‖⁻¹ * φ x) + W x * φ x)) * W1p.value (w l) x := by
          filter_upwards [hae_nz] with x hx
          have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
          rw [smul_eq_mul]; field_simp [hp.ne']
        have hcd_inv : ContDiff ℝ ∞ (fun x ↦ ‖proj3 x‖⁻¹ * φ x) :=
          inv_norm_proj3_mul_contDiff' hφ_cd (sq_pos_of_pos (hε_pos n)) hφ_zero
        have hcs_inv : HasCompactSupport (fun x ↦ ‖proj3 x‖⁻¹ * φ x) := hφ_cs.mul_left
        have hc_Wφ : Continuous (fun x ↦ W x * φ x) := by
          rw [continuous_iff_continuousAt]; intro x
          by_cases hx : x ∈ ball x₀ r_loc
          · exact (hW_cont.continuousAt (isOpen_ball.mem_nhds hx)).mul
              hφ_cd.continuous.continuousAt
          · have hev : (fun y ↦ W y * φ y) =ᶠ[𝓝 x] 0 := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hφ_sub h))] with y hy
              exact mul_eq_zero_of_right _ (by simpa using hy)
            exact continuousAt_const.congr hev.symm
        have hcs_Wφ : HasCompactSupport (fun x ↦ W x * φ x) := hφ_cs.mul_left
        have hm2 : MemLp (fun x ↦ 4 * (c * (‖proj3 x‖⁻¹ * φ x) + W x * φ x)) 2
            (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) := by
          have hc_tot : Continuous (fun x ↦ 4 * (c * (‖proj3 x‖⁻¹ * φ x) + W x * φ x)) :=
            continuous_const.mul ((continuous_const.mul hcd_inv.continuous).add hc_Wφ)
          exact hc_tot.memLp_of_hasCompactSupport
            ((hcs_inv.mul_left.add hcs_Wφ).mul_left)
        have hw_all : MemLp (W1p.value (w l) : _ → ℝ) 2 volume := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (w l))
        exact (hm2.integrable_mul hw_all).congr h1.symm
      have heq_f : ∫ p, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p * Φ p =
          ∫ p, (fun x ↦ (4 * c + 4 * ‖proj3 x‖ * W x) * W1p.value (w l) x * φ x) (ksLift p) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        change (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (w l) (ksLift p) * Φ p = _
        dsimp only [φ]
        rw [← ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε_pos n])) p]
        simp only [proj3_ksLift, norm_ksMap]
      rw [heq_f, integral_comp_ksLift hint_x, smul_eq_mul]
      have hae_x : (fun x ↦ ‖proj3 x‖⁻¹ • ((4 * c + 4 * ‖proj3 x‖ * W x) *
          W1p.value (w l) x * φ x)) =ᵐ[volume]
          (ball x₀ r_loc).indicator
            (fun x ↦ 4 * ((c / ‖proj3 x‖ + W x) * W1p.value (D l) x * φ x)) := by
        filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp (hw_eq l), hae_nz] with
          x hx hx0
        have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
        by_cases hx_mem : x ∈ ball x₀ r_loc
        · rw [indicator_of_mem hx_mem, hx hx_mem, smul_eq_mul]; field_simp [hp.ne']
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx_mem (hφ_sub h))
          rw [indicator_of_notMem hx_mem, hφ0]; simp
      rw [integral_congr_ae hae_x, integral_indicator isOpen_ball.measurableSet,
        integral_const_mul, ← mul_assoc, show (Real.pi / 4) * 4 = Real.pi by ring]
    have hrhs_lift : ∫ p, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) * Φ p =
        Real.pi * ∫ x in ball x₀ r_loc, ((∑ m : Fin d, W1p.value (D (m :: m :: l)) x) -
          ((tangProperSplits l).map fun s ↦
            tangDeriv W s.1 x * W1p.value (D s.2) x).sum) * φ x := by
      have hae_nz : ∀ᵐ x : EuclideanSpace ℝ (Fin (3 + d)) ∂volume, proj3 x ≠ 0 := by
        rw [ae_iff]; simpa using volume_proj3_eq_zero d
      have hint_x : Integrable (fun x ↦ ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ *
          ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
            ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x)) volume := by
        have h1 : (fun x ↦ ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ *
            ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
              ((tangProperSplits l).map fun s ↦
                tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x)) =ᵐ[volume]
            fun x ↦ 4 * ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x * φ x) -
              ((tangProperSplits l).map fun s ↦
                (tangDeriv W s.1 x * φ x) * W1p.value (w s.2) x).sum) := by
          filter_upwards [hae_nz] with x hx
          have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx
          rw [smul_eq_mul]
          have h_inv : ‖proj3 x‖⁻¹ * (4 * ‖proj3 x‖ *
              ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
                ((tangProperSplits l).map fun s ↦
                  tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x) =
              4 * (((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
                ((tangProperSplits l).map fun s ↦
                  tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x) := by
            field_simp [hp.ne']
          rw [h_inv, sub_mul, Finset.sum_mul]
          congr 2
          induction tangProperSplits l with
          | nil => simp
          | cons s L ihL => simp only [List.map_cons, List.sum_cons, add_mul, ihL]; ring
        have hφ_mem : MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
          hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
        have hm_int : Integrable (fun x ↦ ∑ m : Fin d, W1p.value (w (m :: m :: l)) x * φ x)
            volume := by
          refine integrable_finsetSum _ fun m _ ↦ ?_
          have hwm : MemLp (W1p.value (w (m :: m :: l)) : _ → ℝ) 2 volume := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using
              Lp.memLp (W1p.value (w (m :: m :: l)))
          exact hwm.integrable_mul hφ_mem
        have hs_int : Integrable (fun x ↦ ((tangProperSplits l).map fun s ↦
            (tangDeriv W s.1 x * φ x) * W1p.value (w s.2) x).sum) volume := by
          refine integrable_list_map_sum _ _ fun s _ ↦ ?_
          have hc : Continuous (fun x ↦ tangDeriv W s.1 x * φ x) := by
            rw [continuous_iff_continuousAt]; intro x
            by_cases hx : x ∈ ball x₀ r_loc
            · exact ((htW_cont s.1).continuousAt (isOpen_ball.mem_nhds hx)).mul
                hφ_cd.continuous.continuousAt
            · have hev : (fun y ↦ tangDeriv W s.1 y * φ y) =ᶠ[𝓝 x] 0 := by
                filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hφ_sub h))] with
                  y hy
                exact mul_eq_zero_of_right _ (by simpa using hy)
              exact continuousAt_const.congr hev.symm
          have hcm : MemLp (fun x ↦ tangDeriv W s.1 x * φ x) 2
              (volume : Measure (EuclideanSpace ℝ (Fin (3 + d)))) :=
            hc.memLp_of_hasCompactSupport hφ_cs.mul_left
          have hws : MemLp (W1p.value (w s.2) : _ → ℝ) 2 volume := by
            simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value (w s.2))
          exact hcm.integrable_mul hws
        exact ((hm_int.sub hs_int).const_mul 4).congr h1.symm
      have heq_f : ∫ p, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
          ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) * Φ p =
          ∫ p, (fun x ↦ 4 * ‖proj3 x‖ * ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
            ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x) (ksLift p) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only [φ]
        rw [← ksDescend_ksLift hΦ_rot (fun q hq ↦ hΦ_zero q (by simp [hq, hε_pos n])) p]
        simp only [F_val, proj3_ksLift, norm_ksMap]
      rw [heq_f, integral_comp_ksLift hint_x, smul_eq_mul]
      have hae_m : ∀ᵐ x ∂volume.restrict (ball x₀ r_loc), ∀ m : Fin d,
          W1p.value (w (m :: m :: l)) x = W1p.value (D (m :: m :: l)) x :=
        ae_all_iff.mpr fun m ↦ hw_eq (m :: m :: l)
      have hae_s : ∀ s ∈ tangProperSplits l,
          (W1p.value (w s.2) : _ → ℝ) =ᵐ[volume.restrict (ball x₀ r_loc)] W1p.value (D s.2) :=
        fun s _ ↦ hw_eq s.2
      have hae_s_all : ∀ᵐ x ∂volume.restrict (ball x₀ r_loc), ∀ s ∈ tangProperSplits l,
          W1p.value (w s.2) x = W1p.value (D s.2) x :=
        ae_forall_mem_list (tangProperSplits l) _ _ hae_s
      have hae_x : (fun x ↦ ‖proj3 x‖⁻¹ • (4 * ‖proj3 x‖ *
          ((∑ m : Fin d, W1p.value (w (m :: m :: l)) x) -
            ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 x * W1p.value (w s.2) x).sum) * φ x)) =ᵐ[volume]
          (ball x₀ r_loc).indicator (fun x ↦ 4 * (((∑ m : Fin d, W1p.value (D (m :: m :: l)) x) -
            ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 x * W1p.value (D s.2) x).sum) * φ x)) := by
        filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp hae_m,
          (ae_restrict_iff' isOpen_ball.measurableSet).mp hae_s_all, hae_nz] with x hxm hxs hx0
        have hp : 0 < ‖proj3 x‖ := norm_pos_iff.mpr hx0
        by_cases hx_mem : x ∈ ball x₀ r_loc
        · rw [indicator_of_mem hx_mem, smul_eq_mul]
          have hsum_m : (∑ m : Fin d, W1p.value (w (m :: m :: l)) x) =
              ∑ m : Fin d, W1p.value (D (m :: m :: l)) x :=
            Finset.sum_congr rfl fun m _ ↦ hxm hx_mem m
          have hsum_s : ((tangProperSplits l).map fun s ↦
              tangDeriv W s.1 x * W1p.value (w s.2) x).sum =
              ((tangProperSplits l).map fun s ↦
                tangDeriv W s.1 x * W1p.value (D s.2) x).sum :=
            list_map_sum_congr _ _ _ fun s hs ↦ by rw [hxs hx_mem s hs]
          rw [hsum_m, hsum_s]; field_simp [hp.ne']
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx_mem (hφ_sub h))
          rw [indicator_of_notMem hx_mem, hφ0]; simp
      rw [integral_congr_ae hae_x, integral_indicator isOpen_ball.measurableSet,
        integral_const_mul, ← mul_assoc, show (Real.pi / 4) * 4 = Real.pi by ring]
    dsimp only [Φ] at hgrad_lift hpot_lift hrhs_lift
    rw [hgrad_lift, hpot_lift, hrhs_lift, ← mul_add]
    exact h_loc
  -- Pass `n → ∞` in `h_cut_eq n`.
  have hL_grad_tend : Tendsto (fun n ↦
      ∫ p, ⟪F_zgrad p, proj4 (∇ (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg q) p)⟫_ℝ)
      atTop (𝓝 (∫ p in ball p₀ δ, ⟪F_zgrad p, proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ)) := by
    have havg_eq : ∫ p in ball p₀ δ, ⟪F_zgrad p, proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ =
        ∫ p, ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ := by
      rw [← setIntegral_inner_proj4_gradient_ksAvg hp₀ hfz_mem hfz_rot Ψ.contDiff
        Ψ.hasCompactSupport]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
      have hev : Ψ_avg =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (hΨ_avg_sub h))
      have hgr0 : ∇ Ψ_avg p = 0 := TauCeti.gradient_eq_zero_iff.mpr (by rw [hev.fderiv_eq]; simp)
      rw [hgr0, ← proj4CLM_apply, map_zero, inner_zero_right]
    rw [havg_eq]
    have hgrad_split : ∀ n p, ⟪F_zgrad p, proj4 (∇ (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) *
        Ψ_avg q) p)⟫_ℝ =
        (1 - radialCutoff4 (ε n) (proj4 p)) * ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ -
          ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ := fun n p ↦ by
      have h1 : ContDiff ℝ ∞ (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) :=
        contDiff_const.sub (contDiff_radialCutoff4.comp (proj4CLM d).contDiff)
      have hfd1 := (h1.differentiable (by simp) p).hasFDerivAt
      have hfd2 := (hΨ_avg_cd.differentiable (by simp) p).hasFDerivAt
      have hgr_prod : ∇ (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg q) p =
          (1 - radialCutoff4 (ε n) (proj4 p)) • ∇ Ψ_avg p +
            Ψ_avg p • ∇ (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) p := by
        apply ext_inner_right ℝ; intro v
        rw [inner_gradient_left,
          show (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg q) =
            (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg from rfl,
          (hfd1.mul hfd2).fderiv]
        simp only [smul_apply, add_apply, smul_eq_mul, inner_add_left, inner_smul_left,
          ← inner_gradient_left, starRingEnd_apply, star_trivial]
      have hgr_cut : proj4 (∇ (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) p) =
          -∇ (radialCutoff4 (ε n)) (proj4 p) := by
        apply ext_inner_right ℝ; intro z
        rw [inner_neg_left]
        have hcomp : HasFDerivAt (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q))
            (-(fderiv ℝ (radialCutoff4 (ε n)) (proj4 p)).comp (proj4CLM d)) p :=
          ((contDiff_radialCutoff4.differentiable (by simp) _).hasFDerivAt.comp p
            (proj4CLM d).hasFDerivAt).const_sub 1
        have hleft : ⟪proj4 (∇ (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) p), z⟫_ℝ =
            ⟪∇ (fun q ↦ 1 - radialCutoff4 (ε n) (proj4 q)) p, pair4d z 0⟫_ℝ := by
          rw [inner_pair4d_right, inner_zero_right, add_zero]
        rw [hleft, inner_gradient_left, hcomp.fderiv]
        simp only [neg_apply, ContinuousLinearMap.comp_apply, proj4CLM_apply,
          proj4_pair4d, inner_gradient_left]
      rw [hgr_prod, ← proj4CLM_apply, map_add, map_smul, map_smul, proj4CLM_apply,
        proj4CLM_apply, hgr_cut, smul_neg, inner_add_right, inner_smul_right, inner_neg_right]
      ring
    have h_main_int : Integrable (fun p ↦ ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ) volume := by
      have hgrc : Continuous (∇ Ψ_avg) := hΨ_avg_cd.continuous_gradient (by simp)
      have h2_all : MemLp (fun p ↦ (proj4CLM d) (∇ Ψ_avg p)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
        ((proj4CLM d).continuous.comp hgrc).memLp_of_hasCompactSupport
          (hΨ_avg_cs.gradient.comp_left (map_zero (proj4CLM d)))
      have h2 : MemLp (fun p ↦ proj4 (∇ Ψ_avg p)) 2 volume := by
        simpa only [proj4CLM_apply] using h2_all
      exact hfz_mem_all.integrable_inner h2
    have h_main_tend := tendsto_one_sub_radialCutoff4_mul
      (g := fun _ ↦ (1 : ℝ)) (by simpa using h_main_int) h_main_int.aestronglyMeasurable
      aestronglyMeasurable_const
    simp only [mul_one] at h_main_tend
    obtain ⟨h_cut_int, h_err_tend⟩ := ksLift_weakPDE_err_tend hfz_mem_all hΨ_avg_cd hΨ_avg_cs
      hΨ_avg_sub hε_pos
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
    have h_eq_split : ∀ n,
        ∫ p, ⟪F_zgrad p, proj4 (∇ (fun q ↦ (1 - radialCutoff4 (ε n) (proj4 q)) * Ψ_avg q) p)⟫_ℝ =
          (∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) * ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ) -
            ∫ p, ⟪F_zgrad p, Ψ_avg p • ∇ (radialCutoff4 (ε n)) (proj4 p)⟫_ℝ := fun n ↦ by
      have h1 : Integrable (fun p ↦ (1 - radialCutoff4 (ε n) (proj4 p)) *
          ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ) volume := by
        refine h_main_int.bdd_mul (c := 1) ?_ (ae_of_all _ fun p ↦ ?_)
        · exact (continuous_const.sub (contDiff_radialCutoff4.continuous.comp
            (proj4CLM d).continuous)).aestronglyMeasurable
        · have hc := radialCutoff4_mem_Icc (ε n) (proj4 p)
          simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [← integral_sub h1 (h_cut_int n)]
      exact integral_congr_ae (ae_of_all _ (hgrad_split n))
    refine Tendsto.congr (fun n ↦ (h_eq_split n).symm) ?_
    rw [← sub_zero (∫ p, ⟪F_zgrad p, proj4 (∇ Ψ_avg p)⟫_ℝ)]
    exact h_main_tend.sub h_err_tend
  have hL_pot_tend : Tendsto (fun n ↦
      ∫ p, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p *
        ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p)) atTop
      (𝓝 (∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) *
        F_val l p * Ψ p)) := by
    let f_pot : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
      fun p ↦ (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * Ψ_avg p
    have hf_cont : Continuous f_pot := by
      rw [continuous_iff_continuousAt]; intro p
      by_cases hp : p ∈ ball p₀ δ
      · have hns : Continuous fun q : EuclideanSpace ℝ (Fin (4 + d)) ↦ ‖proj4 q‖ ^ 2 :=
          ((proj4CLM d).continuous.norm).pow 2
        have hc1 : ContinuousAt (fun q ↦ 4 * c + 4 * ‖proj4 q‖ ^ 2 * W (ksLift q)) p :=
          continuousAt_const.add ((continuousAt_const.mul hns.continuousAt).mul
            (hW_ball.continuousAt (isOpen_ball.mem_nhds hp)))
        exact hc1.mul hΨ_avg_cd.continuous.continuousAt
      · have hev : f_pot =ᶠ[𝓝 p] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hp (hΨ_avg_sub h))] with
            q hq
          exact mul_eq_zero_of_right _ (by simpa using hq)
        exact continuousAt_const.congr hev.symm
    have hf_mem : MemLp f_pot 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
      hf_cont.memLp_of_hasCompactSupport hΨ_avg_cs.mul_left
    have hf_int : Integrable (fun p ↦ f_pot p * F_val l p) volume :=
      hf_mem.integrable_mul (hfv_all l)
    have h_t := tendsto_one_sub_radialCutoff4_mul hf_int hf_cont.aestronglyMeasurable
      (hfv_all l).aestronglyMeasurable
    have h_congr : ∀ n, ∫ p, (1 - radialCutoff4 (ε n) (proj4 p)) * f_pot p * F_val l p =
        ∫ p, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p *
          ((1 - radialCutoff4 (ε n) (proj4 p)) * Ψ_avg p) := fun n ↦
      integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [f_pot]; ring)
    have h_lim_eq : ∫ p, f_pot p * F_val l p =
        ∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p * Ψ p := by
      let u_pot : EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
        fun p ↦ (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p
      have hu_mem : MemLp u_pot 2 (volume.restrict (ball p₀ δ)) := by
        have hc4 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2)
            (closedBall p₀ δ) :=
          (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).continuousOn
        have hc_coeff : ContinuousOn (fun p ↦ 4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p))
            (closedBall p₀ δ) :=
          continuousOn_const.add (hc4.mul hW_cl)
        exact memLp_mul_of_continuousOn_closedBall hc_coeff (hfv_mem l)
      have hu_rot : ∀ θ p, u_pot (ksLiftRot θ p) = u_pot p := fun θ p ↦ by
        simp only [u_pot, proj4_ksLiftRot, norm_ksRot, ksLift_ksLiftRot, hfv_rot]
      have havg := integral_ksAvg_mul_eq hp₀ Ψ.contDiff.continuous Ψ.hasCompactSupport
        Ψ.tsupport_subset hu_mem hu_rot
      have hres_lhs : ∫ p, f_pot p * F_val l p = ∫ p, Ψ_avg p * u_pot p :=
        integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [f_pot, u_pot]; ring)
      have hres_rhs : ∫ p, (Ψ : _ → ℝ) p * u_pot p =
          ∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p * Ψ p := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball p₀ δ) fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (Ψ.tsupport_subset h)), zero_mul]]
        exact setIntegral_congr_ae measurableSet_ball (ae_of_all _ fun p _ ↦ by
          dsimp only [u_pot]; ring)
      rw [hres_lhs, havg, hres_rhs]
    rw [h_lim_eq] at h_t
    exact h_t.congr h_congr
  have hR_tend := ksLift_weakPDE_R_tend hp₀ htW_cl htW_ball F_val hfv_all hfv_mem hfv_rot Ψ
    rfl hΨ_avg_cd hΨ_avg_cs hΨ_avg_sub (fun _ ↦ rfl) l
  have h_z_lim := tendsto_nhds_unique ((hL_grad_tend.add hL_pot_tend).congr fun n ↦ h_cut_eq n)
    hR_tend
  -- Replace `F_zgrad`, `F_val` by `W1p.gradient (v l)`, `W1p.value (v l)` and add `hY_ibp`.
  have hz_eq : ∫ p in ball p₀ δ, ⟪proj4 (W1p.gradient (v l) p), proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ =
      ∫ p in ball p₀ δ, ⟪F_zgrad p, proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hv_grad l] with p hp
    rw [hp, proj4_pair4d]
  have hpot_eq : ∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) *
      W1p.value (v l) p * Ψ p =
      ∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * F_val l p * Ψ p := by
    refine integral_congr_ae ?_
    filter_upwards [hv_val l] with p hp
    rw [hp]
  have hrhs_eq :
      ∫ p in ball p₀ δ, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) *
          W1p.value (v s.2) p).sum) * Ψ p =
      ∫ p in ball p₀ δ, 4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, F_val (m :: m :: l) p) -
        ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) * F_val s.2 p).sum) * Ψ p := by
    have hm_ae : ∀ᵐ p ∂volume.restrict (ball p₀ δ), ∀ m : Fin d,
        W1p.value (v (m :: m :: l)) p = F_val (m :: m :: l) p :=
      ae_all_iff.mpr fun m ↦ hv_val (m :: m :: l)
    have hs_ae : ∀ s ∈ tangProperSplits l,
        (W1p.value (v s.2) : _ → ℝ) =ᵐ[volume.restrict (ball p₀ δ)] F_val s.2 :=
      fun s _ ↦ hv_val s.2
    have hs_ae_all : ∀ᵐ p ∂volume.restrict (ball p₀ δ), ∀ s ∈ tangProperSplits l,
        W1p.value (v s.2) p = F_val s.2 p :=
      ae_forall_mem_list (tangProperSplits l) _ _ hs_ae
    refine integral_congr_ae ?_
    filter_upwards [hm_ae, hs_ae_all] with p hpm hps
    congr 3
    · refine Finset.sum_congr rfl fun m _ ↦ hpm m
    · exact list_map_sum_congr _ _ _ fun s hs ↦ by rw [hps s hs]
  have hsplit_v : ∫ p in ball p₀ δ, ⟪W1p.gradient (v l) p, ∇ (Ψ : _ → ℝ) p⟫_ℝ =
      (∫ p in ball p₀ δ, ⟪proj4 (W1p.gradient (v l) p), proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ) +
        ∫ p in ball p₀ δ, ⟪projY4 (W1p.gradient (v l) p), projY4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ := by
    have hgradΨ_c : Continuous (∇ (Ψ : _ → ℝ)) :=
      Ψ.contDiff.continuous_gradient (by simp)
    have h1 : IntegrableOn (fun p ↦ ⟪proj4 (W1p.gradient (v l) p),
        proj4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ) (ball p₀ δ) volume := by
      have hm1 : MemLp (fun p ↦ proj4 (W1p.gradient (v l) p)) 2 (volume.restrict (ball p₀ δ)) := by
        have h := (proj4CLM d).comp_memLp' (Lp.memLp (W1p.gradient (v l)))
        change MemLp (fun p ↦ (proj4CLM d) (W1p.gradient (v l) p)) 2
          (volume.restrict (ball p₀ δ)) at h
        simpa only [Function.comp_def, proj4CLM_apply] using h
      have hm2_all : MemLp (fun p ↦ (proj4CLM d) (∇ (Ψ : _ → ℝ) p)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
        ((proj4CLM d).continuous.comp hgradΨ_c).memLp_of_hasCompactSupport
          (Ψ.hasCompactSupport.gradient.comp_left (map_zero (proj4CLM d)))
      have hm2 : MemLp (fun p ↦ proj4 (∇ (Ψ : _ → ℝ) p)) 2 (volume.restrict (ball p₀ δ)) := by
        simpa only [proj4CLM_apply] using hm2_all.restrict _
      exact hm1.integrable_inner hm2
    have h2 : IntegrableOn (fun p ↦ ⟪projY4 (W1p.gradient (v l) p),
        projY4 (∇ (Ψ : _ → ℝ) p)⟫_ℝ) (ball p₀ δ) volume := by
      have hm1 : MemLp (fun p ↦ projY4 (W1p.gradient (v l) p)) 2
          (volume.restrict (ball p₀ δ)) := by
        have h := (projY4CLM d).comp_memLp' (Lp.memLp (W1p.gradient (v l)))
        change MemLp (fun p ↦ (projY4CLM d) (W1p.gradient (v l) p)) 2
          (volume.restrict (ball p₀ δ)) at h
        simpa only [Function.comp_def, projY4CLM_apply] using h
      have hm2_all : MemLp (fun p ↦ (projY4CLM d) (∇ (Ψ : _ → ℝ) p)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
        ((projY4CLM d).continuous.comp hgradΨ_c).memLp_of_hasCompactSupport
          (Ψ.hasCompactSupport.gradient.comp_left (map_zero (projY4CLM d)))
      have hm2 : MemLp (fun p ↦ projY4 (∇ (Ψ : _ → ℝ) p)) 2 (volume.restrict (ball p₀ δ)) := by
        simpa only [projY4CLM_apply] using hm2_all.restrict _
      exact hm1.integrable_inner hm2
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_ball fun p _ ↦ ?_
    rw [← (split4dEquiv d).inner_map_map]
    change ⟪WithLp.toLp 2 (proj4 (W1p.gradient (v l) p), projY4 (W1p.gradient (v l) p)),
      WithLp.toLp 2 (proj4 (∇ (Ψ : _ → ℝ) p), projY4 (∇ (Ψ : _ → ℝ) p))⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
  have hΨ_mem_all : MemLp (Ψ : _ → ℝ) 2 (volume : Measure (EuclideanSpace ℝ (Fin (4 + d)))) :=
    Ψ.contDiff.continuous.memLp_of_hasCompactSupport Ψ.hasCompactSupport
  have hΨ_mem : MemLp (Ψ : _ → ℝ) 2 (volume.restrict (ball p₀ δ)) := hΨ_mem_all.restrict _
  have hint_m_v : IntegrableOn (fun p ↦ (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) * Ψ p)
      (ball p₀ δ) volume :=
    (memLp_finset_sum fun m _ ↦ Lp.memLp (W1p.value (v (m :: m :: l)))).integrable_mul hΨ_mem
  have hint_pot_v : IntegrableOn (fun p ↦ (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) *
      W1p.value (v l) p * Ψ p) (ball p₀ δ) volume := by
    have hc4 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2)
        (closedBall p₀ δ) :=
      (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).continuousOn
    have hc : ContinuousOn (fun p ↦ 4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) (closedBall p₀ δ) :=
      continuousOn_const.add (hc4.mul hW_cl)
    exact (memLp_mul_of_continuousOn_closedBall hc (Lp.memLp (W1p.value (v l)))).integrable_mul
      hΨ_mem
  have hint_rhs_v : IntegrableOn (fun p ↦ 4 * ‖proj4 p‖ ^ 2 *
      ((∑ m : Fin d, W1p.value (v (m :: m :: l)) p) - ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum) * Ψ p) (ball p₀ δ) volume := by
    have hc4 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (4 + d)) ↦ 4 * ‖proj4 p‖ ^ 2)
        (closedBall p₀ δ) :=
      (continuous_const.mul ((proj4CLM d).continuous.norm.pow 2)).continuousOn
    have hm : MemLp (fun p ↦ ∑ m : Fin d, W1p.value (v (m :: m :: l)) p) 2
        (volume.restrict (ball p₀ δ)) :=
      memLp_finset_sum fun m _ ↦ Lp.memLp (W1p.value (v (m :: m :: l)))
    have hs : MemLp (fun p ↦ ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum) 2 (volume.restrict (ball p₀ δ)) := by
      have hlist : ∀ s ∈ tangProperSplits l, MemLp (fun p ↦ tangDeriv W s.1 (ksLift p) *
          W1p.value (v s.2) p) 2 (volume.restrict (ball p₀ δ)) := fun s _ ↦
        memLp_mul_of_continuousOn_closedBall (htW_cl s.1) (Lp.memLp (W1p.value (v s.2)))
      clear * - hlist
      generalize tangProperSplits l = L at hlist ⊢
      induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact (hlist s (List.mem_cons_self ..)).add
            (ihL fun t ht ↦ hlist t (List.mem_cons_of_mem s ht))
    exact (memLp_mul_of_continuousOn_closedBall hc4 (hm.sub hs)).integrable_mul hΨ_mem
  rw [hsplit_v, hz_eq, hY_ibp]
  have hz_v := h_z_lim
  rw [← hpot_eq, ← hrhs_eq] at hz_v
  have hcombine : (∫ p in ball p₀ δ, 4 * ‖proj4 p‖ ^ 2 *
      ((∑ m : Fin d, W1p.value (v (m :: m :: l)) p) - ((tangProperSplits l).map fun s ↦
        tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum) * Ψ p) -
      (∫ p in ball p₀ δ, (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) *
        W1p.value (v l) p * Ψ p) -
      ∫ p in ball p₀ δ, (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) * Ψ p =
      ∫ p in ball p₀ δ, ((4 * ‖proj4 p‖ ^ 2 - 1) * (∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
        4 * ‖proj4 p‖ ^ 2 * ((tangProperSplits l).map fun s ↦
          tangDeriv W s.1 (ksLift p) * W1p.value (v s.2) p).sum -
        (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p) * Ψ p := by
    rw [← integral_sub hint_rhs_v hint_pot_v]
    have hint12 : IntegrableOn (fun p ↦
        4 * ‖proj4 p‖ ^ 2 * ((∑ m : Fin d, W1p.value (v (m :: m :: l)) p) -
          ((tangProperSplits l).map fun s ↦ tangDeriv W s.1 (ksLift p) *
            W1p.value (v s.2) p).sum) * Ψ p -
        (4 * c + 4 * ‖proj4 p‖ ^ 2 * W (ksLift p)) * W1p.value (v l) p * Ψ p)
        (ball p₀ δ) volume := hint_rhs_v.sub hint_pot_v
    rw [← integral_sub hint12 hint_m_v]
    refine setIntegral_congr_fun measurableSet_ball fun p _ ↦ ?_
    ring
  linarith

end KSWeakPDE

end CoulombEigenfunction
