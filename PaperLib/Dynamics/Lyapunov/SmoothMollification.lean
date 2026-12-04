module

public import PaperLib.Dynamics.Lyapunov.MasseraLyapunov
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Local Smooth Mollification of Massera's Lyapunov Function on Compact Sets

This module constructs `C^∞` strict Lyapunov approximations to Massera's locally Lipschitz
Lyapunov function (`ODE.locallyLipschitzMassera`) on compact subsets of
`EuclideanSpace ℝ (Fin n) \ {0}` by short-time flow averaging followed by convolution with a
radial `C^∞` bump function.

## Main declarations

- `ODE.exists_smooth_lyapunov_on_compact`: for any compact set `K` not containing the origin and
  any `ε > 0`, there exists `V : EuclideanSpace ℝ (Fin n) → ℝ` of class `C^∞` within `ε` of
  `ODE.locallyLipschitzMassera` on `K` and satisfying `⟪gradient V x, g x⟫_ℝ < 0` on `K`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace NNReal RealInnerProductSpace Topology

namespace ODE

section SmoothMollification

variable {n : ℕ}

private lemma flow_shift_perturbation_bound
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) {R : ℝ} :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ h ∈ Icc (0 : ℝ) 1,
            ‖(boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ x h - y) -
              boundedLipschitzFlow g hg_lip ⟨1, zero_le_one, hg_bdd⟩ (x - y) h‖ ≤
              C_p * h * ‖y‖ := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  let U := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 3)
  obtain ⟨C_g, hC_g⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 3)).exists_bound_of_continuousOn
      (hg1.continuous_fderiv one_ne_zero).continuousOn
  let L_g : ℝ≥0 := ⟨max C_g 0, le_max_right C_g 0⟩
  have hL_g : LipschitzOnWith L_g g U :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ (hg1.differentiable one_ne_zero).differentiableAt)
      (fun z hz ↦ by
        have hle : ‖fderiv ℝ g z‖ ≤ (L_g : ℝ) := (hC_g z hz).trans (le_max_left C_g 0)
        exact_mod_cast hle)
      (convex_closedBall 0 (R + 3))
  refine ⟨(L_g : ℝ) * Real.exp (L_g : ℝ), by positivity, fun x hx y hy h hh ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hstay_α : ∀ t ∈ Icc (0 : ℝ) 1, Φ x t - y ∈ U ∧ Φ x t ∈ U := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right]
    have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 t
    rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg ht.1, one_mul] at hdisp
    have h1 : ‖Φ x t‖ ≤ R + 1 := by
      calc ‖Φ x t‖ = ‖(Φ x t - x) + x‖ := by abel_nf
        _ ≤ ‖Φ x t - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ t + R := add_le_add hdisp hx
        _ ≤ R + 1 := by linarith [ht.2]
    refine ⟨?_, by linarith⟩
    calc ‖Φ x t - y‖ ≤ ‖Φ x t‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ (R + 1) + 1 := add_le_add h1 hy
      _ ≤ R + 3 := by linarith
  have hstay_β : ∀ t ∈ Icc (0 : ℝ) 1, Φ (x - y) t ∈ U := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd (x - y) 0 t
    rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg ht.1, one_mul] at hdisp
    have hxy : ‖x - y‖ ≤ R + 1 := (norm_sub_le x y).trans (by linarith)
    calc ‖Φ (x - y) t‖ = ‖(Φ (x - y) t - (x - y)) + (x - y)‖ := by abel_nf
      _ ≤ ‖Φ (x - y) t - (x - y)‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ t + (R + 1) := add_le_add hdisp hxy
      _ ≤ R + 3 := by linarith [ht.2]
  suffices heps : ∀ ε : ℝ, 0 < ε →
      ‖(Φ x h - y) - Φ (x - y) h‖ ≤ Real.exp ((L_g : ℝ) * h) * (ε + (L_g : ℝ) * ‖y‖ * h) by
    have hlim : Tendsto (fun m : ℕ ↦ Real.exp ((L_g : ℝ) * h) *
        (1 / ((m : ℝ) + 1) + (L_g : ℝ) * ‖y‖ * h)) atTop
        (𝓝 (Real.exp ((L_g : ℝ) * h) * (0 + (L_g : ℝ) * ‖y‖ * h))) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat.add tendsto_const_nhds)
    have hbound := ge_of_tendsto' hlim fun m ↦ heps (1 / ((m : ℝ) + 1)) (by positivity)
    rw [zero_add] at hbound
    have hexp_le : Real.exp ((L_g : ℝ) * h) ≤ Real.exp (L_g : ℝ) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hh.2 L_g.coe_nonneg).trans_eq (mul_one _))
    calc ‖(Φ x h - y) - Φ (x - y) h‖
        ≤ Real.exp ((L_g : ℝ) * h) * ((L_g : ℝ) * ‖y‖ * h) := hbound
      _ ≤ Real.exp (L_g : ℝ) * ((L_g : ℝ) * ‖y‖ * h) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (mul_nonneg L_g.coe_nonneg (norm_nonneg y)) hh.1)
      _ = (L_g : ℝ) * Real.exp (L_g : ℝ) * h * ‖y‖ := by ring
  intro ε hε
  let d : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (Φ x t - y) - Φ (x - y) t
  let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (‖d t‖ ^ 2 + ε ^ 2)
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(L_g : ℝ) * t) * ψ t - (L_g : ℝ) * ‖y‖ * t
  have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hd_deriv : ∀ t : ℝ, HasDerivAt d (g (Φ x t) - g (Φ (x - y) t)) t := fun t ↦
    ((hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x t).sub_const y).sub
      (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' (x - y) t)
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ / ψ t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ ‖d s‖ ^ 2 + ε ^ 2)
        ((2 : ℝ) * ⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ) t := by
      have h1 := ((hd_deriv t).norm_sq).add_const (ε ^ 2)
      refine h1.congr_deriv ?_
      simp [real_inner_comm]
    have hrt := hsq.sqrt (by positivity)
    refine hrt.congr_deriv ?_
    dsimp only [ψ]
    field_simp [(hψ_pos t).ne']
  have hφ_anti : AntitoneOn φ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun t ↦ Real.exp (-(L_g : ℝ) * t) *
        (⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ / ψ t - (L_g : ℝ) * ψ t) - (L_g : ℝ) * ‖y‖)
      (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_iff_continuousAt.mpr fun s ↦ (hψ_deriv s).continuousAt)).sub
        (continuous_const.mul continuous_id)).continuousWithinAt
    · have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(L_g : ℝ) * s))
          (-(L_g : ℝ) * Real.exp (-(L_g : ℝ) * t)) t := by
        have h1 := (Real.hasDerivAt_exp (-(L_g : ℝ) * t)).comp t
          ((hasDerivAt_id t).const_mul (-(L_g : ℝ)))
        refine h1.congr_deriv ?_
        simp only [mul_one]
        ring
      have hlin : HasDerivAt (fun s : ℝ ↦ (L_g : ℝ) * ‖y‖ * s) ((L_g : ℝ) * ‖y‖) t := by
        simpa using (hasDerivAt_id t).const_mul ((L_g : ℝ) * ‖y‖)
      exact (((he.mul (hψ_deriv t)).sub hlin).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hd_le_ψ : ‖d t‖ ≤ ψ t := by
        calc ‖d t‖ = Real.sqrt (‖d t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ ψ t := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hlip_step : ‖g (Φ x t) - g (Φ (x - y) t)‖ ≤ (L_g : ℝ) * ‖y‖ + (L_g : ℝ) * ψ t := by
        have h1 : ‖g (Φ x t) - g (Φ x t - y)‖ ≤ (L_g : ℝ) * ‖y‖ := by
          have hl := hL_g.dist_le_mul (Φ x t) (hstay_α t ht').2 (Φ x t - y) (hstay_α t ht').1
          simpa [dist_eq_norm] using hl
        have h2 : ‖g (Φ x t - y) - g (Φ (x - y) t)‖ ≤ (L_g : ℝ) * ‖d t‖ := by
          have hl := hL_g.dist_le_mul (Φ x t - y) (hstay_α t ht').1
            (Φ (x - y) t) (hstay_β t ht')
          simpa [dist_eq_norm, d] using hl
        calc ‖g (Φ x t) - g (Φ (x - y) t)‖
            ≤ ‖g (Φ x t) - g (Φ x t - y)‖ + ‖g (Φ x t - y) - g (Φ (x - y) t)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (L_g : ℝ) * ‖y‖ + (L_g : ℝ) * ‖d t‖ := add_le_add h1 h2
          _ ≤ (L_g : ℝ) * ‖y‖ + (L_g : ℝ) * ψ t := by gcongr
      have hcs : ⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ / ψ t ≤
          ‖g (Φ x t) - g (Φ (x - y) t)‖ := by
        rw [div_le_iff₀ (hψ_pos t)]
        calc ⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ
            ≤ ‖d t‖ * ‖g (Φ x t) - g (Φ (x - y) t)‖ := real_inner_le_norm _ _
          _ ≤ ψ t * ‖g (Φ x t) - g (Φ (x - y) t)‖ :=
              mul_le_mul_of_nonneg_right hd_le_ψ (norm_nonneg _)
          _ = ‖g (Φ x t) - g (Φ (x - y) t)‖ * ψ t := mul_comm _ _
      have hexp_le1 : Real.exp (-(L_g : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L_g.coe_nonneg, ht'.1])
      have hexp_nn : 0 ≤ Real.exp (-(L_g : ℝ) * t) := (Real.exp_pos _).le
      have hbrack : ⟪d t, g (Φ x t) - g (Φ (x - y) t)⟫_ℝ / ψ t - (L_g : ℝ) * ψ t ≤
          (L_g : ℝ) * ‖y‖ := by linarith
      nlinarith [show 0 ≤ (L_g : ℝ) * ‖y‖ by positivity]
  have hφ_le : φ h ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ hh hh.1
  have hφ0 : φ 0 = ε := by
    have hd0 : d 0 = 0 := by simp [d, Φ, boundedLipschitzFlow_zero]
    simp [φ, ψ, hd0, Real.sqrt_sq hε.le]
  rw [hφ0] at hφ_le
  have hψh : Real.exp (-(L_g : ℝ) * h) * ψ h ≤ ε + (L_g : ℝ) * ‖y‖ * h := by
    dsimp only [φ] at hφ_le
    linarith
  have hd_le_ψh : ‖d h‖ ≤ ψ h := by
    calc ‖d h‖ = Real.sqrt (‖d h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ ψ h := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hexp_mul : Real.exp ((L_g : ℝ) * h) * Real.exp (-(L_g : ℝ) * h) = 1 := by
    rw [← Real.exp_add]
    have hzero : (L_g : ℝ) * h + -(L_g : ℝ) * h = 0 := by ring
    rw [hzero, Real.exp_zero]
  calc ‖d h‖ ≤ ψ h := hd_le_ψh
    _ = Real.exp ((L_g : ℝ) * h) * (Real.exp (-(L_g : ℝ) * h) * ψ h) := by
        rw [← mul_assoc, hexp_mul, one_mul]
    _ ≤ Real.exp ((L_g : ℝ) * h) * (ε + (L_g : ℝ) * ‖y‖ * h) :=
        mul_le_mul_of_nonneg_left hψh (Real.exp_pos _).le

theorem exists_smooth_lyapunov_on_compact
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg1 : ContDiff ℝ 1 g)
    (hg_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r))
    (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (hgas : IsForwardCompleteGAS g 0)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_zero : (0 : _) ∉ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ V ∧
      (∀ x ∈ K, |V x - locallyLipschitzMassera hg1 hg_lip hg_bdd hgas x| ≤ ε) ∧
      (∀ x ∈ K, ⟪gradient V x, g x⟫_ℝ < 0) := by
  let hg_bdd' : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := ⟨1, zero_le_one, hg_bdd⟩
  let Φ := boundedLipschitzFlow g hg_lip hg_bdd'
  let W := locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨fun _ ↦ 0, contDiff_const, by simp, by simp⟩
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
  let r_min : ℝ := ‖x_min‖
  have hr_min : 0 < r_min := norm_pos_iff.mpr fun h0 ↦ hK_zero (h0 ▸ hx_min_mem)
  let R_max : ℝ := max ‖x_max‖ 1
  have hR_max : 1 ≤ R_max := le_max_right _ _
  have hK_ann : ∀ x ∈ K, r_min ≤ ‖x‖ ∧ ‖x‖ ≤ R_max := fun x hx ↦
    ⟨hx_min hx, (hx_max hx).trans (le_max_left _ _)⟩
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (r_min / 8) (by positivity)
  have hk₀_pow : (1 / 2 : ℝ) ^ (k₀ + 1) < r_min / 8 := by
    have h1 := hk₀ (k₀ + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  let m_big : ℕ := ⌈R_max⌉₊ + 5
  have hm_big_ge : R_max + 3 ≤ (m_big : ℝ) := by
    have hceil : R_max ≤ (⌈R_max⌉₊ : ℝ) := Nat.le_ceil R_max
    have hcast : ((⌈R_max⌉₊ + 5 : ℕ) : ℝ) = (⌈R_max⌉₊ : ℝ) + 5 := by push_cast; ring
    dsimp only [m_big]
    linarith
  obtain ⟨L_W, hL_W⟩ := exists_lipschitzOnWith_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas m_big
  let T₀ : ℝ := min (min (1 / 2 : ℝ) (r_min / 8)) (ε / (2 * ((L_W : ℝ) + 1)))
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_half : T₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hT₀_rmin : T₀ ≤ r_min / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hT₀_eps : T₀ ≤ ε / (2 * ((L_W : ℝ) + 1)) := min_le_right _ _
  let η : ℝ := masseraLayerCoeff hg1 hg_lip hg_bdd hgas k₀ * (r_min / 2)
  have hη_pos : 0 < η := mul_pos (masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k₀) (half_pos hr_min)
  let Wtilde : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / T₀) * ∫ s in (0 : ℝ)..T₀, W (Φ z s)
  have hW_cont := continuous_locallyLipschitzMassera hg1 hg_lip hg_bdd hgas
  have hΦ_joint_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ p.1 p.2) :=
    continuous_boundedLipschitzFlow g hg_lip hg_bdd'
  have hWtilde_cont : Continuous Wtilde := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hcomp_b : IsCompact ((Metric.closedBall z₀ 1) ×ˢ Icc (0 : ℝ) T₀) :=
      (isCompact_closedBall z₀ 1).prod isCompact_Icc
    obtain ⟨M_b, hM_b⟩ := hcomp_b.exists_bound_of_continuousOn
      (hW_cont.comp hΦ_joint_cont).continuousOn
    have h1 : ContinuousAt (fun z ↦ ∫ s in (0 : ℝ)..T₀, W (Φ z s)) z₀ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ ↦ max M_b 0) ?_ ?_ ?_ ?_
      · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z _
        exact (hW_cont.comp
          (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
        filter_upwards with s hs
        rw [uIoc_of_le hT₀_pos.le] at hs
        have hmem : (z, s) ∈ (Metric.closedBall z₀ 1) ×ˢ Icc (0 : ℝ) T₀ :=
          ⟨Metric.ball_subset_closedBall hz, ⟨hs.1.le, hs.2⟩⟩
        exact (hM_b (z, s) hmem).trans (le_max_left M_b 0)
      · exact intervalIntegrable_const
      · filter_upwards with s _
        exact (hW_cont.comp
          (hΦ_joint_cont.comp (continuous_id.prodMk continuous_const))).continuousAt
    exact tendsto_const_nhds.mul h1
  have hWtilde_close : ∀ x ∈ K, |Wtilde x - W x| ≤ ε / 2 := by
    intro x hx
    have hx_le : ‖x‖ ≤ R_max := (hK_ann x hx).2
    have hcont_s : Continuous fun s : ℝ ↦ W (Φ x s) - W x :=
      (hW_cont.comp (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).sub
        continuous_const
    have hsub_eq : Wtilde x - W x = (1 / T₀) * ∫ s in (0 : ℝ)..T₀, (W (Φ x s) - W x) := by
      dsimp only [Wtilde]
      rw [intervalIntegral.integral_sub
        (f := fun s : ℝ ↦ W (Φ x s)) (g := fun _ : ℝ ↦ W x)
        ((hW_cont.comp
          (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T₀)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hT₀_pos.ne']
    rw [hsub_eq, abs_mul, abs_of_pos (one_div_pos.mpr hT₀_pos)]
    have hint_le : |∫ s in (0 : ℝ)..T₀, (W (Φ x s) - W x)| ≤
        ∫ s in (0 : ℝ)..T₀, (L_W : ℝ) * T₀ := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s : ℝ ↦ W (Φ x s) - W x) hT₀_pos.le
      refine habs.trans (intervalIntegral.integral_mono_on (μ := volume) hT₀_pos.le
        (hcont_s.norm.intervalIntegrable 0 T₀) intervalIntegrable_const fun s hs ↦ ?_)
      have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 s
      rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp
      have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m_big : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hΦ_mem : Φ x s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m_big : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖Φ x s‖ ≤ ‖Φ x s - x‖ + ‖x‖ := by
              simpa [sub_add_cancel] using norm_add_le (Φ x s - x) x
          _ ≤ s + R_max := add_le_add hdisp hx_le
          _ ≤ (m_big : ℝ) := by linarith [hs.2]
      have hlip := hL_W.dist_le_mul (Φ x s) hΦ_mem x hx_mem
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (hdisp.trans hs.2) L_W.coe_nonneg)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc (1 / T₀) * |∫ s in (0 : ℝ)..T₀, (W (Φ x s) - W x)|
        ≤ (1 / T₀) * (T₀ * ((L_W : ℝ) * T₀)) :=
          mul_le_mul_of_nonneg_left hint_le (one_div_pos.mpr hT₀_pos).le
      _ = (L_W : ℝ) * T₀ := by field_simp [hT₀_pos.ne']
      _ ≤ (L_W : ℝ) * (ε / (2 * ((L_W : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hT₀_eps L_W.coe_nonneg
      _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [L_W.coe_nonneg]
  obtain ⟨C_p, hC_p, hshift⟩ :=
    flow_shift_perturbation_bound hg1 hg_lip hg_bdd (R := R_max + 2)
  have hWtilde_lip : ∃ L_Wt : ℝ≥0,
      LipschitzOnWith L_Wt Wtilde
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2)) := by
    let L_Wt : ℝ≥0 := ⟨(L_W : ℝ) * (1 + C_p + 2 * (m_big : ℝ)) + 1, by positivity⟩
    refine ⟨L_Wt, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    have hcont_diff : Continuous fun s : ℝ ↦ W (Φ z₁ s) - W (Φ z₂ s) :=
      (hW_cont.comp (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).sub
        (hW_cont.comp (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id)))
    have hsub_eq : Wtilde z₁ - Wtilde z₂ =
        (1 / T₀) * ∫ s in (0 : ℝ)..T₀, (W (Φ z₁ s) - W (Φ z₂ s)) := by
      dsimp only [Wtilde]
      rw [← mul_sub, intervalIntegral.integral_sub
        (f := fun s : ℝ ↦ W (Φ z₁ s)) (g := fun s : ℝ ↦ W (Φ z₂ s))
        ((hW_cont.comp
          (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T₀)
        ((hW_cont.comp
          (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T₀)]
    rw [hsub_eq, abs_mul, abs_of_pos (one_div_pos.mpr hT₀_pos)]
    have hstay_mbig : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2),
        ∀ s ∈ Icc (0 : ℝ) T₀,
          Φ z s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (m_big : ℝ) := by
      intro z hz s hs
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd z 0 s
      rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp
      calc ‖Φ z s‖ ≤ ‖Φ z s - z‖ + ‖z‖ := by
            simpa [sub_add_cancel] using norm_add_le (Φ z s - z) z
        _ ≤ s + (R_max + 2) := add_le_add hdisp hz
        _ ≤ (m_big : ℝ) := by linarith [hs.2]
    have hint_le : |∫ s in (0 : ℝ)..T₀, (W (Φ z₁ s) - W (Φ z₂ s))| ≤
        ∫ s in (0 : ℝ)..T₀, (L_Wt : ℝ) * ‖z₁ - z₂‖ := by
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hT₀_pos.le).trans
        (intervalIntegral.integral_mono_on (μ := volume) hT₀_pos.le
          (hcont_diff.norm.intervalIntegrable 0 T₀) intervalIntegrable_const fun s hs ↦ ?_)
      have hlip := hL_W.dist_le_mul (Φ z₁ s) (hstay_mbig z₁ hz₁ s hs)
        (Φ z₂ s) (hstay_mbig z₂ hz₂ s hs)
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hflow_lip : ‖Φ z₁ s - Φ z₂ s‖ ≤ (1 + C_p + 2 * (m_big : ℝ)) * ‖z₁ - z₂‖ := by
        rcases le_or_gt ‖z₁ - z₂‖ 1 with hsmall | hlarge
        · have hy_mem : z₁ - z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rwa [Metric.mem_closedBall, dist_zero_right]
          have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hT₀_half.trans (by norm_num))⟩
          have hsh := hshift z₁ hz₁ (z₁ - z₂) hy_mem s hs_mem
          rw [sub_sub_cancel] at hsh
          calc ‖Φ z₁ s - Φ z₂ s‖
              = ‖(z₁ - z₂) + ((Φ z₁ s - (z₁ - z₂)) - Φ z₂ s)‖ := by abel_nf
            _ ≤ ‖z₁ - z₂‖ + ‖(Φ z₁ s - (z₁ - z₂)) - Φ z₂ s‖ := norm_add_le _ _
            _ ≤ ‖z₁ - z₂‖ + C_p * s * ‖z₁ - z₂‖ := add_le_add le_rfl hsh
            _ ≤ ‖z₁ - z₂‖ + C_p * 1 * ‖z₁ - z₂‖ := by gcongr; exact hs_mem.2
            _ ≤ (1 + C_p + 2 * (m_big : ℝ)) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
        · have h1 := hstay_mbig z₁ hz₁ s hs
          have h2 := hstay_mbig z₂ hz₂ s hs
          rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
          calc ‖Φ z₁ s - Φ z₂ s‖ ≤ ‖Φ z₁ s‖ + ‖Φ z₂ s‖ := norm_sub_le _ _
            _ ≤ 2 * (m_big : ℝ) := by linarith
            _ ≤ (2 * (m_big : ℝ)) * ‖z₁ - z₂‖ := by nlinarith
            _ ≤ (1 + C_p + 2 * (m_big : ℝ)) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)]
      calc |W (Φ z₁ s) - W (Φ z₂ s)| ≤ (L_W : ℝ) * ‖Φ z₁ s - Φ z₂ s‖ := hlip
        _ ≤ (L_W : ℝ) * ((1 + C_p + 2 * (m_big : ℝ)) * ‖z₁ - z₂‖) :=
            mul_le_mul_of_nonneg_left hflow_lip L_W.coe_nonneg
        _ ≤ (L_Wt : ℝ) * ‖z₁ - z₂‖ := by
            have hLWt : (L_Wt : ℝ) = (L_W : ℝ) * (1 + C_p + 2 * (m_big : ℝ)) + 1 := rfl
            rw [hLWt]
            nlinarith [norm_nonneg (z₁ - z₂)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    calc (1 / T₀) * |∫ s in (0 : ℝ)..T₀, (W (Φ z₁ s) - W (Φ z₂ s))|
        ≤ (1 / T₀) * (T₀ * ((L_Wt : ℝ) * ‖z₁ - z₂‖)) :=
          mul_le_mul_of_nonneg_left hint_le (one_div_pos.mpr hT₀_pos).le
      _ = (L_Wt : ℝ) * ‖z₁ - z₂‖ := by field_simp [hT₀_pos.ne']
  obtain ⟨L_Wt, hL_Wt⟩ := hWtilde_lip
  let δ : ℝ := min (min (1 / 2 : ℝ) (r_min / 8))
    (min (ε / (2 * ((L_Wt : ℝ) + 1))) (η / (2 * ((L_Wt : ℝ) * C_p + 1))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_rmin : δ ≤ r_min / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_eps : δ ≤ ε / (2 * ((L_Wt : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_eta : δ ≤ η / (2 * ((L_Wt : ℝ) * C_p + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := bump.normed volume
  let V : EuclideanSpace ℝ (Fin n) → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Wtilde
  have hρ_cd : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hρ_supp : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hV_cd : ContDiff ℝ ∞ V :=
    hρ_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd
      hWtilde_cont.locallyIntegrable
  refine ⟨V, hV_cd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hconv_dist := bump.dist_normed_convolution_le (μ := volume) (x₀ := x)
      (ε := ε / 2) hWtilde_cont.aestronglyMeasurable fun z hz ↦ by
        rw [Real.dist_eq]
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hK_ann x hx).2]
        have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (z - x) x
            _ ≤ δ + R_max := add_le_add hz.le (hK_ann x hx).2
            _ ≤ R_max + 2 := by linarith
        have hlip := hL_Wt.dist_le_mul z hz_mem x hx_mem
        rw [Real.dist_eq, dist_eq_norm] at hlip
        calc |Wtilde z - Wtilde x| ≤ (L_Wt : ℝ) * ‖z - x‖ := hlip
          _ ≤ (L_Wt : ℝ) * δ := mul_le_mul_of_nonneg_left hz.le L_Wt.coe_nonneg
          _ ≤ (L_Wt : ℝ) * (ε / (2 * ((L_Wt : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hδ_eps L_Wt.coe_nonneg
          _ ≤ ε / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [L_Wt.coe_nonneg]
    rw [Real.dist_eq] at hconv_dist
    calc |V x - W x| = |(V x - Wtilde x) + (Wtilde x - W x)| := by ring_nf
      _ ≤ |V x - Wtilde x| + |Wtilde x - W x| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hconv_dist (hWtilde_close x hx)
      _ = ε := add_halves ε
  · have htraj_deriv : HasDerivAt (fun t : ℝ ↦ V (Φ x t)) (⟪gradient V x, g x⟫_ℝ) 0 := by
      have hV_diff : HasFDerivAt V (fderiv ℝ V (Φ x 0)) (Φ x 0) :=
        (hV_cd.differentiable (by simp) (Φ x 0)).hasFDerivAt
      have hΦ_diff : HasDerivAt (Φ x) (g x) 0 := by
        simpa [Φ, boundedLipschitzFlow_zero] using
          hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd' x 0
      have hcomp := hV_diff.comp_hasDerivAt 0 hΦ_diff
      refine hcomp.congr_deriv ?_
      have hΦ0 : Φ x 0 = x := boundedLipschitzFlow_zero g hg_lip hg_bdd' x
      rw [hΦ0, inner_gradient_left]
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp htraj_deriv
    have hslope_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • (V (Φ x t) - V x)) (𝓝[>] 0)
        (𝓝 ⟪gradient V x, g x⟫_ℝ) := by
      have hsub_ne : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t (ht : 0 < t) ↦ ht.ne'
      have h1 := hslope.mono_left (nhdsWithin_mono 0 hsub_ne)
      simpa [Φ, boundedLipschitzFlow_zero] using h1
    suffices hdiff_bound : ∀ h ∈ Ioo (0 : ℝ) T₀, V (Φ x h) - V x ≤ -(η / 2) * h by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (V (Φ x h) - V x) ≤ -(η / 2) := by
        filter_upwards [Ioo_mem_nhdsGT hT₀_pos] with h hh
        rw [smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hh.1]
        linarith [hdiff_bound h hh]
      have hlim := le_of_tendsto hslope_pos hev
      linarith
    intro h hh
    have hh_half : h ≤ 1 / 2 := hh.2.le.trans hT₀_half
    have hWtilde_sub_pt : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ,
        Wtilde (Φ x h - y) - Wtilde (x - y) ≤ -(η / 2) * h := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith [(hK_ann x hx).2]
      have hy_ball1 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hh_ball1 : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh_half.trans (by norm_num)⟩
      have hsh := hshift x hx_ball y hy_ball1 h hh_ball1
      have hpt1_mem : Φ x h - y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd x 0 h
        rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hh.1.le, one_mul] at hdisp
        calc ‖Φ x h - y‖ ≤ ‖Φ x h - x‖ + ‖x‖ + ‖y‖ := by
              have h1 := norm_add_le (Φ x h - x) x
              rw [sub_add_cancel] at h1
              linarith [norm_sub_le (Φ x h) y]
          _ ≤ h + R_max + δ := by linarith [(hK_ann x hx).2]
          _ ≤ R_max + 2 := by linarith
      have hpt2_mem : Φ (x - y) h ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_max + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hdisp := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd (x - y) 0 h
        rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hh.1.le, one_mul] at hdisp
        have hxy : ‖x - y‖ ≤ R_max + δ := (norm_sub_le x y).trans (by linarith [(hK_ann x hx).2])
        calc ‖Φ (x - y) h‖ ≤ ‖Φ (x - y) h - (x - y)‖ + ‖x - y‖ := by
              simpa [sub_add_cancel] using norm_add_le (Φ (x - y) h - (x - y)) (x - y)
          _ ≤ h + (R_max + δ) := add_le_add hdisp hxy
          _ ≤ R_max + 2 := by linarith
      have hlip1 := hL_Wt.dist_le_mul (Φ x h - y) hpt1_mem (Φ (x - y) h) hpt2_mem
      rw [Real.dist_eq, dist_eq_norm] at hlip1
      have hterm1 : Wtilde (Φ x h - y) - Wtilde (Φ (x - y) h) ≤ (η / 2) * h := by
        calc Wtilde (Φ x h - y) - Wtilde (Φ (x - y) h)
            ≤ |Wtilde (Φ x h - y) - Wtilde (Φ (x - y) h)| := le_abs_self _
          _ ≤ (L_Wt : ℝ) * ‖(Φ x h - y) - Φ (x - y) h‖ := hlip1
          _ ≤ (L_Wt : ℝ) * (C_p * h * ‖y‖) := mul_le_mul_of_nonneg_left hsh L_Wt.coe_nonneg
          _ ≤ (L_Wt : ℝ) * (C_p * h * δ) := by
              have hch : 0 ≤ C_p * h := mul_nonneg hC_p hh.1.le
              gcongr
          _ = ((L_Wt : ℝ) * C_p * δ) * h := by ring
          _ ≤ (η / 2) * h := by
              refine mul_le_mul_of_nonneg_right ?_ hh.1.le
              calc (L_Wt : ℝ) * C_p * δ
                  ≤ (L_Wt : ℝ) * C_p * (η / (2 * ((L_Wt : ℝ) * C_p + 1))) :=
                    mul_le_mul_of_nonneg_left hδ_eta (by positivity)
                _ ≤ η / 2 := by
                    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith [L_Wt.coe_nonneg, hC_p]
      have hterm2 : Wtilde (Φ (x - y) h) - Wtilde (x - y) ≤ -η * h := by
        dsimp only [Wtilde]
        rw [← mul_sub, ← intervalIntegral.integral_sub
          (f := fun s : ℝ ↦ W (Φ (Φ (x - y) h) s)) (g := fun s : ℝ ↦ W (Φ (x - y) s))
          ((hW_cont.comp
            (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T₀)
          ((hW_cont.comp
            (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T₀)]
        have hint_drop : ∫ s in (0 : ℝ)..T₀, (W (Φ (Φ (x - y) h) s) - W (Φ (x - y) s)) ≤
            ∫ s in (0 : ℝ)..T₀, (-η * h) := by
          refine intervalIntegral.integral_mono_on (μ := volume) hT₀_pos.le
            (((hW_cont.comp (hΦ_joint_cont.comp (continuous_const.prodMk continuous_id))).sub
              (hW_cont.comp
                (hΦ_joint_cont.comp
                  (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 T₀)
            intervalIntegrable_const fun s hs ↦ ?_
          have hsemi : Φ (Φ (x - y) h) s = Φ (Φ (x - y) s) h := by
            dsimp only [Φ]
            rw [← boundedLipschitzFlow_add, ← boundedLipschitzFlow_add, add_comm h s]
          rw [hsemi]
          have hflow_le := locallyLipschitzMassera_flow_sub_le hg1 hg_lip hg_bdd hgas k₀
            (Φ (x - y) s) hh.1.le
          have hcont_int : Continuous fun u : ℝ ↦
              max 0 (‖Φ (Φ (x - y) s) u‖ - (1 / 2 : ℝ) ^ (k₀ + 1)) :=
            continuous_const.max (((continuous_iff_continuousAt.mpr fun u ↦
              (hasDerivAt_boundedLipschitzFlow g hg_lip hg_bdd'
                (Φ (x - y) s) u).continuousAt).norm).sub continuous_const)
          have hint_u : h * (r_min / 2) ≤
              ∫ u in (0 : ℝ)..h, max 0 (‖Φ (Φ (x - y) s) u‖ - (1 / 2 : ℝ) ^ (k₀ + 1)) := by
            have h1 := intervalIntegral.integral_mono_on (μ := volume) hh.1.le
              intervalIntegrable_const (hcont_int.intervalIntegrable 0 h) fun u hu ↦ by
                have hdisp1 := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd (x - y) 0 s
                rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hs.1, one_mul] at hdisp1
                have hdisp2 := norm_boundedLipschitzFlow_sub_le g hg_lip hg_bdd' hg_bdd
                  (Φ (x - y) s) 0 u
                rw [boundedLipschitzFlow_zero, sub_zero, abs_of_nonneg hu.1, one_mul] at hdisp2
                have htri0 := norm_sub_norm_le x y
                have htri1 : ‖x - y‖ - ‖Φ (x - y) s‖ ≤ ‖Φ (x - y) s - (x - y)‖ := by
                  simpa only [norm_sub_rev (x - y)] using
                    norm_sub_norm_le (x - y) (Φ (x - y) s)
                have htri2 : ‖Φ (x - y) s‖ - ‖Φ (Φ (x - y) s) u‖ ≤
                    ‖Φ (Φ (x - y) s) u - Φ (x - y) s‖ := by
                  simpa only [norm_sub_rev (Φ (x - y) s)] using
                    norm_sub_norm_le (Φ (x - y) s) (Φ (Φ (x - y) s) u)
                have hx_ge : r_min ≤ ‖x‖ := (hK_ann x hx).1
                have hs_le : s ≤ r_min / 8 := hs.2.trans hT₀_rmin
                have hu_le : u ≤ r_min / 8 := hu.2.trans (hh.2.le.trans hT₀_rmin)
                have hy_le : ‖y‖ ≤ r_min / 8 := hy.trans hδ_rmin
                have hmid : r_min / 2 ≤ ‖Φ (Φ (x - y) s) u‖ - (1 / 2 : ℝ) ^ (k₀ + 1) := by
                  linarith [hk₀_pow, hx_ge, hs_le, hu_le, hy_le, hdisp1, hdisp2,
                    htri0, htri1, htri2]
                exact le_max_of_le_right hmid
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
            linarith [show (r_min / 2) * h = h * (r_min / 2) by ring]
          have hc_pos := masseraLayerCoeff_pos hg1 hg_lip hg_bdd hgas k₀
          have hmul := mul_le_mul_of_nonneg_left hint_u hc_pos.le
          dsimp only [W, Φ, η] at hflow_le ⊢
          nlinarith
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_drop
        calc (1 / T₀) * ∫ s in (0 : ℝ)..T₀, (W (Φ (Φ (x - y) h) s) - W (Φ (x - y) s))
            ≤ (1 / T₀) * (T₀ * (-η * h)) :=
              mul_le_mul_of_nonneg_left hint_drop (one_div_pos.mpr hT₀_pos).le
          _ = -η * h := by field_simp [hT₀_pos.ne']
      linarith
    have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ bump.nonneg_normed y
    have hρ_int : ∫ y, ρ y = 1 := bump.integral_normed
    have hint1 : Integrable (fun y ↦ ρ y * Wtilde (Φ x h - y)) volume :=
      (hρ_cd.continuous.mul
        (hWtilde_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρ_supp.mul_right
    have hint2 : Integrable (fun y ↦ ρ y * Wtilde (x - y)) volume :=
      (hρ_cd.continuous.mul
        (hWtilde_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρ_supp.mul_right
    have hint_rhs : Integrable (fun y ↦ ρ y * (-(η / 2) * h)) volume :=
      (hρ_cd.continuous.mul continuous_const).integrable_of_hasCompactSupport hρ_supp.mul_right
    have hV_sub : V (Φ x h) - V x = ∫ y, ρ y * (Wtilde (Φ x h - y) - Wtilde (x - y)) := by
      dsimp only [V, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      ring
    rw [hV_sub]
    have hmono : (∫ y, (ρ y * Wtilde (Φ x h - y) - ρ y * Wtilde (x - y))) ≤
        ∫ y, ρ y * (-(η / 2) * h) := by
      refine integral_mono (hint1.sub hint2) hint_rhs fun y ↦ ?_
      dsimp only [Pi.sub_apply]
      rw [← mul_sub]
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ
      · exact mul_le_mul_of_nonneg_left (hWtilde_sub_pt y hy) (hρ_nn y)
      · have hy0 : ρ y = 0 := by
          refine Function.notMem_support.mp fun hsupp ↦ hy ?_
          rw [bump.support_normed_eq] at hsupp
          exact Metric.ball_subset_closedBall hsupp
        simp [hy0]
    have heq_lhs : (∫ y, ρ y * (Wtilde (Φ x h - y) - Wtilde (x - y))) =
        ∫ y, (ρ y * Wtilde (Φ x h - y) - ρ y * Wtilde (x - y)) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [heq_lhs]
    refine hmono.trans_eq ?_
    rw [integral_mul_const, hρ_int, one_mul]

end SmoothMollification

section SmoothExtrema

variable {n : ℕ}

/-- Smooth antiderivative `∫_{-1}^t smoothTransition((s + 1) / 2) ds` of the transition ramp. -/
noncomputable def smoothRamp (t : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..t, Real.smoothTransition ((s + 1) / 2)

@[simp]
lemma smoothRamp_apply (t : ℝ) :
    smoothRamp t = ∫ s in (-1 : ℝ)..t, Real.smoothTransition ((s + 1) / 2) := rfl

lemma smoothRamp_hasDerivAt (t : ℝ) :
    HasDerivAt smoothRamp (Real.smoothTransition ((t + 1) / 2)) t := by
  have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition ((s + 1) / 2) :=
    Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
  exact (hcont.integral_hasStrictDerivAt (-1) t).hasDerivAt

lemma smoothRamp_contDiff : ContDiff ℝ ∞ smoothRamp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (smoothRamp_hasDerivAt t).differentiableAt, ?_⟩
  have heq : deriv smoothRamp = fun t : ℝ ↦ Real.smoothTransition ((t + 1) / 2) :=
    funext fun t ↦ (smoothRamp_hasDerivAt t).deriv
  rw [heq]
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

lemma smoothRamp_eq_zero_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    smoothRamp t = 0 := by
  dsimp only [smoothRamp]
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  have hcongr : ∫ s in t..(-1 : ℝ), Real.smoothTransition ((s + 1) / 2) =
      ∫ _ in t..(-1 : ℝ), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
  rw [hcongr, intervalIntegral.integral_zero]

lemma smoothRamp_nonneg (t : ℝ) : 0 ≤ smoothRamp t := by
  rcases le_or_gt t (-1) with hle | hgt
  · rw [smoothRamp_eq_zero_of_le_neg_one hle]
  · exact intervalIntegral.integral_nonneg hgt.le fun s _ ↦ Real.smoothTransition.nonneg _

/-- Transition-interval offset `∫_{-1}^1 smoothTransition((s + 1) / 2) ds` of `smoothRamp`. -/
noncomputable def rampConst : ℝ :=
  ∫ s in (-1 : ℝ)..1, Real.smoothTransition ((s + 1) / 2)

lemma rampConst_def :
    rampConst = ∫ s in (-1 : ℝ)..1, Real.smoothTransition ((s + 1) / 2) := rfl

lemma rampConst_nonneg : 0 ≤ rampConst :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.smoothTransition.nonneg _

lemma rampConst_le_two : rampConst ≤ 2 := by
  have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition ((s + 1) / 2) :=
    Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    (hcont.intervalIntegrable (-1) 1) intervalIntegrable_const fun s _ ↦
      Real.smoothTransition.le_one _
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  dsimp only [rampConst]
  linarith

lemma smoothRamp_eq_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothRamp t = t + (rampConst - 1) := by
  have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition ((s + 1) / 2) :=
    Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 1) (hcont.intervalIntegrable 1 t)
  have htail : ∫ s in (1 : ℝ)..t, Real.smoothTransition ((s + 1) / 2) = t - 1 := by
    have hcongr : ∫ s in (1 : ℝ)..t, Real.smoothTransition ((s + 1) / 2) =
        ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  dsimp only [smoothRamp, rampConst] at hadd ⊢
  linarith

lemma smoothRamp_le_max_add_two (t : ℝ) :
    smoothRamp t ≤ max 0 (t + 2) := by
  rcases le_or_gt t (-1) with hle | hgt
  · rw [smoothRamp_eq_zero_of_le_neg_one hle]
    exact le_max_left 0 _
  · have hcont : Continuous fun s : ℝ ↦ Real.smoothTransition ((s + 1) / 2) :=
      Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const 2)
    have h := intervalIntegral.integral_mono_on (μ := volume) hgt.le
      (hcont.intervalIntegrable (-1) t) intervalIntegrable_const fun s _ ↦
        Real.smoothTransition.le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    dsimp only [smoothRamp]
    exact le_max_of_le_right (by linarith)

/-- Smooth two-function maximum `f₁(x) + smoothRamp(f₂(x) - f₁(x))` preserving negative
Lie derivatives. -/
noncomputable def smoothMax
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f₁ x + smoothRamp (f₂ x - f₁ x)

@[simp]
lemma smoothMax_apply
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothMax f₁ f₂ x = f₁ x + smoothRamp (f₂ x - f₁ x) := rfl

lemma smoothMax_contDiff
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (smoothMax f₁ f₂) :=
  hf₁.add (smoothRamp_contDiff.comp (hf₂.sub hf₁))

lemma smoothMax_eq_left
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f₂ x - f₁ x ≤ -1) : smoothMax f₁ f₂ x = f₁ x := by
  dsimp only [smoothMax]
  rw [smoothRamp_eq_zero_of_le_neg_one h, add_zero]

lemma smoothMax_eq_right
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : 1 ≤ f₂ x - f₁ x) : smoothMax f₁ f₂ x = f₂ x + (rampConst - 1) := by
  dsimp only [smoothMax]
  rw [smoothRamp_eq_of_one_le h]
  ring

lemma left_le_smoothMax
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    f₁ x ≤ smoothMax f₁ f₂ x := by
  dsimp only [smoothMax]
  linarith [smoothRamp_nonneg (f₂ x - f₁ x)]

lemma right_sub_two_le_smoothMax
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    f₂ x - 2 ≤ smoothMax f₁ f₂ x := by
  dsimp only [smoothMax]
  rcases le_or_gt (f₂ x - f₁ x) 1 with hle1 | hgt1
  · linarith [smoothRamp_nonneg (f₂ x - f₁ x)]
  · rw [smoothRamp_eq_of_one_le hgt1.le]
    linarith [rampConst_nonneg]

lemma smoothMax_le_max_add_two
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothMax f₁ f₂ x ≤ max (f₁ x) (f₂ x) + 2 := by
  dsimp only [smoothMax]
  have h := smoothRamp_le_max_add_two (f₂ x - f₁ x)
  rcases le_max_iff.mp h with h0 | h1
  · linarith [le_max_left (f₁ x) (f₂ x)]
  · linarith [le_max_right (f₁ x) (f₂ x)]

lemma inner_gradient_smoothMax_neg
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hg₁ : ⟪gradient f₁ x, g x⟫_ℝ < 0) (hg₂ : ⟪gradient f₂ x, g x⟫_ℝ < 0) :
    ⟪gradient (smoothMax f₁ f₂) x, g x⟫_ℝ < 0 := by
  rw [inner_gradient_left] at hg₁ hg₂ ⊢
  let θ : ℝ := Real.smoothTransition ((f₂ x - f₁ x + 1) / 2)
  have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
  have hθ1 : θ ≤ 1 := Real.smoothTransition.le_one _
  have hd : HasFDerivAt (smoothMax f₁ f₂)
      (fderiv ℝ f₁ x + θ • (fderiv ℝ f₂ x - fderiv ℝ f₁ x)) x :=
    hf₁.hasFDerivAt.add ((smoothRamp_hasDerivAt _).comp_hasFDerivAt x
      (hf₂.hasFDerivAt.sub hf₁.hasFDerivAt))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
  have hconv : (fderiv ℝ f₁ x) (g x) + θ * ((fderiv ℝ f₂ x) (g x) - (fderiv ℝ f₁ x) (g x)) =
      (1 - θ) * (fderiv ℝ f₁ x) (g x) + θ * (fderiv ℝ f₂ x) (g x) := by ring
  rw [hconv]
  rcases eq_or_lt_of_le hθ0 with h0 | h0
  · rw [← h0]; nlinarith
  · have h1 : (1 - θ) * (fderiv ℝ f₁ x) (g x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hg₁.le
    have h2 : θ * (fderiv ℝ f₂ x) (g x) < 0 := mul_neg_of_pos_of_neg h0 hg₂
    linarith

/-- Smooth two-function minimum `-smoothMax (-f₂) (-f₁)` preserving negative Lie derivatives. -/
noncomputable def smoothMin
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -smoothMax (fun y ↦ -f₂ y) (fun y ↦ -f₁ y) x

@[simp]
lemma smoothMin_apply
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothMin f₁ f₂ x = -smoothMax (fun y ↦ -f₂ y) (fun y ↦ -f₁ y) x := rfl

lemma smoothMin_contDiff
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (smoothMin f₁ f₂) :=
  (smoothMax_contDiff hf₂.neg hf₁.neg).neg

lemma smoothMin_eq_right
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f₂ x - f₁ x ≤ -1) : smoothMin f₁ f₂ x = f₂ x := by
  dsimp only [smoothMin]
  have h' : -f₁ x - (-f₂ x) ≤ -1 := by linarith
  rw [smoothMax_eq_left h', neg_neg]

lemma smoothMin_eq_left
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : 1 ≤ f₂ x - f₁ x) : smoothMin f₁ f₂ x = f₁ x - (rampConst - 1) := by
  dsimp only [smoothMin]
  have h' : 1 ≤ -f₁ x - (-f₂ x) := by linarith
  rw [smoothMax_eq_right h']
  ring

lemma smoothMin_le_right
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothMin f₁ f₂ x ≤ f₂ x := by
  dsimp only [smoothMin]
  linarith [left_le_smoothMax (fun y ↦ -f₂ y) (fun y ↦ -f₁ y) x]

lemma min_sub_two_le_smoothMin
    (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    min (f₁ x) (f₂ x) - 2 ≤ smoothMin f₁ f₂ x := by
  dsimp only [smoothMin, smoothMax]
  have h := smoothRamp_le_max_add_two (-f₁ x - -f₂ x)
  rcases le_max_iff.mp h with h0 | h1
  · have hle : min (f₁ x) (f₂ x) ≤ f₂ x := min_le_right _ _
    linarith
  · have hle : min (f₁ x) (f₂ x) ≤ f₁ x := min_le_left _ _
    linarith

lemma inner_gradient_smoothMin_neg
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hg₁ : ⟪gradient f₁ x, g x⟫_ℝ < 0) (hg₂ : ⟪gradient f₂ x, g x⟫_ℝ < 0) :
    ⟪gradient (smoothMin f₁ f₂) x, g x⟫_ℝ < 0 := by
  rw [inner_gradient_left] at hg₁ hg₂ ⊢
  let θ : ℝ := Real.smoothTransition ((-f₁ x - (-f₂ x) + 1) / 2)
  have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
  have hθ1 : θ ≤ 1 := Real.smoothTransition.le_one _
  have hd : HasFDerivAt (smoothMin f₁ f₂)
      (-(-fderiv ℝ f₂ x + θ • (-fderiv ℝ f₁ x - -fderiv ℝ f₂ x))) x := by
    have hd_max := hf₂.hasFDerivAt.neg.add ((smoothRamp_hasDerivAt _).comp_hasFDerivAt x
      (hf₁.hasFDerivAt.neg.sub hf₂.hasFDerivAt.neg))
    exact hd_max.neg
  rw [hd.fderiv]
  simp only [neg_apply, add_apply, smul_apply, sub_apply, smul_eq_mul]
  have hconv : -(-(fderiv ℝ f₂ x) (g x) + θ * (-(fderiv ℝ f₁ x) (g x) - -(fderiv ℝ f₂ x) (g x))) =
      θ * (fderiv ℝ f₁ x) (g x) + (1 - θ) * (fderiv ℝ f₂ x) (g x) := by ring
  rw [hconv]
  rcases eq_or_lt_of_le hθ0 with h0 | h0
  · rw [← h0]; nlinarith
  · have h1 : θ * (fderiv ℝ f₁ x) (g x) < 0 := mul_neg_of_pos_of_neg h0 hg₁
    have h2 : (1 - θ) * (fderiv ℝ f₂ x) (g x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hg₂.le
    linarith

end SmoothExtrema

end ODE
