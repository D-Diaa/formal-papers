module

public import PaperLib.Probability.JumpDirichletHeatKernel.WholeSpaceDiag
public import PaperLib.Probability.JumpDirichletHeatKernel.DaviesOffDiagonal

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Exponential Tilting and $L^1$ Growth for the Truncated Jump Semigroup

This module establishes the elementary exponential second-difference estimates and the
exponentially tilted $L^1$ growth inequality for the truncated jump semigroup $P_t^{(\rho)}$:
1. Elementary exponential and quintic-bump second-difference bounds (`abs_exp_sub_one_le`,
   `exp_sub_one_le_e_mul`, `abs_exp_add_exp_sub_two_le`,
   `exp_add_exp_sub_two_le_two_mul_exp_sub_one`);
2. Exponentially tilted $L^1$ growth (`tilted_truncatedSemigroup_l1_growth`) via the truncated
   Green identity (`inner_truncatedGenerator_eq_integral_truncatedNonlocalGenerator`) and
   `integral_gronwall_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Elementary Exponential and Quintic-Bump Difference Bounds -/

section ExponentialBounds

lemma abs_exp_sub_one_le (a : ℝ) : |Real.exp a - 1| ≤ Real.exp |a| - 1 := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha))]
  · rw [abs_of_nonpos ha, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ha))]
    have hge : 0 ≤ Real.exp a + Real.exp (-a) - 2 := by
      have hid := exp_sub_add_exp_sub_sub_two_eq a 0
      simp only [sub_zero, zero_sub] at hid
      rw [hid]
      exact mul_nonneg (Real.exp_nonneg _) (daviesJumpGauge_nonneg _)
    linarith

lemma exp_sub_one_le_e_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 ≤ Real.exp 1 * s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  · have hcont : ContinuousOn Real.exp (Icc 0 s) := Real.continuous_exp.continuousOn
    have hdiff : ∀ x ∈ Ioo 0 s, HasDerivAt Real.exp (Real.exp x) x :=
      fun x _ ↦ Real.hasDerivAt_exp x
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hs_pos hcont hdiff
    rw [Real.exp_zero, sub_zero, eq_div_iff hs_pos.ne'] at hslope
    have hce : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hc.2.le.trans hs1)
    nlinarith [hs_pos]

lemma abs_exp_add_exp_sub_two_le {a b s q : ℝ} (hs1 : s ≤ 1)
    (ha : |a| ≤ s) (hb : |b| ≤ s) (hab : |a + b| ≤ q) :
    |Real.exp a + Real.exp b - 2| ≤ Real.exp 3 * s ^ 2 + Real.exp 1 * q := by
  set c : ℝ := (a + b) / 2
  set w : ℝ := (a - b) / 2
  have hc_abs_q : |c| ≤ q / 2 := by
    dsimp only [c]; rw [abs_div, abs_two]; linarith
  have hc_abs_s : |c| ≤ s := by
    dsimp only [c]; rw [abs_div, abs_two]
    have h1 := abs_add_le a b; linarith
  have hw_abs_s : |w| ≤ s := by
    dsimp only [w]; rw [abs_div, abs_two]
    have h1 := abs_sub a b; linarith
  have hid : Real.exp a + Real.exp b - 2 =
      Real.exp c * (Real.exp w + Real.exp (-w) - 2) + 2 * (Real.exp c - 1) := by
    have h1 : Real.exp c * Real.exp w = Real.exp a := by
      rw [← Real.exp_add]; congr 1; dsimp only [c, w]; ring
    have h2 : Real.exp c * Real.exp (-w) = Real.exp b := by
      rw [← Real.exp_add]; congr 1; dsimp only [c, w]; ring
    linarith
  have hw_nn : 0 ≤ Real.exp w + Real.exp (-w) - 2 := by
    have h0 := exp_sub_add_exp_sub_sub_two_eq w 0
    simp only [sub_zero, zero_sub] at h0
    rw [h0]; exact mul_nonneg (Real.exp_nonneg _) (daviesJumpGauge_nonneg _)
  have hw_le : Real.exp w + Real.exp (-w) - 2 ≤ (Real.exp 1 * s) ^ 2 := by
    have h0 := exp_sub_add_exp_sub_sub_two_eq w 0
    simp only [sub_zero, zero_sub] at h0
    rw [h0, daviesJumpGauge_apply]
    have hexp1 : Real.exp (-|w|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have hstep : Real.exp |w| - 1 ≤ Real.exp 1 * s :=
      (exp_sub_one_le_e_mul (abs_nonneg w) (hw_abs_s.trans hs1)).trans
        (mul_le_mul_of_nonneg_left hw_abs_s (Real.exp_nonneg 1))
    calc Real.exp (-|w|) * (Real.exp |w| - 1) ^ 2
        ≤ 1 * (Real.exp |w| - 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
      _ = (Real.exp |w| - 1) ^ 2 := one_mul _
      _ ≤ (Real.exp 1 * s) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) hstep 2
  have hc_exp : Real.exp c ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((le_abs_self c).trans (hc_abs_s.trans hs1))
  have hterm1 : |Real.exp c * (Real.exp w + Real.exp (-w) - 2)| ≤ Real.exp 3 * s ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hw_nn)]
    calc Real.exp c * (Real.exp w + Real.exp (-w) - 2)
        ≤ Real.exp 1 * (Real.exp 1 * s) ^ 2 :=
          mul_le_mul hc_exp hw_le hw_nn (Real.exp_nonneg 1)
      _ = (Real.exp 1 * Real.exp 1 * Real.exp 1) * s ^ 2 := by ring
      _ = Real.exp 3 * s ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, show (1 : ℝ) + 1 + 1 = 3 by norm_num]
  have hterm2 : |2 * (Real.exp c - 1)| ≤ Real.exp 1 * q := by
    rw [abs_mul, abs_of_pos two_pos]
    have h1 : |Real.exp c - 1| ≤ Real.exp 1 * |c| :=
      (abs_exp_sub_one_le c).trans (exp_sub_one_le_e_mul (abs_nonneg c) (hc_abs_s.trans hs1))
    have h2 : Real.exp 1 * |c| ≤ Real.exp 1 * (q / 2) :=
      mul_le_mul_of_nonneg_left hc_abs_q (Real.exp_nonneg 1)
    linarith
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

lemma exp_add_exp_sub_two_le_two_mul_exp_sub_one {a b s : ℝ} (ha : |a| ≤ s) (hb : |b| ≤ s) :
    Real.exp a + Real.exp b - 2 ≤ 2 * (Real.exp s - 1) := by
  have h1 : Real.exp a ≤ Real.exp s := Real.exp_le_exp.mpr ((le_abs_self a).trans ha)
  have h2 : Real.exp b ≤ Real.exp s := Real.exp_le_exp.mpr ((le_abs_self b).trans hb)
  linarith

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lipschitzWith_of_diff_bound {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x h, |φ (x + h) - φ x| ≤ L * ‖h‖) :
    LipschitzWith L.toNNReal φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal L hL, dist_eq_norm]
  have h := hφ y (x - y)
  rwa [show y + (x - y) = x by abel] at h

private lemma lipschitzWith_exp_comp {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Mφ Lφ : ℝ}
    (hLφ : 0 ≤ Lφ) (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖) :
    LipschitzWith (Lφ * Real.exp Mφ).toNNReal (fun x ↦ Real.exp (φ x)) := by
  have hL_nn : 0 ≤ Lφ * Real.exp Mφ := mul_nonneg hLφ (Real.exp_nonneg Mφ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hL_nn, dist_eq_norm]
  have hdiff : |φ x - φ y| ≤ Lφ * ‖x - y‖ := by
    have h := hφ_lip y (x - y)
    rwa [show y + (x - y) = x by abel] at h
  rcases eq_or_ne (φ x) (φ y) with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  · have hstep : ∀ u v : ℝ, u < v → |u| ≤ Mφ → |v| ≤ Mφ →
        |Real.exp v - Real.exp u| ≤ Real.exp Mφ * (v - u) := by
      intro u v huv hu hv
      have hcont : ContinuousOn Real.exp (Icc u v) := Real.continuous_exp.continuousOn
      have hderiv : ∀ r ∈ Ioo u v, HasDerivAt Real.exp (Real.exp r) r :=
        fun r _ ↦ Real.hasDerivAt_exp r
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp huv hcont hderiv
      rw [eq_div_iff (sub_pos.mpr huv).ne'] at hslope
      rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr huv)), ← hslope]
      have hcM : c ≤ Mφ := hc.2.le.trans ((le_abs_self v).trans hv)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcM) (sub_nonneg.mpr huv.le)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm]
      have h1 := hstep (φ x) (φ y) hlt (hφ_bdd x) (hφ_bdd y)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdiff
      calc |Real.exp (φ y) - Real.exp (φ x)|
          ≤ Real.exp Mφ * (φ y - φ x) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) := mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring
    · have h1 := hstep (φ y) (φ x) hgt (hφ_bdd y) (hφ_bdd x)
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
      calc |Real.exp (φ x) - Real.exp (φ y)|
          ≤ Real.exp Mφ * (φ x - φ y) := h1
        _ ≤ Real.exp Mφ * (Lφ * ‖x - y‖) := mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg Mφ)
        _ = Lφ * Real.exp Mφ * ‖x - y‖ := by ring

private lemma truncatedNonlocalGenerator_unitQuinticBump_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C ≥ 0, ∀ {m : ℝ}, 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin d),
      |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 m) x| ≤ C / m := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  have h1ρ : α < 1 + ρ_κ := by linarith [hadm.alpha_lt_two, hκ.half_lt_rho]
  obtain ⟨C₂, hC₂, hball2⟩ := radialProfile_ball_rpow_bound hadm hadm.alpha_lt_two
  obtain ⟨Cρ, hCρ, hballρ⟩ := radialProfile_ball_rpow_bound hadm h1ρ
  obtain ⟨Ctail, hCtail, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hρ1 : 0 < ρ + 1 := by linarith
  obtain ⟨hb2_int, hb2_le⟩ := hball2 hρ1
  obtain ⟨hbρ_int, hbρ_le⟩ := hballρ one_pos
  obtain ⟨hc1_int, hc1_le⟩ := hcompl one_pos
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ
  have hB_sub : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + 1) :=
    Metric.closedBall_subset_ball (by linarith)
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  set C : ℝ := (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) +
    16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) + 2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α)))
  have hC_nn : 0 ≤ C := by
    have hL₃ := hκ.L₃_pos.le; have hL₄ := hκ.L₄_pos.le; positivity
  refine ⟨C, hC_nn, fun {m} hm x ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb_meas : Measurable (unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) m) :=
    (lipschitzWith_unitQuinticBump 0 hm_pos).continuous.measurable
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  -- Term 1: second-difference integral over `B`.
  have hterm1 : |(1 / 2 : ℝ) * κ x x * ∫ h in B,
      (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) - 2 * unitQuinticBump 0 m x) *
        stableLikeRadialProfile β d α ψ ‖h‖| ≤
      (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m := by
    have hI_le : |∫ h in B,
        (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) - 2 * unitQuinticBump 0 m x) *
          stableLikeRadialProfile β d α ψ ‖h‖| ≤
        (1952 / m) * (C₂ * (ρ + 1) ^ (2 - α)) := by
      have hdom_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
          (1952 / m) * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖)) B volume :=
        (hb2_int.mono_set hB_sub).const_mul (1952 / m)
      calc |∫ h in B, (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖|
          ≤ ∫ h in B, |(unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ h in B, (1952 / m) * (‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖) := by
            have hf_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
                |(unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                  2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖|) B volume := by
              refine hdom_int.mono'
                (continuous_abs.measurable.comp ((((hb_meas.comp
                  (measurable_const.add measurable_id)).add
                  (hb_meas.comp (measurable_const.sub measurable_id))).sub measurable_const).mul
                  hj_meas)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
              rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (hj_nn h),
                Real.rpow_two]
              have hbd := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hm_pos x h).2
              have hinv : 1952 / m ^ 2 ≤ 1952 / m := by
                have hmsq : m ≤ m ^ 2 := by nlinarith
                exact div_le_div_of_nonneg_left (by norm_num) hm_pos hmsq
              calc |unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                      2 * unitQuinticBump 0 m x| * stableLikeRadialProfile β d α ψ ‖h‖
                  ≤ (1952 / m ^ 2 * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                    mul_le_mul_of_nonneg_right hbd (hj_nn h)
                _ ≤ (1952 / m * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) (hj_nn h)
                _ = 1952 / m * (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
            refine setIntegral_mono_on hf_int hdom_int Metric.isClosed_closedBall.measurableSet
              fun h _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hj_nn h), Real.rpow_two]
            have hbd := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hm_pos x h).2
            have hinv : 1952 / m ^ 2 ≤ 1952 / m := by
              have hmsq : m ≤ m ^ 2 := by nlinarith
              exact div_le_div_of_nonneg_left (by norm_num) hm_pos hmsq
            calc |unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
                    2 * unitQuinticBump 0 m x| * stableLikeRadialProfile β d α ψ ‖h‖
                ≤ (1952 / m ^ 2 * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                  mul_le_mul_of_nonneg_right hbd (hj_nn h)
              _ ≤ (1952 / m * ‖h‖ ^ 2) * stableLikeRadialProfile β d α ψ ‖h‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) (hj_nn h)
              _ = 1952 / m * (‖h‖ ^ 2 * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
        _ = (1952 / m) * ∫ h in B, ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ :=
            integral_const_mul _ _
        _ ≤ (1952 / m) * ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + 1),
              ‖h‖ ^ (2 : ℝ) * stableLikeRadialProfile β d α ψ ‖h‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hb2_int
              (ae_of_all _ fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
              hB_sub.eventuallySubset
        _ ≤ (1952 / m) * (C₂ * (ρ + 1) ^ (2 - α)) :=
            mul_le_mul_of_nonneg_left hb2_le (by positivity)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (hκ.nonneg x x))]
    calc (1 / 2 : ℝ) * κ x x * |∫ h in B,
            (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
              2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖|
        ≤ ((1 / 2 : ℝ) * L₃) * ((1952 / m) * (C₂ * (ρ + 1) ^ (2 - α))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hκ.le_upper x x) (by positivity)) hI_le
            (abs_nonneg _) (mul_nonneg (by positivity) hκ.L₃_pos.le)
      _ = (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m := by ring
  -- Term 2: Hölder first-difference integral over `B`, split at `Metric.ball 0 1`.
  have hterm2 : |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
        (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
      16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) + 2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
      (16 / m) * (if ‖h‖ < 1 then L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)
        else 2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖)
    have hB1_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) (Metric.ball 0 1) volume :=
      hbρ_int.const_mul L₄
    have hB1c_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) (Metric.ball 0 1)ᶜ volume :=
      hc1_int.const_mul (2 * L₃ * ρ)
    have hg_int_full : Integrable g volume := by
      have heq : g = fun h ↦ (16 / m) *
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h ↦ L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) h +
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ.indicator
            (fun h ↦ 2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) h) := by
        ext h; dsimp only [g]
        by_cases hh : ‖h‖ < 1
        · have hm1 : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hh
          simp [hh, hm1]
        · have hm1 : h ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hh
          simp [hh, hm1]
      rw [heq]
      exact ((hB1_int.integrable_indicator Metric.isOpen_ball.measurableSet).add
        (hB1c_int.integrable_indicator Metric.isOpen_ball.measurableSet.compl)).const_mul (16 / m)
    have hg_nn : ∀ h, 0 ≤ g h := fun h ↦ by
      dsimp only [g]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact mul_nonneg hκ.L₄_pos.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) (hj_nn h))
      · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ.L₃_pos.le) hρ.le) (hj_nn h)
    have hpt_le : ∀ h ∈ B, |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
        (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤ g h := by
      intro h hhB
      have hhρ : ‖h‖ ≤ ρ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hhB
      have hlip := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hm_pos x h).1
      rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
      dsimp only [g]
      split_ifs with hh1
      · have hdist : ‖x - (x + h)‖ < 1 := by
          rw [show x - (x + h) = -h by abel, norm_neg]; exact hh1
        have hκh := hκ.holder_bound hdist
        rw [show x - (x + h) = -h by abel, norm_neg] at hκh
        have hpow : ‖h‖ * ‖h‖ ^ ρ_κ = ‖h‖ ^ (1 + ρ_κ) := by
          rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow (by linarith [hadm.alpha_pos, h1ρ])]
          · rw [Real.rpow_add hpos, Real.rpow_one]
        calc |unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ ((16 / m) * ‖h‖) * (L₄ * ‖h‖ ^ ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlip hκh (abs_nonneg _) (by positivity)) (hj_nn h)
          _ = (16 / m) * (L₄ * ((‖h‖ * ‖h‖ ^ ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) := by
              ring
          _ = (16 / m) * (L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) := by
              rw [hpow]
      · have hκb : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
          have h1 := hκ.nonneg x (x + h); have h2 := hκ.le_upper x (x + h)
          have h3 := hκ.nonneg x x; have h4 := hκ.le_upper x x
          rw [abs_le]; constructor <;> linarith
        calc |unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ ((16 / m) * ‖h‖) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hlip hκb (abs_nonneg _) (by positivity)) (hj_nn h)
          _ ≤ ((16 / m) * ρ) * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hhρ (by positivity))
                  (mul_nonneg zero_le_two hκ.L₃_pos.le)) (hj_nn h)
          _ = (16 / m) * (2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
    have hf_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖|) B volume := by
      refine hg_int_full.integrableOn.mono'
        (continuous_abs.measurable.comp ((((hb_meas.comp
          (measurable_const.add measurable_id)).sub measurable_const).mul
          ((hκ.measurable_uncurry.comp (measurable_const.prodMk
            (measurable_const.add measurable_id))).sub measurable_const)).mul
          hj_meas)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
        (ae_of_all _ fun h hhB ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hpt_le h hhB
    have hint_g : ∫ h, g h ≤ (16 / m) *
        (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) + 2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) := by
      have heq : g = fun h ↦ (16 / m) *
          ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun h ↦ L₄ * (‖h‖ ^ (1 + ρ_κ) * stableLikeRadialProfile β d α ψ ‖h‖)) h +
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ.indicator
            (fun h ↦ 2 * L₃ * ρ * stableLikeRadialProfile β d α ψ ‖h‖) h) := by
        ext h; dsimp only [g]
        by_cases hh : ‖h‖ < 1
        · have hm1 : h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hh
          simp [hh, hm1]
        · have hm1 : h ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hh
          simp [hh, hm1]
      rw [heq, integral_const_mul,
        integral_add (hB1_int.integrable_indicator Metric.isOpen_ball.measurableSet)
          (hB1c_int.integrable_indicator Metric.isOpen_ball.measurableSet.compl),
        integral_indicator Metric.isOpen_ball.measurableSet,
        integral_indicator Metric.isOpen_ball.measurableSet.compl,
        integral_const_mul, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hbρ_le hκ.L₄_pos.le)
        (mul_le_mul_of_nonneg_left hc1_le
          (mul_nonneg (mul_nonneg zero_le_two hκ.L₃_pos.le) hρ.le))
    calc |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖|
        ≤ ∫ h in B, |(unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ h in B, g h :=
          setIntegral_mono_on hf_int hg_int_full.integrableOn
            Metric.isClosed_closedBall.measurableSet hpt_le
      _ ≤ ∫ h, g h := setIntegral_le_integral hg_int_full (ae_of_all _ hg_nn)
      _ ≤ (16 / m) * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) := hint_g
      _ = 16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := by ring
  rw [truncatedNonlocalGenerator_def]
  calc |(1 / 2 : ℝ) * κ x x * (∫ h in B,
          (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
            2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖) +
          ∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖|
      ≤ |(1 / 2 : ℝ) * κ x x * (∫ h in B,
          (unitQuinticBump 0 m (x + h) + unitQuinticBump 0 m (x - h) -
            2 * unitQuinticBump 0 m x) * stableLikeRadialProfile β d α ψ ‖h‖)| +
        |∫ h in B, (unitQuinticBump 0 m (x + h) - unitQuinticBump 0 m x) *
            (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * L₃ * (1952 * (C₂ * (ρ + 1) ^ (2 - α))) / m +
          16 * (L₄ * (Cρ * (1 : ℝ) ^ (1 + ρ_κ - α)) +
            2 * L₃ * ρ * (Ctail * (1 : ℝ) ^ (-α))) / m := add_le_add hterm1 hterm2
    _ = C / m := by dsimp only [C]; ring

end ExponentialBounds

/-! ### 2. Tilted $L^1$ Growth for `truncatedSemigroup` -/

section TiltedL1Growth

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma linearPMap_apply_eq_of_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {A B : H →ₗ.[ℝ] H} (hAB : A = B) {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ.restrict Set.univ] g) : f =ᵐ[μ] g := by
  rwa [Measure.restrict_univ] at h

private lemma integrable_inner_L2
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ ⟪(u : EuclideanSpace ℝ (Fin d) → ℝ) x,
      (v : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) volume := by
  have hu : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp u
  have hv : MemLp (v : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp v
  exact (hu.integrable_mul hv).congr (ae_of_all _ fun x ↦ by
    simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma inner_semigroup_sub_eq_integral_generator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    (f : Ts.domain) (w : H) {t : ℝ} (ht : 0 ≤ t) :
    ⟪Ts.realOperator t f.1, w⟫_ℝ - ⟪f.1, w⟫_ℝ =
      ∫ s in Ioc 0 t,
        ⟪Ts.generator ⟨Ts.realOperator s f.1, by
            rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩, w⟫_ℝ := by
  let z : H := Ts.generator ⟨f.1, by rw [Ts.generator_domain]; exact f.2⟩
  have hcont : ContinuousOn (fun s ↦ ⟪Ts.realOperator s f.1, w⟫_ℝ) (Icc 0 t) :=
    ((Ts.realOperator_continuousOn_Ici f.1).mono Icc_subset_Ici_self).inner continuousOn_const
  have hcont_z : ContinuousOn (fun s ↦ ⟪Ts.realOperator s z, w⟫_ℝ) (Icc 0 t) :=
    ((Ts.realOperator_continuousOn_Ici z).mono Icc_subset_Ici_self).inner continuousOn_const
  have hz_int : IntervalIntegrable (fun s ↦ ⟪Ts.realOperator s z, w⟫_ℝ) volume 0 t :=
    hcont_z.intervalIntegrable_of_Icc ht
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun r ↦ ⟪Ts.realOperator r f.1, w⟫_ℝ)
        ⟪Ts.realOperator s z, w⟫_ℝ (Ioi s) s := fun s hs ↦ by
    have hd := (Ts.realOperator_hasDerivWithinAt_map_generator f hs.1.le).mono Ioi_subset_Ici_self
    have h1 := hd.inner ℝ (hasDerivWithinAt_const s (Ioi s) w)
    simpa only [inner_zero_right, zero_add] using h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hz_int
  rw [Ts.realOperator_zero_apply, intervalIntegral.integral_of_le ht] at hftc
  rw [← hftc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  dsimp only [z]
  rw [Ts.realOperator_generator_map f]

private lemma integrable_and_integral_le_of_ball_le
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))} {C : ℝ}
    (hC : 0 ≤ C)
    (hu_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hball : ∀ m : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
      (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ C) :
    Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ C := by
  have hmem : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp u
  have hlint : ∫⁻ x, ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x) ≤
      ENNReal.ofReal C := by
    have hmono : Monotone (fun m : ℕ ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x))) := by
      intro m₁ m₂ hm x
      dsimp only
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₁ + 1)
      · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m₂ + 1) := by
          simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
          have : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr hm
          linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hsup : (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x)) =
        fun x ↦ ⨆ m : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)).indicator
          (fun y ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) y)) x := by
      ext x
      apply le_antisymm
      · obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        refine le_iSup_of_le m ?_
        rw [Set.indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right]; linarith)]
      · refine iSup_le fun m ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hmeas_h : AEMeasurable
        (fun x ↦ ENNReal.ofReal ((u : EuclideanSpace ℝ (Fin d) → ℝ) x)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hmem.aemeasurable
    rw [hsup, lintegral_iSup' (fun m ↦ hmeas_h.indicator Metric.isOpen_ball.measurableSet)
      (ae_of_all _ fun x m₁ m₂ hm ↦ hmono hm x)]
    refine iSup_le fun m ↦ ?_
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        (m + 1))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hint_B : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (Metric.ball 0 (m + 1)) volume := (hmem.restrict _).integrable one_le_two
    rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae hu_nn)]
    exact ENNReal.ofReal_le_ofReal (hball m)
  have hu_int : Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine ⟨hmem.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hu_nn]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hu_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hu_int hu_nn]
  exact hlint

lemma truncated_average_orbit_nonneg_l1 (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    let h := (1 / ε) • ∫ s in Ioc 0 ε,
      (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator s f
    ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
    ∫ x, (h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro h
  let S := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  have hboch_int : IntegrableOn (fun s ↦ S.realOperator s f) (Ioc 0 ε) volume :=
    ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : _) := by
    refine ae_nonneg_of_forall_inner_nonneg _ fun v hv ↦ ?_
    dsimp only [h]
    rw [real_inner_smul_left]
    refine mul_nonneg (by positivity) ?_
    have hcomm := (innerSL ℝ v).integral_comp_comm hboch_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hcomm]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm, L2.inner_def, setIntegral_univ]
    refine integral_nonneg_of_ae ?_
    filter_upwards [truncatedSemigroup_nonneg hsys hρ hs.1.le hf_nn, hv] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg h2 h1
  have hball_le : ∀ m : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
      (h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro m
    set U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (m + 1)
    set v := ballIndicatorLp (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
    have hLHS : ∫ x in U, (h : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪h, v⟫_ℝ := by
      rw [L2.inner_def, setIntegral_univ, ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_ballIndicatorLp (0 : EuclideanSpace ℝ (Fin d)) (m + 1)] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]
      by_cases hxU : x ∈ U <;> simp [hxU, U]
    rw [hLHS]; dsimp only [h]
    rw [real_inner_smul_left]
    have hcomm := (innerSL ℝ v).integral_comp_comm hboch_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← hcomm]
    have hpt : ∀ s ∈ Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f) ≤
        ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro s hs
      rw [innerSL_apply_apply, real_inner_comm, L2.inner_def, setIntegral_univ]
      have hSs_nn := truncatedSemigroup_nonneg hsys hρ hs.1.le hf_nn
      obtain ⟨hSs_int, hSs_abs⟩ := truncatedSemigroup_l1_contraction hsys hρ hs.1.le hf_int
      have hSs_l1 : ∫ x, (S.realOperator s f : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
          ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        have h1 : ∫ x, (S.realOperator s f : EuclideanSpace ℝ (Fin d) → ℝ) x =
            ∫ x, |(S.realOperator s f : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
          integral_congr_ae (hSs_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
        have h2 : ∫ x, |(f : EuclideanSpace ℝ (Fin d) → ℝ) x| =
            ∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x :=
          integral_congr_ae (hf_nn.mono fun x hx ↦ abs_of_nonneg hx)
        linarith
      calc ∫ x, ⟪(S.realOperator s f : _) x, (v : _) x⟫_ℝ
          ≤ ∫ x, (S.realOperator s f : _) x := by
            refine integral_mono_ae (integrable_inner_L2 (S.realOperator s f) v) hSs_int ?_
            filter_upwards [coeFn_ballIndicatorLp (0 : EuclideanSpace ℝ (Fin d)) (m + 1),
              hSs_nn] with x h1 h2
            rw [RCLike.inner_apply, conj_trivial, h1]
            by_cases hxU : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
            · rw [Set.indicator_of_mem hxU, one_mul]
            · rw [Set.indicator_of_notMem hxU, zero_mul]; exact h2
        _ ≤ ∫ x, (f : _) x := hSs_l1
    have hcont_iv : ContinuousOn (fun s ↦ (innerSL ℝ v) (S.realOperator s f)) (Icc 0 ε) :=
      ((innerSL ℝ v).continuous.comp_continuousOn
        ((S.realOperator_continuousOn_Ici f).mono Icc_subset_Ici_self))
    have hint_iv : IntegrableOn (fun s ↦ (innerSL ℝ v) (S.realOperator s f)) (Ioc 0 ε) volume :=
      hcont_iv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on hint_iv
      (integrableOn_const (s := Ioc 0 ε) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε.le, sub_zero] at hmono
    calc (1 / ε) * ∫ s in Ioc 0 ε, (innerSL ℝ v) (S.realOperator s f)
        ≤ (1 / ε) * (ε * ∫ x, (f : _) x) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ∫ x, (f : _) x := by field_simp [hε.ne']
  obtain ⟨hh_int, hh_le⟩ :=
    integrable_and_integral_le_of_ball_le (integral_nonneg_of_ae hf_nn) hnn hball_le
  exact ⟨hnn, hh_int, hh_le⟩

private lemma truncatedNonlocalGenerator_measurable_and_bdd
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M₀ M₁ M₂ δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hf_bdd : ∀ x, |f x| ≤ M₀)
    (hf_lip : ∀ x h, ‖h‖ < δ → |f (x + h) - f x| ≤ M₁ * ‖h‖)
    (hf_c2 : ∀ x h, ‖h‖ < δ → |f (x + h) + f (x - h) - 2 * f x| ≤ M₂ * ‖h‖ ^ 2) :
    Measurable (truncatedNonlocalGenerator β α ψ κ ρ f) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |truncatedNonlocalGenerator β α ψ κ ρ f x| ≤ B := by
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, hC₂, Cρ, hCρ, Ctail, hCtail, hgen_ib⟩ :=
    nonlocalGenerator_integrable_and_bound hadm hκ
  obtain ⟨Λ, hΛ⟩ := exists_tailRate_bound hadm hρ
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  set B : ℝ :=
    (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) +
      (M₁ * L₄ * Cρ * δ' ^ (1 + ρ_κ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α)) +
      2 * (Λ : ℝ) * M₀
  have hB_nn : 0 ≤ B := by
    have hL₃ := hκ.L₃_pos.le; have hL₄ := hκ.L₄_pos.le; positivity
  have hj_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖z‖) :=
    (measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
      continuous_norm.measurable
  have hmeas : Measurable (truncatedNonlocalGenerator β α ψ κ ρ f) := by
    have hsm2 : StronglyMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
          (f (x + z) + f (x - z) - 2 * f x) * stableLikeRadialProfile β d α ψ ‖z‖) :=
      ((((hf_meas.comp (measurable_fst.add measurable_snd)).add
        (hf_meas.comp (measurable_fst.sub measurable_snd))).sub
        (measurable_const.mul (hf_meas.comp measurable_fst))).mul
        (hj_meas.comp measurable_snd)).stronglyMeasurable
    have hsm1 : StronglyMeasurable
        (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦
          (f (x + z) - f x) * (κ x (x + z) - κ x x) * stableLikeRadialProfile β d α ψ ‖z‖) :=
      ((((hf_meas.comp (measurable_fst.add measurable_snd)).sub
        (hf_meas.comp measurable_fst)).mul
        ((hκ.measurable_uncurry.comp (measurable_fst.prodMk
          (measurable_fst.add measurable_snd))).sub
          (hκ.measurable_uncurry.comp (measurable_fst.prodMk measurable_fst)))).mul
        (hj_meas.comp measurable_snd)).stronglyMeasurable
    have hdiag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
      hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
    have heq : truncatedNonlocalGenerator β α ψ κ ρ f = fun x ↦
        (1 / 2 : ℝ) * κ x x *
          (∫ z in Metric.closedBall 0 ρ, (f (x + z) + f (x - z) - 2 * f x) *
            stableLikeRadialProfile β d α ψ ‖z‖) +
        ∫ z in Metric.closedBall 0 ρ, (f (x + z) - f x) * (κ x (x + z) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖z‖ := by
      ext x; exact truncatedNonlocalGenerator_def β α ψ κ ρ f x
    rw [heq]
    exact ((measurable_const.mul hdiag).mul hsm2.integral_prod_right.measurable).add
      hsm1.integral_prod_right.measurable
  refine ⟨hmeas, B, hB_nn, fun x ↦ ?_⟩
  have hdecomp := nonlocalGenerator_sub_tail_eq_truncated hadm hρ hf_meas hM₀ hM₁ hM₂ hδ
    hf_bdd (hf_lip x) (hf_c2 x)
  have hng_bd := (hgen_ib hf_meas hM₀ hM₁ hM₂ hδ'_pos hδ'_le1 hf_bdd
    (fun z hz ↦ hf_lip x z (lt_of_lt_of_le hz (min_le_left δ 1)))
    (fun z hz ↦ hf_c2 x z (lt_of_lt_of_le hz (min_le_left δ 1)))).2.2
  have hK_bd : |∫ y, tailJumpKernel β α ψ κ ρ x y * f y| ≤ (Λ : ℝ) * M₀ := by
    have hJ_int := (hΛ x).1
    have hJ_nn : ∀ y, 0 ≤ tailJumpKernel β α ψ κ ρ x y := fun y ↦
      tailJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y
    calc |∫ y, tailJumpKernel β α ψ κ ρ x y * f y|
        ≤ ∫ y, |tailJumpKernel β α ψ κ ρ x y * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, tailJumpKernel β α ψ κ ρ x y * M₀ := by
          refine integral_mono_ae ?_ (hJ_int.mul_const M₀) (ae_of_all _ fun y ↦ ?_)
          · refine (hJ_int.mul_const M₀).mono'
              (continuous_abs.comp_aestronglyMeasurable
                (hJ_int.aestronglyMeasurable.mul hf_meas.aestronglyMeasurable))
              (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (hJ_nn y)]
            exact mul_le_mul_of_nonneg_left (hf_bdd y) (hJ_nn y)
          · dsimp only; rw [abs_mul, abs_of_nonneg (hJ_nn y)]
            exact mul_le_mul_of_nonneg_left (hf_bdd y) (hJ_nn y)
      _ = tailRate β α ψ κ ρ x * M₀ := by rw [integral_mul_const, tailRate_def]
      _ ≤ (Λ : ℝ) * M₀ := mul_le_mul_of_nonneg_right (hΛ x).2 hM₀
  have hR_bd : |tailRate β α ψ κ ρ x * f x| ≤ (Λ : ℝ) * M₀ := by
    rw [abs_mul, abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ x)]
    exact mul_le_mul (hΛ x).2 (hf_bdd x) (abs_nonneg _) (NNReal.coe_nonneg Λ)
  rw [← hdecomp]
  have h1 := abs_sub (nonlocalGenerator β α ψ κ f x)
    ((∫ y, tailJumpKernel β α ψ κ ρ x y * f y) - tailRate β α ψ κ ρ x * f x)
  have h2 := abs_sub (∫ y, tailJumpKernel β α ψ κ ρ x y * f y) (tailRate β α ψ κ ρ x * f x)
  dsimp only [B]; linarith

private lemma tilted_cutoff_properties (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 C_bump R : ℝ}
    (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ) (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1) (hCbump_nn : 0 ≤ C_bump)
    (hR : 4 * (K₀ + ρ + 1) ≤ R)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    (hCbump : ∀ x, |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 R) x| ≤ C_bump / R) :
    let ψR : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ unitQuinticBump 0 R x * Real.exp (φ x)
    (∀ x, |ψR x| ≤ Real.exp Mφ) ∧
      MemLp ψR 2 (volume.restrict Set.univ) ∧
      ψR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
        (∀ x h, ‖h‖ < δ → |ψR (x + h) - ψR x| ≤ M₁ * ‖h‖) ∧
        (∀ x h, ‖h‖ < δ → |ψR (x + h) + ψR (x - h) - 2 * ψR x| ≤ M₂' * ‖h‖ ^ 2)) ∧
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ ψR x ≤ M_L1 * Real.exp (φ x) + C_bump / R) := by
  intro ψR
  have hR_pos : 0 < R := by linarith
  have hexp_lip := lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) := hexp_lip.continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  have hbdd : ∀ x, |ψR x| ≤ Real.exp Mφ := fun x ↦ by
    dsimp only [ψR]; rw [abs_mul]
    calc |unitQuinticBump 0 R x| * |Real.exp (φ x)|
        ≤ 1 * Real.exp Mφ := mul_le_mul (abs_unitQuinticBump_le_one 0 R x)
          (hexp_bdd x) (abs_nonneg _) zero_le_one
      _ = Real.exp Mφ := one_mul _
  have hsupp : HasCompactSupport ψR := (hasCompactSupport_unitQuinticBump 0 hR_pos).mul_right
  have hmem2 : MemLp ψR 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact ((lipschitzWith_unitQuinticBump 0 hR_pos).continuous.mul
      hexp_cont).memLp_of_hasCompactSupport hsupp
  have hlip_ψ : ∀ x y, |ψR x - ψR y| ≤ ((16 / R + Lφ) * Real.exp Mφ) * ‖x - y‖ := fun x y ↦ by
    dsimp only [ψR]
    have hsplit : unitQuinticBump 0 R x * Real.exp (φ x) -
        unitQuinticBump 0 R y * Real.exp (φ y) =
        (unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x) +
        unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y)) := by ring
    rw [hsplit]
    have hb_diff : |unitQuinticBump 0 R x - unitQuinticBump 0 R y| ≤ (16 / R) * ‖x - y‖ := by
      have h := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos y (x - y)).1
      rwa [show y + (x - y) = x by abel] at h
    have he_diff : |Real.exp (φ x) - Real.exp (φ y)| ≤ Lφ * Real.exp Mφ * ‖x - y‖ := by
      have h := hexp_lip.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))]
        at h
      exact h
    calc |(unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x) +
            unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y))|
        ≤ |(unitQuinticBump 0 R x - unitQuinticBump 0 R y) * Real.exp (φ x)| +
            |unitQuinticBump 0 R y * (Real.exp (φ x) - Real.exp (φ y))| := abs_add_le _ _
      _ = |unitQuinticBump 0 R x - unitQuinticBump 0 R y| * |Real.exp (φ x)| +
            |unitQuinticBump 0 R y| * |Real.exp (φ x) - Real.exp (φ y)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (16 / R * ‖x - y‖) * Real.exp Mφ + 1 * (Lφ * Real.exp Mφ * ‖x - y‖) :=
          add_le_add (mul_le_mul hb_diff (hexp_bdd x) (abs_nonneg _) (by positivity))
            (mul_le_mul (abs_unitQuinticBump_le_one 0 R y) he_diff (abs_nonneg _) zero_le_one)
      _ = ((16 / R + Lφ) * Real.exp Mφ) * ‖x - y‖ := by ring
  have hdom : ψR ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
    refine mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hsupp
      (LipschitzWith.of_dist_le_mul (K := ((16 / R + Lφ) * Real.exp Mφ).toNNReal) fun x y ↦ ?_)
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    exact hlip_ψ x y
  have hdiff : ∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
      (∀ x h, ‖h‖ < δ → |ψR (x + h) - ψR x| ≤ M₁ * ‖h‖) ∧
      (∀ x h, ‖h‖ < δ → |ψR (x + h) + ψR (x - h) - 2 * ψR x| ≤ M₂' * ‖h‖ ^ 2) := by
    set δ : ℝ := min 1 (1 / (Lφ + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    set M₁ : ℝ := (16 / R + Lφ) * Real.exp Mφ
    set M₂' : ℝ := (1952 / R ^ 2 + Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂ +
        32 / R * Lφ) * Real.exp Mφ
    refine ⟨M₁, M₂', δ, by positivity, by positivity, hδ_pos, ?_, ?_⟩
    · intro x h _
      have h1 := hlip_ψ (x + h) x
      rwa [add_sub_cancel_left] at h1
    · intro x h hh
      dsimp only [ψR]
      set b := unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R
      set E : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (φ y)
      have hid : b (x + h) * E (x + h) + b (x - h) * E (x - h) - 2 * (b x * E x) =
          (b (x + h) + b (x - h) - 2 * b x) * E x +
          b x * (E (x + h) + E (x - h) - 2 * E x) +
          (b (x + h) - b x) * (E (x + h) - E x) +
          (b (x - h) - b x) * (E (x - h) - E x) := by ring
      rw [hid]
      have hLh_le1 : Lφ * ‖h‖ ≤ 1 := by
        have hh2 : ‖h‖ < 1 / (Lφ + 1) := hh.trans_le (min_le_right _ _)
        have hpos : 0 < Lφ + 1 := by linarith
        have hmul : (Lφ + 1) * ‖h‖ < 1 := by
          have := (lt_div_iff₀ hpos).mp hh2; linarith
        nlinarith [norm_nonneg h]
      have hb_diff := unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos x h
      have hb_neg : |b (x - h) - b x| ≤ 16 / R * ‖h‖ := by
        have h1 := (unitQuinticBump_diff_bounds (0 : EuclideanSpace ℝ (Fin d)) hR_pos x (-h)).1
        simpa only [← sub_eq_add_neg, norm_neg] using h1
      have hE_c2 : |E (x + h) + E (x - h) - 2 * E x| ≤
          (Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2 := by
        have hfac : E (x + h) + E (x - h) - 2 * E x =
            Real.exp (φ x) * (Real.exp (φ (x + h) - φ x) + Real.exp (φ (x - h) - φ x) - 2) := by
          dsimp only [E]
          rw [mul_sub, mul_add, ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]
          ring
        rw [hfac, abs_mul]
        have ha : |φ (x + h) - φ x| ≤ Lφ * ‖h‖ := hφ_lip x h
        have hb' : |φ (x - h) - φ x| ≤ Lφ * ‖h‖ := by
          have h1 := hφ_lip x (-h); simpa only [← sub_eq_add_neg, norm_neg] using h1
        have hab : |(φ (x + h) - φ x) + (φ (x - h) - φ x)| ≤ M₂ * ‖h‖ ^ 2 := by
          simpa only [show (φ (x + h) - φ x) + (φ (x - h) - φ x) =
            φ (x + h) + φ (x - h) - 2 * φ x by ring] using hφ_c2 x h
        have h2 := abs_exp_add_exp_sub_two_le hLh_le1 ha hb' hab
        calc |Real.exp (φ x)| * |Real.exp (φ (x + h) - φ x) + Real.exp (φ (x - h) - φ x) - 2|
            ≤ Real.exp Mφ * (Real.exp 3 * (Lφ * ‖h‖) ^ 2 + Real.exp 1 * (M₂ * ‖h‖ ^ 2)) :=
              mul_le_mul (hexp_bdd x) h2 (abs_nonneg _) (Real.exp_nonneg Mφ)
          _ = (Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2 := by ring
      have hE_pos : |E (x + h) - E x| ≤ Lφ * Real.exp Mφ * ‖h‖ := by
        have h1 := hexp_lip.dist_le_mul (x + h) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
          Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))] at h1
        exact h1
      have hE_neg : |E (x - h) - E x| ≤ Lφ * Real.exp Mφ * ‖h‖ := by
        have h1 := hexp_lip.dist_le_mul (x - h) x
        rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Real.coe_toNNReal _ (mul_nonneg hLφ (Real.exp_nonneg Mφ))] at h1
        exact h1
      have h1 : |(b (x + h) + b (x - h) - 2 * b x) * E x| ≤
          (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x + h) + b (x - h) - 2 * b x| * |E x|
            ≤ (1952 / R ^ 2 * ‖h‖ ^ 2) * Real.exp Mφ :=
              mul_le_mul hb_diff.2 (hexp_bdd x) (abs_nonneg _) (by positivity)
          _ = (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h2 : |b x * (E (x + h) + E (x - h) - 2 * E x)| ≤
          ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b x| * |E (x + h) + E (x - h) - 2 * E x|
            ≤ 1 * ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ * ‖h‖ ^ 2) :=
              mul_le_mul (abs_unitQuinticBump_le_one 0 R x) hE_c2 (abs_nonneg _) zero_le_one
          _ = ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h3 : |(b (x + h) - b x) * (E (x + h) - E x)| ≤
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x + h) - b x| * |E (x + h) - E x|
            ≤ (16 / R * ‖h‖) * (Lφ * Real.exp Mφ * ‖h‖) :=
              mul_le_mul hb_diff.1 hE_pos (abs_nonneg _) (by positivity)
          _ = (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      have h4 : |(b (x - h) - b x) * (E (x - h) - E x)| ≤
          (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by
        rw [abs_mul]
        calc |b (x - h) - b x| * |E (x - h) - E x|
            ≤ (16 / R * ‖h‖) * (Lφ * Real.exp Mφ * ‖h‖) :=
              mul_le_mul hb_neg hE_neg (abs_nonneg _) (by positivity)
          _ = (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 := by ring
      calc |(b (x + h) + b (x - h) - 2 * b x) * E x +
            b x * (E (x + h) + E (x - h) - 2 * E x) +
            (b (x + h) - b x) * (E (x + h) - E x) +
            (b (x - h) - b x) * (E (x - h) - E x)|
          ≤ |(b (x + h) + b (x - h) - 2 * b x) * E x +
              b x * (E (x + h) + E (x - h) - 2 * E x) +
              (b (x + h) - b x) * (E (x + h) - E x)| +
            |(b (x - h) - b x) * (E (x - h) - E x)| := abs_add_le _ _
        _ ≤ |(b (x + h) + b (x - h) - 2 * b x) * E x +
              b x * (E (x + h) + E (x - h) - 2 * E x)| +
            |(b (x + h) - b x) * (E (x + h) - E x)| +
            |(b (x - h) - b x) * (E (x - h) - E x)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |(b (x + h) + b (x - h) - 2 * b x) * E x| +
            |b x * (E (x + h) + E (x - h) - 2 * E x)| +
            |(b (x + h) - b x) * (E (x + h) - E x)| +
            |(b (x - h) - b x) * (E (x - h) - E x)| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ M₂' * ‖h‖ ^ 2 := by
            linarith [h1, h2, h3, h4, show M₂' * ‖h‖ ^ 2 =
              (1952 / R ^ 2 * Real.exp Mφ) * ‖h‖ ^ 2 +
              ((Real.exp 3 * Lφ ^ 2 + Real.exp 1 * M₂) * Real.exp Mφ) * ‖h‖ ^ 2 +
              (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 +
              (16 / R * Lφ * Real.exp Mφ) * ‖h‖ ^ 2 by dsimp only [M₂']; ring]
  have hgen_le : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ ψR x ≤
      M_L1 * Real.exp (φ x) + C_bump / R := by
    intro x
    by_cases hx : ‖x‖ ≤ R / 2 - ρ
    · have hcoinc : truncatedNonlocalGenerator β α ψ κ ρ ψR x =
          truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x := by
        rw [truncatedNonlocalGenerator_def, truncatedNonlocalGenerator_def]
        have hx0 : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R x = 1 :=
          unitQuinticBump_eq_one_of_norm_le hR_pos
            (by simpa only [sub_zero] using (show ‖x‖ ≤ R / 2 by linarith))
        congr 1
        · congr 1
          refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hxp : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x + h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_add_le x h).trans (by linarith))
          have hxm : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x - h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_sub_le x h).trans (by linarith))
          dsimp only [ψR]; rw [hxp, hxm, hx0, one_mul, one_mul, one_mul]
        · refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hxp : unitQuinticBump (0 : EuclideanSpace ℝ (Fin d)) R (x + h) = 1 :=
            unitQuinticBump_eq_one_of_norm_le hR_pos (by
              rw [sub_zero]; exact (norm_add_le x h).trans (by linarith))
          dsimp only [ψR]; rw [hxp, hx0, one_mul, one_mul]
      rw [hcoinc]
      have h2 : 0 ≤ C_bump / R := div_nonneg hCbump_nn hR_pos.le
      linarith [hM_L1_bd x]
    · push Not at hx
      have hfar : K₀ + ρ < ‖x‖ := by linarith
      have hcoinc : truncatedNonlocalGenerator β α ψ κ ρ ψR x =
          truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 R) x := by
        rw [truncatedNonlocalGenerator_def, truncatedNonlocalGenerator_def]
        have hφx : φ x = 0 := hφ_supp x (by linarith)
        congr 1
        · congr 1
          refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hφp : φ (x + h) = 0 := hφ_supp (x + h) (by
            have htri := norm_add_le (x + h) (-h)
            rw [add_neg_cancel_right, norm_neg] at htri; linarith)
          have hφm : φ (x - h) = 0 := hφ_supp (x - h) (by
            have htri := norm_add_le (x - h) h
            rw [sub_add_cancel] at htri; linarith)
          dsimp only [ψR]; rw [hφp, hφm, hφx, Real.exp_zero, mul_one, mul_one, mul_one]
        · refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun h hh ↦ ?_
          have hhρ : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          have hφp : φ (x + h) = 0 := hφ_supp (x + h) (by
            have htri := norm_add_le (x + h) (-h)
            rw [add_neg_cancel_right, norm_neg] at htri; linarith)
          dsimp only [ψR]; rw [hφp, hφx, Real.exp_zero, mul_one, mul_one]
      rw [hcoinc]
      have hbd := (le_abs_self _).trans (hCbump x)
      have h1 : 0 ≤ M_L1 * Real.exp (φ x) := mul_nonneg hM_L1 (Real.exp_nonneg _)
      linarith
  exact ⟨hbdd, hmem2, hdom, hdiff, hgen_le⟩

private lemma inner_truncatedGenerator_tilted_cutoff_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ M_L1 ε M₁ M₂' δ : ℝ} (hε : 0 ≤ ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂'_nn : 0 ≤ M₂') (hδ_pos : 0 < δ)
    (hexp_cont : Continuous (fun x ↦ Real.exp (φ x)))
    (hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ)
    (hη_dom : η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hη_bdd : ∀ x, |η x| ≤ Real.exp Mφ)
    (hη_lip : ∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖)
    (hη_c2 : ∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂' * ‖h‖ ^ 2)
    (hη_gen_le : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ η x ≤ M_L1 * Real.exp (φ x) + ε)
    {ηLp : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hηLp_ae : η =ᵐ[volume] (ηLp : EuclideanSpace ℝ (Fin d) → ℝ))
    (h : (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {s : ℝ} (hs : 0 ≤ s) :
    let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
    ⟪Tρ.generator ⟨Tρ.realOperator s h.1, by
        rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩, ηLp⟫_ℝ ≤
      M_L1 * (∫ x, Real.exp (φ x) * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
      ε * ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  intro Tρ
  obtain ⟨htgen_meas, B_gen, _, hB_gen⟩ :=
    truncatedNonlocalGenerator_measurable_and_bdd hsys.admissible hρ hη_dom.1
      (Real.exp_nonneg Mφ) hM₁_nn hM₂'_nn hδ_pos hη_bdd hη_lip hη_c2
  have hTs_mem : Tρ.realOperator s h.1 ∈ (truncatedGenerator hsys hρ).domain := by
    rw [← truncatedSemigroup_generator hsys hρ, Tρ.generator_domain]
    exact Tρ.realOperator_mem_domain h.2
  have hgen_eq := linearPMap_apply_eq_of_eq (truncatedSemigroup_generator hsys hρ)
    (by rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2) hTs_mem
  rw [hgen_eq]
  have hTs_nn := truncatedSemigroup_nonneg hsys hρ hs hh_nn
  obtain ⟨hTs_int, hTs_abs⟩ := truncatedSemigroup_l1_contraction hsys hρ hs hh_int
  rw [inner_truncatedGenerator_eq_integral_truncatedNonlocalGenerator hsys hρ
    ⟨Tρ.realOperator s h.1, hTs_mem⟩ hTs_int hη_dom hηLp_ae
    (Real.exp_nonneg Mφ) hM₁_nn hM₂'_nn hδ_pos hη_bdd hη_lip hη_c2]
  have hTs_exp_int : Integrable
      (fun x ↦ Real.exp (φ x) * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
      volume := by
    refine (hTs_int.norm.const_mul (Real.exp Mφ)).mono'
      (hexp_cont.measurable.aestronglyMeasurable.mul hTs_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
  have hLHS_int : Integrable (fun x ↦
      (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        truncatedNonlocalGenerator β α ψ κ ρ η x) volume := by
    refine (hTs_int.norm.const_mul B_gen).mono'
      (hTs_int.aestronglyMeasurable.mul htgen_meas.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B_gen]
    exact mul_le_mul_of_nonneg_left (hB_gen x) (abs_nonneg _)
  have hRHS_int : Integrable (fun x ↦
      M_L1 * (Real.exp (φ x) * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
        ε * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
    (hTs_exp_int.const_mul M_L1).add (hTs_int.const_mul ε)
  have hTs_l1 : ∫ x, (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    have h1 : ∫ x, (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
        ∫ x, |(Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
      integral_congr_ae (hTs_nn.mono fun x hx ↦ (abs_of_nonneg hx).symm)
    have h2 : ∫ x, |(h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| =
        ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      integral_congr_ae (hh_nn.mono fun x hx ↦ abs_of_nonneg hx)
    linarith [hTs_abs]
  have h_add_eq : ∫ x, (M_L1 * (Real.exp (φ x) *
        (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
        ε * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      M_L1 * (∫ x, Real.exp (φ x) *
        (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
      ε * ∫ x, (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [integral_add (hTs_exp_int.const_mul M_L1) (hTs_int.const_mul ε),
      integral_const_mul, integral_const_mul]
  calc ∫ x, (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          truncatedNonlocalGenerator β α ψ κ ρ η x
      ≤ ∫ x, (M_L1 * (Real.exp (φ x) *
          (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
          ε * (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
        refine integral_mono_ae hLHS_int hRHS_int ?_
        filter_upwards [hTs_nn] with x hx
        have hpt := mul_le_mul_of_nonneg_left (hη_gen_le x) hx
        linarith
    _ = M_L1 * (∫ x, Real.exp (φ x) *
          (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
        ε * ∫ x, (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := h_add_eq
    _ ≤ M_L1 * (∫ x, Real.exp (φ x) *
          (Tρ.realOperator s h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) +
        ε * ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hTs_l1 hε)

private lemma inner_tilted_cutoff_le_integral_bound
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ M_L1 ε M₁ M₂' δ r : ℝ} (hε : 0 ≤ ε)
    (hM₁_nn : 0 ≤ M₁) (hM₂'_nn : 0 ≤ M₂') (hδ_pos : 0 < δ) (hr : 0 ≤ r)
    (hexp_cont : Continuous (fun x ↦ Real.exp (φ x)))
    (hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ)
    (hη_dom : η ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hη_bdd : ∀ x, |η x| ≤ Real.exp Mφ)
    (hη_le_exp : ∀ x, η x ≤ Real.exp (φ x))
    (hη_lip : ∀ x h, ‖h‖ < δ → |η (x + h) - η x| ≤ M₁ * ‖h‖)
    (hη_c2 : ∀ x h, ‖h‖ < δ → |η (x + h) + η (x - h) - 2 * η x| ≤ M₂' * ‖h‖ ^ 2)
    (hη_gen_le : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ η x ≤ M_L1 * Real.exp (φ x) + ε)
    {ηLp : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hηLp_ae : η =ᵐ[volume] (ηLp : EuclideanSpace ℝ (Fin d) → ℝ))
    (h : (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {I : ℝ → ℝ} (hI_int : IntegrableOn I (Ioc 0 r) volume)
    (hI_eq : ∀ s, 0 ≤ s → I s = ∫ x, Real.exp (φ x) *
      ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator s h.1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ⟪(truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator r h.1, ηLp⟫_ℝ ≤
      I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
        r * ε * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  have hftc := inner_semigroup_sub_eq_integral_generator Tρ h ηLp hr
  have hI0_le : ⟪h.1, ηLp⟫_ℝ ≤ I 0 := by
    rw [hI_eq 0 le_rfl, Tρ.realOperator_zero_apply, L2.inner_def, setIntegral_univ]
    have h0 : ∫ x, ⟪(h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (ηLp : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x, η x * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hηLp_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    rw [h0]
    have h1 : Integrable (fun x ↦ η x * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
      refine (hh_int.norm.const_mul (Real.exp Mφ)).mono'
        (hη_dom.1.aestronglyMeasurable.mul hh_int.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hη_bdd x) (abs_nonneg _)
    have h2 : Integrable
        (fun x ↦ Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
      refine (hh_int.norm.const_mul (Real.exp Mφ)).mono'
        (hexp_cont.measurable.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
    refine integral_mono_ae h1 h2 ?_
    filter_upwards [hh_nn] with x hx
    exact mul_le_mul_of_nonneg_right (hη_le_exp x) hx
  have hgen_pt : ∀ s ∈ Ioc 0 r,
      ⟪Tρ.generator ⟨Tρ.realOperator s h.1, by
          rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩, ηLp⟫_ℝ ≤
        M_L1 * I s + ε * ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro s hs
    have hstep := inner_truncatedGenerator_tilted_cutoff_le hsys hρ hε hM₁_nn hM₂'_nn
      hδ_pos hexp_cont hexp_bdd hη_dom hη_bdd hη_lip hη_c2 hη_gen_le hηLp_ae h hh_nn hh_int
      hs.1.le
    simpa only [← hI_eq s hs.1.le] using hstep
  have hLHS_int_t : IntegrableOn (fun s ↦
      ⟪Tρ.generator ⟨Tρ.realOperator s h.1, by
          rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩, ηLp⟫_ℝ)
      (Ioc 0 r) volume := by
    let z := Tρ.generator ⟨h.1, by rw [Tρ.generator_domain]; exact h.2⟩
    have hc : ContinuousOn (fun s ↦ ⟪Tρ.realOperator s z, ηLp⟫_ℝ) (Icc 0 r) :=
      ((Tρ.realOperator_continuousOn_Ici z).mono Icc_subset_Ici_self).inner continuousOn_const
    refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioc
    dsimp only [z]; rw [Tρ.realOperator_generator_map h]
  let c₀ : ℝ := ε * ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hRHS_int_t : IntegrableOn (fun s ↦ M_L1 * I s + c₀) (Ioc 0 r) volume :=
    (hI_int.const_mul M_L1).add
      (integrableOn_const (s := Ioc 0 r) (hs := measure_Ioc_lt_top.ne))
  have hRHS_eq : ∫ s in Ioc 0 r, (M_L1 * I s + c₀) = M_L1 * (∫ s in Ioc 0 r, I s) + r * c₀ := by
    rw [integral_add (hI_int.const_mul M_L1)
      (integrableOn_const (s := Ioc 0 r) (hs := measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hr, sub_zero]
  have hint_le : ∫ s in Ioc 0 r, ⟪Tρ.generator ⟨Tρ.realOperator s h.1, by
        rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩, ηLp⟫_ℝ ≤
      M_L1 * (∫ s in Ioc 0 r, I s) + r * c₀ :=
    (setIntegral_mono_on hLHS_int_t hRHS_int_t measurableSet_Ioc hgen_pt).trans_eq hRHS_eq
  calc ⟪Tρ.realOperator r h.1, ηLp⟫_ℝ
      = ⟪h.1, ηLp⟫_ℝ + ∫ s in Ioc 0 r, ⟪Tρ.generator ⟨Tρ.realOperator s h.1, by
          rw [Tρ.generator_domain]; exact Tρ.realOperator_mem_domain h.2⟩, ηLp⟫_ℝ := by
        linarith [hftc]
    _ ≤ I 0 + (M_L1 * (∫ s in Ioc 0 r, I s) + r * c₀) := add_le_add hI0_le hint_le
    _ = I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * ε * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by dsimp only [c₀]; ring

private lemma tilted_truncatedSemigroup_l1_growth_domain
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 C_bump : ℝ} (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ)
    (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1) (hCbump_nn : 0 ≤ C_bump)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    (hCbump : ∀ {m : ℝ}, 1 ≤ m → ∀ x,
      |truncatedNonlocalGenerator β α ψ κ ρ (unitQuinticBump 0 m) x| ≤ C_bump / m)
    {t : ℝ} (ht : 0 ≤ t)
    (h : (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.domain)
    (hh_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hh_int : Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    ∫ x, Real.exp (φ x) *
        ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t h.1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      Real.exp (M_L1 * t) * ∫ x, Real.exp (φ x) * (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) :=
    (lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip).continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let rad : ℕ → ℝ := fun m ↦ (m : ℝ) + 4 * (K₀ + ρ + 1)
  have hrad_ge4 : ∀ m : ℕ, 4 * (K₀ + ρ + 1) ≤ rad m := fun m ↦ by dsimp only [rad]; linarith
  have hrad_ge1 : ∀ m : ℕ, 1 ≤ rad m := fun m ↦ by linarith [hrad_ge4 m]
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ lt_of_lt_of_le zero_lt_one (hrad_ge1 m)
  let ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
    unitQuinticBump 0 (rad m) x * Real.exp (φ x)
  have hprops : ∀ m, (∀ x, |ψm m x| ≤ Real.exp Mφ) ∧
      MemLp (ψm m) 2 (volume.restrict Set.univ) ∧
      ψm m ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
      (∃ M₁ M₂' δ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂' ∧ 0 < δ ∧
        (∀ x h, ‖h‖ < δ → |ψm m (x + h) - ψm m x| ≤ M₁ * ‖h‖) ∧
        (∀ x h, ‖h‖ < δ → |ψm m (x + h) + ψm m (x - h) - 2 * ψm m x| ≤ M₂' * ‖h‖ ^ 2)) ∧
      (∀ x, truncatedNonlocalGenerator β α ψ κ ρ (ψm m) x ≤
        M_L1 * Real.exp (φ x) + C_bump / rad m) := fun m ↦
    tilted_cutoff_properties hsys.admissible hρ hK₀ hLφ hM₂ hM_L1 hCbump_nn (hrad_ge4 m)
      hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd (hCbump (hrad_ge1 m))
  let ψLp : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun m ↦ (hprops m).2.1.toLp (ψm m)
  have hψLp_ae : ∀ m, ψm m =ᵐ[volume] (ψLp m : EuclideanSpace ℝ (Fin d) → ℝ) := fun m ↦
    (ae_of_ae_restrict_univ (hprops m).2.1.coeFn_toLp).symm
  let I : ℝ → ℝ := fun r ↦ if 0 ≤ r then
    ∫ x, Real.exp (φ x) * (Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x else 0
  have hIm_tend : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun m : ℕ ↦ ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ) atTop (nhds (I r)) := by
    intro r hr
    simp only [I, hr, ite_true]
    have hTr_int := (truncatedSemigroup_l1_contraction hsys hρ hr hh_int).1
    have hrew : (fun m : ℕ ↦ ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ) =
        fun m ↦ ∫ x, ψm m x * (Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      ext m
      rw [L2.inner_def, setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hψLp_ae m] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Real.exp Mφ * |(Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x|)
      (fun m ↦ ((hprops m).2.2.1.1.aestronglyMeasurable.mul hTr_int.aestronglyMeasurable))
      (hTr_int.norm.const_mul (Real.exp Mφ))
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hprops m).1 x) (abs_nonneg _))
      (ae_of_all _ fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : ‖x - 0‖ ≤ rad m / 2 := by
      rw [sub_zero]; dsimp only [rad]
      have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    dsimp only [ψm]
    rw [unitQuinticBump_eq_one_of_norm_le (hrad_pos m) h1, one_mul]
  have hI_meas : Measurable I := by
    have hcont_m : ∀ m : ℕ, Measurable (fun r : ℝ ↦
        if 0 ≤ r then ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ else 0) := fun m ↦ by
      have h1 : ContinuousOn (fun r : ℝ ↦ ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ) (Ici 0) :=
        (Tρ.realOperator_continuousOn_Ici h.1).inner continuousOn_const
      have hcont_ext : Continuous (fun r : ℝ ↦ ⟪Tρ.realOperator (max r 0) h.1, ψLp m⟫_ℝ) :=
        continuousOn_univ.mp
          (h1.comp (continuous_id.max continuous_const).continuousOn (fun r _ ↦ le_max_right r 0))
      have h2 : (fun r : ℝ ↦ if 0 ≤ r then ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ else 0) =
          (Ici (0 : ℝ)).indicator (fun r ↦ ⟪Tρ.realOperator (max r 0) h.1, ψLp m⟫_ℝ) := by
        ext r; by_cases hr : 0 ≤ r <;> simp [hr]
      rw [h2]
      exact hcont_ext.measurable.indicator measurableSet_Ici
    refine measurable_of_tendsto_metrizable hcont_m (tendsto_pi_nhds.mpr fun r ↦ ?_)
    by_cases hr : 0 ≤ r
    · simpa only [hr, ite_true] using hIm_tend r hr
    · simp [I, hr]
  have hI_nn : ∀ r ∈ Icc 0 t, 0 ≤ I r := fun r hr ↦ by
    simp only [I, hr.1, ite_true]
    refine integral_nonneg_of_ae ?_
    filter_upwards [truncatedSemigroup_nonneg hsys hρ hr.1 hh_nn] with x hx
    exact mul_nonneg (Real.exp_nonneg _) hx
  let B : ℝ := Real.exp Mφ * ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
  have hI_bdd : ∀ r ∈ Icc 0 t, I r ≤ B := fun r hr ↦ by
    simp only [I, hr.1, ite_true]
    have hTr_nn := truncatedSemigroup_nonneg hsys hρ hr.1 hh_nn
    obtain ⟨hTr_int, hTr_abs⟩ := truncatedSemigroup_l1_contraction hsys hρ hr.1 hh_int
    have hTr_exp_int : Integrable (fun x ↦
        Real.exp (φ x) * (Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
      refine (hTr_int.norm.const_mul (Real.exp Mφ)).mono'
        (hexp_cont.measurable.aestronglyMeasurable.mul hTr_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
    calc ∫ x, Real.exp (φ x) * (Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
        ≤ ∫ x, Real.exp Mφ * |(Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
          refine integral_mono_ae hTr_exp_int (hTr_int.abs.const_mul (Real.exp Mφ)) ?_
          filter_upwards [hTr_nn] with x hx
          rw [abs_of_nonneg hx]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))) hx
      _ = Real.exp Mφ * ∫ x, |(Tρ.realOperator r h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
          integral_const_mul _ _
      _ ≤ Real.exp Mφ * ∫ x, |(h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x| :=
          mul_le_mul_of_nonneg_left hTr_abs (Real.exp_nonneg Mφ)
      _ = B := by
          dsimp only [B]; congr 1
          exact integral_congr_ae (hh_nn.mono fun x hx ↦ abs_of_nonneg hx)
  have hI_int_Ioc : ∀ r ∈ Icc 0 t, IntegrableOn I (Ioc 0 r) volume := fun r hr ↦ by
    refine (integrableOn_const (s := Ioc 0 r) (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      hI_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsm : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.trans hr.2⟩
    rw [Real.norm_of_nonneg (hI_nn s hsm)]
    exact hI_bdd s hsm
  have hgron : ∀ r ∈ Icc 0 t, I r ≤ I 0 + M_L1 * ∫ s in Ioc 0 r, I s := by
    intro r hr
    have hm_le : ∀ m : ℕ, ⟪Tρ.realOperator r h.1, ψLp m⟫_ℝ ≤
        I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump / rad m) * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := fun m ↦ by
      obtain ⟨M₁, M₂', δ, hM₁_nn, hM₂'_nn, hδ_pos, hψ_lip, hψ_c2⟩ := (hprops m).2.2.2.1
      refine inner_tilted_cutoff_le_integral_bound hsys hρ
        (div_nonneg hCbump_nn (hrad_pos m).le) hM₁_nn hM₂'_nn hδ_pos hr.1 hexp_cont hexp_bdd
        (hprops m).2.2.1 (hprops m).1 (fun x ↦ ?_) hψ_lip hψ_c2 (hprops m).2.2.2.2
        (hψLp_ae m) h hh_nn hh_int (hI_int_Ioc r hr)
        (fun s hs ↦ by simp only [I, hs, ite_true]; rfl)
      dsimp only [ψm]
      calc unitQuinticBump 0 (rad m) x * Real.exp (φ x)
          ≤ 1 * Real.exp (φ x) := mul_le_mul_of_nonneg_right
            (unitQuinticBump_le_one 0 (rad m) x) (Real.exp_nonneg _)
        _ = Real.exp (φ x) := one_mul _
    have hrad_tend : Tendsto (fun m : ℕ ↦
        I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump / rad m) * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x)) atTop
        (nhds (I 0 + M_L1 * (∫ s in Ioc 0 r, I s) +
          r * (C_bump * 0) * (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x))) := by
      have h1 : Tendsto (fun m : ℕ ↦ (rad m)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ ↦ C_bump / rad m) atTop (nhds (C_bump * 0)) := by
        simpa only [div_eq_mul_inv] using h1.const_mul C_bump
      exact tendsto_const_nhds.add ((h2.const_mul r).mul_const _)
    simp only [mul_zero, zero_mul, add_zero] at hrad_tend
    exact le_of_tendsto_of_tendsto (hIm_tend r hr.1) hrad_tend (Eventually.of_forall hm_le)
  have hres := integral_gronwall_le hM_L1 hI_meas hI_nn hI_bdd hgron ⟨ht, le_rfl⟩
  simpa only [I, ht, le_rfl, ite_true, Tρ.realOperator_zero_apply, mul_comm] using hres

/-- **Exponentially Tilted $L^1$ Growth Bound for the Truncated Semigroup**:
For any compactly supported $C^2$-bounded test function $\varphi$ satisfying
$\mathcal{L}_\rho(e^\varphi) \le M_1 e^\varphi$, and any nonnegative $g \in L^1 \cap L^2$,
$$\int e^{\varphi(x)} (P_t^{(\rho)} g)(x)\,dx \le e^{M_1 t} \int e^{\varphi(x)} g(x)\,dx.$$ -/
theorem tilted_truncatedSemigroup_l1_growth (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mφ K₀ Lφ M₂ M_L1 : ℝ} (hMφ : 0 ≤ Mφ) (hK₀ : 0 < K₀) (hLφ : 0 ≤ Lφ)
    (hM₂ : 0 ≤ M₂) (hM_L1 : 0 ≤ M_L1)
    (hφ_bdd : ∀ x, |φ x| ≤ Mφ)
    (hφ_supp : ∀ x, K₀ ≤ ‖x‖ → φ x = 0)
    (hφ_lip : ∀ x h, |φ (x + h) - φ x| ≤ Lφ * ‖h‖)
    (hφ_c2 : ∀ x h, |φ (x + h) + φ (x - h) - 2 * φ x| ≤ M₂ * ‖h‖ ^ 2)
    (hM_L1_bd : ∀ x, truncatedNonlocalGenerator β α ψ κ ρ (fun y ↦ Real.exp (φ y)) x ≤
      M_L1 * Real.exp (φ x))
    {t : ℝ} (ht : 0 ≤ t)
    {g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_int : Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (fun x ↦ Real.exp (φ x) *
        ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t g :
          EuclideanSpace ℝ (Fin d) → ℝ) x) volume ∧
      ∫ x, Real.exp (φ x) *
          ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t g :
            EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        Real.exp (M_L1 * t) * ∫ x, Real.exp (φ x) * (g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have _ := hMφ
  have hexp_cont : Continuous (fun x ↦ Real.exp (φ x)) :=
    (lipschitzWith_exp_comp hLφ hφ_bdd hφ_lip).continuous
  have hexp_bdd : ∀ x, |Real.exp (φ x)| ≤ Real.exp Mφ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hφ_bdd x))
  let Tρ := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  have hTg_int : Integrable (fun x ↦ Real.exp (φ x) *
      (Tρ.realOperator t g : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
    obtain ⟨h1, _⟩ := truncatedSemigroup_l1_contraction hsys hρ ht hg_int
    refine (h1.norm.const_mul (Real.exp Mφ)).mono'
      (hexp_cont.measurable.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
  refine ⟨hTg_int, ?_⟩
  obtain ⟨C_bump, hCbump_nn, hCbump⟩ :=
    truncatedNonlocalGenerator_unitQuinticBump_bound hsys.admissible hρ
  let rad : ℕ → ℝ := fun m ↦ (m : ℝ) + 4 * (K₀ + ρ + 1)
  have hrad_ge4 : ∀ m : ℕ, 4 * (K₀ + ρ + 1) ≤ rad m := fun m ↦ by dsimp only [rad]; linarith
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ by linarith [hrad_ge4 m]
  let ψm : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
    unitQuinticBump 0 (rad m) x * Real.exp (φ x)
  have hψm_cont : ∀ m, Continuous (ψm m) := fun m ↦
    (lipschitzWith_unitQuinticBump 0 (hrad_pos m)).continuous.mul hexp_cont
  have hψm_mem2 : ∀ m, MemLp (ψm m) 2 (volume.restrict Set.univ) := fun m ↦ by
    rw [Measure.restrict_univ]
    exact (hψm_cont m).memLp_of_hasCompactSupport
      ((hasCompactSupport_unitQuinticBump 0 (hrad_pos m)).mul_right)
  have hψm_bdd : ∀ m x, |ψm m x| ≤ Real.exp Mφ := fun m x ↦ by
    dsimp only [ψm]; rw [abs_mul]
    calc |unitQuinticBump 0 (rad m) x| * |Real.exp (φ x)|
        ≤ 1 * Real.exp Mφ := mul_le_mul (abs_unitQuinticBump_le_one 0 (rad m) x)
          (hexp_bdd x) (abs_nonneg _) zero_le_one
      _ = Real.exp Mφ := one_mul _
  let ψLp : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun m ↦ (hψm_mem2 m).toLp (ψm m)
  have hψLp_ae : ∀ m, ψm m =ᵐ[volume] (ψLp m : EuclideanSpace ℝ (Fin d) → ℝ) := fun m ↦
    (ae_of_ae_restrict_univ (hψm_mem2 m).coeFn_toLp).symm
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let gSeq : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun n ↦
    (1 / ε n) • ∫ s in Ioc 0 (ε n), Tρ.realOperator s g
  have hg_dom : ∀ n, gSeq n ∈ Tρ.domain := fun n ↦
    Tρ.domain.smul_mem (1 / ε n) (Tρ.integral_orbit_mem_domain g (ε n))
  have hg_lim : Tendsto gSeq atTop (nhds g) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (Tρ.tendsto_average_orbit_zero g).comp hε_tend
  have hw₀_mem2 : MemLp (fun x ↦ Real.exp (φ x) - 1) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hsupp : HasCompactSupport (fun x ↦ Real.exp (φ x) - 1) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K₀)
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hx (by dsimp only; rw [hφ_supp x hlt.le, Real.exp_zero, sub_self])
    exact (hexp_cont.sub continuous_const).memLp_of_hasCompactSupport hsupp
  let w₀Lp : Lp ℝ 2 (volume.restrict Set.univ) := hw₀_mem2.toLp (fun x ↦ Real.exp (φ x) - 1)
  have hw₀_ae : (fun x ↦ Real.exp (φ x) - 1) =ᵐ[volume]
      (w₀Lp : EuclideanSpace ℝ (Fin d) → ℝ) := (ae_of_ae_restrict_univ hw₀_mem2.coeFn_toLp).symm
  have hexp_split : ∀ (u : Lp ℝ 2 (volume.restrict Set.univ)),
      Integrable (u : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ∫ x, Real.exp (φ x) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (∫ x, (u : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪u, w₀Lp⟫_ℝ := by
    intro u hu_int
    have h1 : ⟪u, w₀Lp⟫_ℝ = ∫ x, (Real.exp (φ x) - 1) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [L2.inner_def, setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hw₀_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    have hint_diff : Integrable (fun x ↦
        (Real.exp (φ x) - 1) * (u : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
      refine (integrable_inner_L2 u w₀Lp).congr ?_
      filter_upwards [hw₀_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    rw [h1, ← integral_add hu_int hint_diff]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hcutoff_le : ∀ m : ℕ, ⟪Tρ.realOperator t g, ψLp m⟫_ℝ ≤
      Real.exp (M_L1 * t) * ∫ x, Real.exp (φ x) * (g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro m
    have hbound_n : ∀ n : ℕ, ⟪Tρ.realOperator t (gSeq n), ψLp m⟫_ℝ ≤
        Real.exp (M_L1 * t) *
          ((∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪gSeq n, w₀Lp⟫_ℝ) := fun n ↦ by
      have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
      obtain ⟨h1, h2, h3⟩ := truncated_average_orbit_nonneg_l1 hsys hρ hε_pos hg_nn hg_int
      have hTn_nn := truncatedSemigroup_nonneg hsys hρ ht h1
      have hTn_int := (truncatedSemigroup_l1_contraction hsys hρ ht h2).1
      have hdom_n := tilted_truncatedSemigroup_l1_growth_domain hsys hρ hK₀ hLφ hM₂ hM_L1
        hCbump_nn hφ_bdd hφ_supp hφ_lip hφ_c2 hM_L1_bd hCbump ht ⟨gSeq n, hg_dom n⟩ h1 h2
      have hinner_le : ⟪Tρ.realOperator t (gSeq n), ψLp m⟫_ℝ ≤
          ∫ x, Real.exp (φ x) *
            (Tρ.realOperator t (gSeq n) : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [L2.inner_def, setIntegral_univ]
        have hR : Integrable (fun x ↦ Real.exp (φ x) *
            (Tρ.realOperator t (gSeq n) : EuclideanSpace ℝ (Fin d) → ℝ) x) volume := by
          refine (hTn_int.norm.const_mul (Real.exp Mφ)).mono'
            (hexp_cont.measurable.aestronglyMeasurable.mul hTn_int.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hexp_bdd x) (abs_nonneg _)
        refine integral_mono_ae (integrable_inner_L2 (Tρ.realOperator t (gSeq n)) (ψLp m)) hR ?_
        filter_upwards [hψLp_ae m, hTn_nn] with x hψx hnn
        rw [RCLike.inner_apply, conj_trivial, ← hψx]
        dsimp only [ψm]
        have hle : unitQuinticBump 0 (rad m) x * Real.exp (φ x) ≤ Real.exp (φ x) := by
          calc unitQuinticBump 0 (rad m) x * Real.exp (φ x)
              ≤ 1 * Real.exp (φ x) :=
                mul_le_mul_of_nonneg_right
                  (unitQuinticBump_le_one 0 (rad m) x) (Real.exp_nonneg _)
            _ = Real.exp (φ x) := one_mul _
        exact mul_le_mul_of_nonneg_right hle hnn
      rw [hexp_split (gSeq n) h2] at hdom_n
      exact hinner_le.trans (hdom_n.trans (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl)
        (Real.exp_nonneg _)))
    have hLHS_lim : Tendsto (fun n ↦ ⟪Tρ.realOperator t (gSeq n), ψLp m⟫_ℝ) atTop
        (nhds ⟪Tρ.realOperator t g, ψLp m⟫_ℝ) :=
      (((Tρ.realOperator t).continuous.tendsto g).comp hg_lim).inner tendsto_const_nhds
    have hRHS_lim : Tendsto (fun n ↦
        Real.exp (M_L1 * t) *
          ((∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪gSeq n, w₀Lp⟫_ℝ)) atTop
        (nhds (Real.exp (M_L1 * t) *
          ((∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) + ⟪g, w₀Lp⟫_ℝ))) :=
      (tendsto_const_nhds.add (hg_lim.inner tendsto_const_nhds)).const_mul _
    rw [← hexp_split g hg_int] at hRHS_lim
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hbound_n)
  have hlim_m : Tendsto (fun m : ℕ ↦ ⟪Tρ.realOperator t g, ψLp m⟫_ℝ) atTop
      (nhds (∫ x, Real.exp (φ x) * (Tρ.realOperator t g : EuclideanSpace ℝ (Fin d) → ℝ) x)) := by
    have hTg_int0 := (truncatedSemigroup_l1_contraction hsys hρ ht hg_int).1
    have hrew : (fun m : ℕ ↦ ⟪Tρ.realOperator t g, ψLp m⟫_ℝ) =
        fun m ↦ ∫ x, ψm m x * (Tρ.realOperator t g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      ext m
      rw [L2.inner_def, setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hψLp_ae m] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← hx]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ Real.exp Mφ * |(Tρ.realOperator t g : EuclideanSpace ℝ (Fin d) → ℝ) x|)
      (fun m ↦ ((hψm_cont m).aestronglyMeasurable.mul hTg_int0.aestronglyMeasurable))
      (hTg_int0.norm.const_mul (Real.exp Mφ))
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψm_bdd m x) (abs_nonneg _))
      (ae_of_all _ fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖x‖)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : ‖x - 0‖ ≤ rad m / 2 := by
      rw [sub_zero]; dsimp only [rad]
      have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    dsimp only [ψm]
    rw [unitQuinticBump_eq_one_of_norm_le (hrad_pos m) h1, one_mul]
  exact le_of_tendsto hlim_m (Eventually.of_forall hcutoff_le)

end TiltedL1Growth

end ProbabilityTheory
