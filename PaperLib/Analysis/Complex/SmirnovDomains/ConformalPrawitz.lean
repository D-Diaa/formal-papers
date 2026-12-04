/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.SmirnovDomains.Class
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace
import PaperLib.Analysis.Complex.UnivalentDistortion.Prawitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary Prawitz $L^{1/4}$ Estimates and Ahlfors–David / Lavrentiev $\log^+$ Bounds

This module develops boundary $L^{1/4}$ and dyadic $\log^+$ integral estimates for normalized
univalent holomorphic functions on $\mathbb{D}$ under standard Lean axioms:

1. **Boundary Prawitz $L^{1/4}$ estimate
   (`PaperLib.SmirnovDomains.integral_norm_rpow_quarter_le_of_isSchlicht`)**:
   extension of Prawitz's $H^{1/4}$ bound to the boundary circle $\partial\mathbb{D}$ for every
   schlicht map continuous on $\overline{\mathbb{D}}$, bounded by
   `PaperLib.SmirnovDomains.prawitzQuarterConst`.
2. **Ahlfors–David / Lavrentiev $\log^+$ estimate**:
   (`PaperLib.SmirnovDomains.integral_log_pos_le_of_dyadic_tail_bound`) dyadic level-set bound
   yielding
   integrability of $\log^+ w$ and a quantitative upper bound
   `PaperLib.SmirnovDomains.lavrentievLogBound M₀ B`
   from dyadic tail bounds and an $L^{1/4}$ boundary bound.

## Main definitions

* `PaperLib.SmirnovDomains.prawitzQuarterConst`: universal Prawitz $L^{1/4}$ constant.
* `PaperLib.SmirnovDomains.lavrentievLogBound`: quantitative dyadic $\log^+$ bound.

## Main results

* `PaperLib.SmirnovDomains.integral_norm_rpow_quarter_le_of_isSchlicht`
* `PaperLib.SmirnovDomains.integral_log_pos_le_of_dyadic_tail_bound`

## References

* H. Prawitz, "Über Mittelwerte analytischer Funktionen", *Ark. Mat. Astr. Fys.*
  **20A** (1927), no. 6, 1–12.
* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer (1992), Ch. 7.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Boundary Prawitz $L^{1/4}$ Estimate -/

section PrawitzBoundary

/-- Universal Prawitz $L^{1/4}$ boundary integral bound for normalized schlicht maps. -/
@[expose] noncomputable def prawitzQuarterConst : ℝ :=
  2 * Real.pi * (1 / 4 : ℝ) *
    (2 ^ (2 * (1 / 4 : ℝ)) / (1 / 4 : ℝ) +
      2 ^ (1 - (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ)))

/-- Definitional formula for `PaperLib.SmirnovDomains.prawitzQuarterConst`. -/
theorem prawitzQuarterConst_def :
    prawitzQuarterConst = 2 * Real.pi * (1 / 4 : ℝ) *
      (2 ^ (2 * (1 / 4 : ℝ)) / (1 / 4 : ℝ) +
        2 ^ (1 - (1 / 4 : ℝ)) / (1 - 2 * (1 / 4 : ℝ))) :=
  rfl

/-- Positivity of `PaperLib.SmirnovDomains.prawitzQuarterConst`. -/
theorem prawitzQuarterConst_pos : 0 < prawitzQuarterConst := by
  rw [prawitzQuarterConst_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (0 : ℝ) < 2 ^ (2 * (1 / 4 : ℝ)) := by positivity
  have h2 : (0 : ℝ) < 2 ^ (1 - (1 / 4 : ℝ)) := by positivity
  have h3 : (0 : ℝ) < 1 - 2 * (1 / 4 : ℝ) := by norm_num
  positivity

private lemma integral_norm_rpow_quarter_scaled_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (scaledCircleCurve r θ)‖ ^ (1 / 4 : ℝ) ≤
      prawitzQuarterConst := by
  let p : ℝ := 1 / 4
  have hp0 : 0 < p := by norm_num [p]
  have h1m2p : 0 < 1 - 2 * p := by norm_num [p]
  have hpw := prawitz_inequality hf.differentiableOn hf.injOn hf.map_zero hp0 hr
  let g_up : ℝ → ℝ := fun ρ ↦ 2 ^ (2 * p) * ρ ^ (p - 1) + 2 ^ (1 - p) * (1 - ρ) ^ (-2 * p)
  have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤ ENNReal.ofReal (g_up ρ) := fun ρ hρ ↦ by
    have hρ0 : 0 < ρ := hρ.1
    have hρ1 : ρ < 1 := hρ.2.trans hr.2
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hM0 : 0 ≤ diskMaxModulus f ρ := diskMaxModulus_nonneg hρ0.le
      (hf.differentiableOn.continuousOn.mono fun _ hz ↦ by
        rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; exact hz.symm ▸ hρ1)
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep1 : diskMaxModulus f ρ ^ p / ρ ≤ ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) :=
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hM0
        (diskMaxModulus_le_of_isSchlicht hf ⟨hρ0, hρ1⟩) hp0.le) hρ0.le).trans_eq (by
          rw [Real.div_rpow hρ0.le (sq_nonneg _), ← Real.rpow_natCast (1 - ρ) 2,
            ← Real.rpow_mul h1mρ.le, Nat.cast_ofNat, show (-2 * p : ℝ) = -(2 * p) by ring,
            Real.rpow_neg h1mρ.le, Real.rpow_sub hρ0, Real.rpow_one,
            div_eq_mul_inv, div_eq_mul_inv]
          ring)
    refine hstep1.trans ?_
    rcases le_total ρ (1 / 2) with hhalf | hhalf
    · have h1 : (1 - ρ) ^ (-2 * p) ≤ 2 ^ (2 * p) := by
        rw [show (1 - ρ) ^ (-2 * p) = ((1 - ρ)⁻¹) ^ (2 * p) by
          rw [Real.inv_rpow h1mρ.le, ← Real.rpow_neg h1mρ.le]; ring_nf]
        exact Real.rpow_le_rpow (inv_nonneg.mpr h1mρ.le)
          (by rw [inv_le_comm₀ h1mρ zero_lt_two]; linarith) (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ0.le _)).trans
        (by dsimp [g_up]; rw [mul_comm]; exact le_add_of_nonneg_right (by positivity))
    · have h2 : ρ ^ (p - 1) ≤ 2 ^ (1 - p) := by
        rw [show ρ ^ (p - 1) = (ρ⁻¹) ^ (1 - p) by
          rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]; congr 1; ring]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hρ0.le)
          (by rw [inv_le_comm₀ hρ0 zero_lt_two]; linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1mρ.le _)).trans
        (by dsimp [g_up]; exact le_add_of_nonneg_left (by positivity))
  have hint1 : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (ρ ^ (p - 1)) ≤
      ENNReal.ofReal (1 / p) := by
    rw [lintegral_Ioo_rpow_sub_one hr.1 hp0]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.rpow_le_one hr.1.le hr.2.le hp0.le) hp0.le)
  have hint2 : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ) ^ (-2 * p)) ≤
      ENNReal.ofReal (1 / (1 - 2 * p)) := by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ (1 - ρ) ^ (-2 * p)) (Set.Icc 0 r) :=
      (continuousOn_const.sub continuousOn_id).rpow_const
        fun ρ hρ ↦ Or.inl (sub_pos.mpr (hρ.2.trans_lt hr.2)).ne'
    have hi : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) ^ (-2 * p)) (Set.Ioo 0 r) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun ρ hρ ↦ Real.rpow_nonneg (sub_pos.mpr (hρ.2.trans hr.2)).le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le]
    have hd : ∀ ρ ∈ uIcc 0 r, HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (1 - 2 * p) / (1 - 2 * p)))
        ((1 - ρ) ^ (-2 * p)) ρ := fun ρ hρ ↦ by
      rw [uIcc_of_le hr.1.le] at hρ
      have h1mρ : 0 < 1 - ρ := sub_pos.mpr (hρ.2.trans_lt hr.2)
      refine ((((hasDerivAt_id ρ).const_sub (1 : ℝ)).rpow_const (p := 1 - 2 * p)
        (Or.inl h1mρ.ne')).div_const (1 - 2 * p)).neg.congr_deriv ?_
      rw [show (1 - 2 * p) - 1 = -2 * p by ring]; dsimp only [id_eq]; field_simp [h1m2p.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hcont.integrableOn_compact isCompact_Icc))]
    simp only [sub_zero, Real.one_rpow, sub_neg_eq_add]
    linarith [div_nonneg (Real.rpow_nonneg (by linarith [hr.2] : 0 ≤ 1 - r) (1 - 2 * p)) h1m2p.le]
  have hg_bound : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤
      ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) :=
    calc ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ)
        ≤ ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (g_up ρ) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ∫⁻ ρ in Set.Ioo (0 : ℝ) r, (ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1)) +
            ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal ((1 - ρ) ^ (-2 * p))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
          have hρ0 : 0 < ρ := hρ.1
          have h1mρ : 0 < 1 - ρ := sub_pos.mpr (hρ.2.trans hr.2)
          dsimp [g_up]
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ (2 * p)) * (∫⁻ ρ in Set.Ioo 0 r, ENNReal.ofReal (ρ ^ (p - 1))) +
            ENNReal.ofReal (2 ^ (1 - p)) *
              (∫⁻ ρ in Set.Ioo 0 r, ENNReal.ofReal ((1 - ρ) ^ (-2 * p))) := by
          have hm1 : Measurable fun ρ : ℝ ↦
              ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1)) :=
            measurable_const.mul (measurable_id.pow_const _).ennreal_ofReal
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (1 / p) +
            ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal (1 / (1 - 2 * p)) :=
          add_le_add (mul_le_mul_right hint1 _) (mul_le_mul_right hint2 _)
      _ = ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hcont_sph : ContinuousOn f (Metric.sphere 0 r) := hf.differentiableOn.continuousOn.mono
    fun _ hz ↦ by rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; exact hz.symm ▸ hr.2
  have hlint : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p ≤
      ENNReal.ofReal prawitzQuarterConst := by
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p
        = ENNReal.ofReal (2 * Real.pi) * diskIntegralMeanPow f p r :=
          (two_pi_mul_diskIntegralMeanPow f p r).symm
      _ ≤ ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal p * ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) :=
          mul_le_mul_right (hpw.trans (mul_le_mul_right hg_bound _)) _
      _ = ENNReal.ofReal prawitzQuarterConst := by
          rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul Real.two_pi_pos.le,
            prawitzQuarterConst_def]
          congr 1; dsimp [p]; ring
  have hint_eq : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ p) := by
    rw [← two_pi_mul_diskIntegralMeanPow,
      diskIntegralMeanPow_eq_ofReal_integral hr.1.le hp0 hcont_sph,
      ← ENNReal.ofReal_mul Real.two_pi_pos.le]
    congr 1; rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [hint_eq] at hlint
  simpa only [scaledCircleCurve_eq_circleMap] using
    (ENNReal.ofReal_le_ofReal_iff prawitzQuarterConst_pos.le).mp hlint

/-- **Boundary Prawitz $L^{1/4}$ Estimate**: for every normalized schlicht map `f`
(`Complex.IsSchlicht`) that extends continuously to `closedBall 0 1`,
$\int_0^{2\pi} \|f(e^{i\theta})\|^{1/4}\,d\theta \le \mathrm{prawitzQuarterConst}$. -/
theorem integral_norm_rpow_quarter_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (unitCircleCurve θ)‖ ^ (1 / 4 : ℝ) ≤
      prawitzQuarterConst := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_mem : ∀ n : ℕ, r n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_tendsto : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  let M_pos : ℝ := max M 0
  have hsc_cb : ∀ (ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (θ : ℝ),
      scaledCircleCurve ρ θ ∈ closedBall (0 : ℂ) 1 := fun ρ hρ θ ↦ by
    rw [mem_closedBall_zero_iff, norm_scaledCircleCurve hρ.1.le]; exact hρ.2.le
  have huc_cb : ∀ θ : ℝ, unitCircleCurve θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have htend :
      Tendsto
        (fun n : ℕ ↦ ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ‖f (scaledCircleCurve (r n) θ)‖ ^ (1 / 4 : ℝ))
        atTop
        (𝓝 (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f (unitCircleCurve θ)‖ ^ (1 / 4 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ M_pos ^ (1 / 4 : ℝ))
      (fun n ↦ Continuous.aestronglyMeasurable
        (((hfc.comp_continuous (scaledCircleCurve_eq_circleMap (r n) ▸
          continuous_circleMap 0 (r n)) (hsc_cb (r n) (hr_mem n))).norm).rpow_const
            fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        ((hM _ (hsc_cb (r n) (hr_mem n) θ)).trans (le_max_left M 0)) (by norm_num))
    (Eventually.of_forall fun θ ↦ by
      have hsc_tend : Tendsto (fun n ↦ scaledCircleCurve (r n) θ) atTop
          (𝓝 (unitCircleCurve θ)) := by
        simpa [scaledCircleCurve_apply, unitCircleCurve_apply] using
          ((Complex.continuous_ofReal.tendsto 1).comp hr_tendsto).mul tendsto_const_nhds
      exact (((hfc (unitCircleCurve θ) (huc_cb θ)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsc_tend
          (Eventually.of_forall fun n ↦ hsc_cb (r n) (hr_mem n) θ))).norm).rpow_const
        (Or.inr (by norm_num)))
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact integral_norm_rpow_quarter_scaled_le hf (hr_mem n)

end PrawitzBoundary

/-! ### 2. Ahlfors–David / Lavrentiev $\log^+$ Estimate -/

section LavrentievLogBound

/-- Quantitative constant in the dyadic $\log^+$ estimate from $L^{1/4}$ and dyadic tail bounds. -/
@[expose] noncomputable def lavrentievLogBound (M₀ B : ℝ) : ℝ :=
  let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  B / (1 - q) + (5 / 4 : ℝ) * Real.log 2 * M₀ * (q / (1 - q) ^ 2)

/-- Definitional formula for `PaperLib.SmirnovDomains.lavrentievLogBound`. -/
theorem lavrentievLogBound_def (M₀ B : ℝ) :
    lavrentievLogBound M₀ B =
      let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
      B / (1 - q) + (5 / 4 : ℝ) * Real.log 2 * M₀ * (q / (1 - q) ^ 2) := rfl

private lemma two_rpow_neg_quarter_lt_one : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- Nonnegativity of `PaperLib.SmirnovDomains.lavrentievLogBound` for nonnegative `M₀, B`. -/
theorem lavrentievLogBound_nonneg {M₀ B : ℝ} (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B) :
    0 ≤ lavrentievLogBound M₀ B := by
  rw [lavrentievLogBound_def]
  have h1mq : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := sub_pos.mpr two_rpow_neg_quarter_lt_one
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  positivity

private lemma posLog_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.posLog x ≤ x := by
  rw [Real.posLog_def]; refine max_le hx ?_
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)

private lemma posLog_le_log_add_div {x M : ℝ} (hx : 0 ≤ x) (hM : 1 ≤ M) :
    Real.posLog x ≤ Real.log M + x / M := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [Real.posLog_def]
  refine max_le (add_nonneg (Real.log_nonneg hM) (div_nonneg hx hM_pos.le)) ?_
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.log_nonneg hM]
  · dsimp only
    rw [show Real.log x = Real.log M + Real.log (x / M) by
      rw [Real.log_div hx_pos.ne' hM_pos.ne']; ring]
    gcongr; exact (Real.log_le_sub_one_of_pos (div_pos hx_pos hM_pos)).trans (by linarith)

private lemma sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), q ^ k ≤ q / (1 - q) := by
  have hid : (∑ k ∈ Finset.Ico 1 (n + 1), q ^ k) * (1 - q) = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), add_mul, ih]; ring
  exact (le_div_iff₀ (sub_pos.mpr hq1)).mpr (by linarith [pow_nonneg hq0 (n + 1)])

private lemma sum_range_nat_mul_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * q ^ k ≤ q / (1 - q) ^ 2 := by
  have hid : ∀ m : ℕ, (∑ k ∈ Finset.range m, (k : ℝ) * q ^ k) * (1 - q) ^ 2 =
      q - ((m : ℝ) * (1 - q) + q) * q ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have hsplit : ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * q ^ k =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k := by
    have h0 : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k =
        (0 : ℝ) * q ^ 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * q ^ k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [Nat.cast_zero, Nat.zero_add, zero_mul]
    linarith
  rw [hsplit, le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hq1)), hid]
  linarith [mul_nonneg (by nlinarith [sub_pos.mpr hq1] :
    0 ≤ ((n + 1 : ℕ) : ℝ) * (1 - q) + q) (pow_nonneg hq0 (n + 1))]

/-- **Ahlfors–David / Lavrentiev $\log^+$ Estimate**: if $f$ is continuous on
$\overline{\mathbb{D}}$ with boundary $L^{1/4}$ integral $\le M_0$, and a nonnegative
$L^1([0, 2\pi))$ weight $w$ satisfies dyadic tail bounds on
$\{2^k \le \|f(e^{it})\| < 2^{k+1}\}$, then $\log^+ w \in L^1([0, 2\pi))$ and
$\int_0^{2\pi} \max(0, \log w(t))\,dt \le \mathrm{lavrentievLogBound}(M_0, B)$. -/
theorem integral_log_pos_le_of_dyadic_tail_bound
    {f : ℂ → ℂ} {w : ℝ → ℝ} {M₀ B : ℝ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hfM : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (unitCircleCurve θ)‖ ^ (1 / 4 : ℝ) ≤ M₀)
    (hw_int : IntegrableOn w (Ico (0 : ℝ) (2 * Real.pi)) volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) (2 * Real.pi)), 0 ≤ w t)
    (hB : 0 ≤ B)
    (hB0 : ∫ t in {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ‖f (unitCircleCurve t)‖ < 2}, w t ≤ B)
    (hBk : ∀ k : ℕ, 1 ≤ k →
      ∫ t in {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        2 ^ k ≤ ‖f (unitCircleCurve t)‖ ∧ ‖f (unitCircleCurve t)‖ < 2 ^ (k + 1)},
        w t ≤ B * 2 ^ k) :
    IntegrableOn (fun t ↦ Real.posLog (w t)) (Ico (0 : ℝ) (2 * Real.pi)) volume ∧
      ∫ t in (0 : ℝ)..(2 * Real.pi), max 0 (Real.log (w t)) ≤ lavrentievLogBound M₀ B := by
  have huc_cb : ∀ t : ℝ, unitCircleCurve t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff, norm_unitCircleCurve]
  have hfnorm_cont : Continuous (fun t : ℝ ↦ ‖f (unitCircleCurve t)‖) :=
    (hfc.comp_continuous (unitCircleCurve_eq_circleMap ▸ continuous_circleMap 0 1) huc_cb).norm
  have hposlog_int : IntegrableOn (fun t ↦ Real.posLog (w t))
      (Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hw_int.mono' ((measurable_const.max Real.measurable_log).comp_aemeasurable
      hw_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (hw_nn.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.posLog_nonneg (x := w t))]
      exact posLog_le_self_of_nonneg ht)
  refine ⟨hposlog_int, ?_⟩
  let A : ℕ → Set ℝ := fun k ↦
    if k = 0 then {t ∈ Ico (0 : ℝ) (2 * Real.pi) | ‖f (unitCircleCurve t)‖ < 2}
    else {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
      2 ^ k ≤ ‖f (unitCircleCurve t)‖ ∧ ‖f (unitCircleCurve t)‖ < 2 ^ (k + 1)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦ by
    dsimp [A]; split_ifs
    · exact measurableSet_Ico.inter (hfnorm_cont.measurable measurableSet_Iio)
    · exact measurableSet_Ico.inter
        ((hfnorm_cont.measurable measurableSet_Ici).inter
          (hfnorm_cont.measurable measurableSet_Iio))
  have hA_sub : ∀ k : ℕ, A k ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun k t ht ↦ by
    dsimp [A] at ht; split_ifs at ht <;> exact ht.1
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [Set.disjoint_left]; intro t htj htk
    have hupper : ‖f (unitCircleCurve t)‖ < (2 : ℝ) ^ (j + 1) := by
      dsimp [A] at htj; split_ifs at htj with hj0
      · subst hj0; simpa using htj.2
      · exact htj.2.2
    have hlower : (2 : ℝ) ^ k ≤ ‖f (unitCircleCurve t)‖ := by
      dsimp [A] at htk; split_ifs at htk with hk0
      · omega
      · exact htk.2.1
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ one_le_two (by omega)
    linarith
  obtain ⟨M_f, hM_f⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hfnorm_cont.continuousOn
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (max M_f 1) one_lt_two
  have hIco_cov : Ico (0 : ℝ) (2 * Real.pi) = ⋃ k ∈ Finset.range (K + 1), A k := by
    ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hbd : ‖f (unitCircleCurve t)‖ < (2 : ℝ) ^ (K + 1) := by
        have ht1 := hM_f t (Ico_subset_Icc_self ht)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at ht1
        have hlt2 : (2 : ℝ) ^ K < (2 : ℝ) ^ (K + 1) := by
          rw [pow_succ]; linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) K]
        exact ht1.trans_lt ((le_max_left M_f 1).trans_lt (hK.trans hlt2))
      by_cases h0 : ‖f (unitCircleCurve t)‖ < 2
      · exact mem_biUnion (Finset.mem_range.mpr (Nat.succ_pos K)) (by dsimp [A]; exact ⟨ht, h0⟩)
      · push Not at h0
        let S : Finset ℕ := (Finset.Ico 1 (K + 1)).filter fun k ↦
          (2 : ℝ) ^ k ≤ ‖f (unitCircleCurve t)‖
        have hK_pos : 1 ≤ K := by
          by_contra! hK0
          have hK_eq : K = 0 := by omega
          rw [hK_eq, pow_zero] at hK
          linarith [le_max_right M_f 1]
        have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨le_rfl, Nat.succ_le_succ hK_pos⟩, by simpa using h0⟩
        let k := S.max' ⟨1, h1mem⟩
        have hk_mem := Finset.mem_filter.mp (S.max'_mem ⟨1, h1mem⟩)
        have hk_Ico := Finset.mem_Ico.mp hk_mem.1
        have hk_upper : ‖f (unitCircleCurve t)‖ < (2 : ℝ) ^ (k + 1) := by
          by_cases hkK : k = K
          · simpa [hkK] using hbd
          · by_contra! hge
            have hle_max := Finset.le_max' S (k + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hge⟩)
            change k + 1 ≤ k at hle_max
            omega
        exact mem_biUnion (Finset.mem_range.mpr hk_Ico.2)
          (by dsimp [A]; split_ifs with hk0 <;> [omega; exact ⟨ht, hk_mem.2, hk_upper⟩])
    · rcases mem_iUnion₂.mp ht with ⟨k, _, hk⟩; exact hA_sub k hk
  have hint_poslog : ∫ t in (0 : ℝ)..(2 * Real.pi), max 0 (Real.log (w t)) =
      ∑ k ∈ Finset.range (K + 1), ∫ t in A k, Real.posLog (w t) := by
    have hlog_eq : (fun t ↦ max (0 : ℝ) (Real.log (w t))) = fun t ↦ Real.posLog (w t) := by
      ext t; simp [Real.posLog_def]
    rw [hlog_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc,
      hIco_cov, integral_biUnion_finset (Finset.range (K + 1)) (fun k _ ↦ hA_meas k)
      (fun i _ j _ hij ↦ hA_disj hij) fun k _ ↦ hposlog_int.mono_set (hA_sub k)]
  have hsplit : ∑ k ∈ Finset.range (K + 1), ∫ t in A k, Real.posLog (w t) =
      (∫ t in A 0, Real.posLog (w t)) +
        ∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in A k, Real.posLog (w t) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos K), zero_add]
  rw [hint_poslog, hsplit]
  have hterm0 : ∫ t in A 0, Real.posLog (w t) ≤ B := by
    have hA0_int : IntegrableOn w (A 0) volume := hw_int.mono_set (hA_sub 0)
    have hmono := MeasureTheory.integral_mono_ae (hposlog_int.mono_set (hA_sub 0)) hA0_int
      ((ae_restrict_of_ae_restrict_of_subset (hA_sub 0) hw_nn).mono
        fun _ ht ↦ posLog_le_self_of_nonneg ht)
    exact hmono.trans (by simpa [A] using hB0)
  have hM₀_int : ∫ t in Ico (0 : ℝ) (2 * Real.pi), ‖f (unitCircleCurve t)‖ ^ (1 / 4 : ℝ) ≤ M₀ := by
    rwa [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hq1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := two_rpow_neg_quarter_lt_one
  set q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have htermk : ∀ k : ℕ, 1 ≤ k →
      ∫ t in A k, Real.posLog (w t) ≤ ((5 / 4 : ℝ) * Real.log 2 * M₀) * ((k : ℝ) * q ^ k) +
        B * q ^ k := fun k hk ↦ by
    let M_k : ℝ := (2 : ℝ) ^ ((5 : ℝ) * (k : ℝ) / 4)
    have hMk_ge : 1 ≤ M_k := Real.one_le_rpow one_le_two (by positivity)
    have hAk_eq : A k = {t ∈ Ico (0 : ℝ) (2 * Real.pi) |
        2 ^ k ≤ ‖f (unitCircleCurve t)‖ ∧ ‖f (unitCircleCurve t)‖ < 2 ^ (k + 1)} := by
      dsimp [A]; split_ifs with h0
      · omega
      · rfl
    have hBk' : ∫ t in A k, w t ≤ B * 2 ^ k := hAk_eq ▸ hBk k hk
    have hint_Ak : IntegrableOn w (A k) volume := hw_int.mono_set (hA_sub k)
    have hdiv_Mk : (∫ t in A k, w t) / M_k ≤ B * q ^ k :=
      (div_le_div_of_nonneg_right hBk' (by positivity)).trans_eq (by
        dsimp [M_k, q]
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_neg (by norm_num), ← Real.rpow_add zero_lt_two,
          show (k : ℝ) + -(5 * (k : ℝ) / 4) = -(1 / 4 : ℝ) * (k : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast])
    have hvol_lt : volume (A k) < ⊤ := (measure_mono (hA_sub k)).trans_lt measure_Ico_lt_top
    have hf_quarter_int : IntegrableOn (fun t ↦ ‖f (unitCircleCurve t)‖ ^ (1 / 4 : ℝ))
        (Ico (0 : ℝ) (2 * Real.pi)) volume :=
      (hfnorm_cont.rpow_const fun _ ↦ Or.inr (by norm_num)).integrableOn_Icc.mono_set
        Ico_subset_Icc_self
    have hmeas_le : (volume (A k)).toReal ≤ M₀ * q ^ k := by
      have h2kq_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 4) := by positivity
      have hpow_le : (2 : ℝ) ^ ((k : ℝ) / 4) * (volume (A k)).toReal ≤ M₀ := by
        calc (2 : ℝ) ^ ((k : ℝ) / 4) * (volume (A k)).toReal
            = ∫ _ in A k, (2 : ℝ) ^ ((k : ℝ) / 4) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
          _ ≤ ∫ t in A k, ‖f (unitCircleCurve t)‖ ^ (1 / 4 : ℝ) :=
              MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := hvol_lt.ne))
                (hf_quarter_int.mono_set (hA_sub k)) (hA_meas k) fun t ht ↦ by
                  have hge : (2 : ℝ) ^ k ≤ ‖f (unitCircleCurve t)‖ := by
                    rw [hAk_eq] at ht; exact ht.2.1
                  rw [← Real.rpow_natCast (2 : ℝ) k] at hge
                  have hpow_eq : (2 : ℝ) ^ ((k : ℝ) / 4) =
                      ((2 : ℝ) ^ (k : ℝ)) ^ (1 / 4 : ℝ) := by
                    rw [← Real.rpow_mul (by norm_num)]; ring_nf
                  rw [hpow_eq]
                  exact Real.rpow_le_rpow (by positivity) hge (by norm_num)
          _ ≤ ∫ t in Ico (0 : ℝ) (2 * Real.pi), ‖f (unitCircleCurve t)‖ ^ (1 / 4 : ℝ) :=
              MeasureTheory.setIntegral_mono_set hf_quarter_int
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                (Eventually.of_forall fun _ hz ↦ hA_sub k hz)
          _ ≤ M₀ := hM₀_int
      exact (le_div_iff₀' h2kq_pos).mpr hpow_le |>.trans_eq (by
        dsimp [q]; rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          show -((k : ℝ) / 4) = -(1 / 4 : ℝ) * (k : ℝ) by ring, Real.rpow_mul (by norm_num),
          Real.rpow_natCast])
    calc ∫ t in A k, Real.posLog (w t)
        ≤ ∫ t in A k, (Real.log M_k + w t / M_k) := MeasureTheory.integral_mono_ae
          (hposlog_int.mono_set (hA_sub k)) ((integrableOn_const (hs := hvol_lt.ne)).add
            (hint_Ak.div_const M_k))
          ((ae_restrict_of_ae_restrict_of_subset (hA_sub k) hw_nn).mono
            fun _ ht ↦ posLog_le_log_add_div ht hMk_ge)
      _ = Real.log M_k * (volume (A k)).toReal + (∫ t in A k, w t) / M_k := by
          rw [MeasureTheory.integral_add (integrableOn_const (hs := hvol_lt.ne))
            (hint_Ak.div_const M_k), MeasureTheory.setIntegral_const, smul_eq_mul,
            mul_comm _ (Real.log M_k), Measure.real, MeasureTheory.integral_div]
      _ ≤ Real.log M_k * (M₀ * q ^ k) + B * q ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left hmeas_le (Real.log_nonneg hMk_ge)) hdiv_Mk
      _ = ((5 / 4 : ℝ) * Real.log 2 * M₀) * ((k : ℝ) * q ^ k) + B * q ^ k := by
          dsimp [M_k]; rw [Real.log_rpow zero_lt_two]; ring
  have hM₀_nn : 0 ≤ M₀ := (MeasureTheory.setIntegral_nonneg measurableSet_Ico
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans hM₀_int
  have hsum_k : ∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in A k, Real.posLog (w t) ≤
      ((5 / 4 : ℝ) * Real.log 2 * M₀) * (q / (1 - q) ^ 2) + B * (q / (1 - q)) :=
    (Finset.sum_le_sum fun k hk ↦ htermk k (Finset.mem_Ico.mp hk).1).trans (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hcoeff : 0 ≤ (5 / 4 : ℝ) * Real.log 2 * M₀ := mul_nonneg (by positivity) hM₀_nn
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_range_nat_mul_geom_le hq0 hq1 K) hcoeff)
        (mul_le_mul_of_nonneg_left (sum_range_geom_le hq0 hq1 K) hB))
  have h1mq_ne : 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [lavrentievLogBound_def]
  dsimp only [q]
  exact (add_le_add hterm0 hsum_k).trans_eq (by field_simp [h1mq_ne]; ring)

end LavrentievLogBound

end PaperLib.SmirnovDomains
