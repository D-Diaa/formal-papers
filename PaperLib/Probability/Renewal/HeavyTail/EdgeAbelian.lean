module

public import PaperLib.Probability.Renewal.HeavyTail.SubexponentialKesten
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Laplace–Stieltjes Edge Abelian Localization and Subexponential Benchmark Witnesses

This module proves the Laplace–Stieltjes edge Abelian theorem and weighted edge localization
for finite Borel measures without measurability hypotheses on the slowly varying factor, together
with positive Pareto and negative exponential density witnesses.

## Main declarations

- `ProbabilityTheory.isEquivalent_laplaceStieltjes_edge`,
  `ProbabilityTheory.isLittleO_laplaceStieltjes_edge_mul`,
  `ProbabilityTheory.isEquivalent_laplaceStieltjes_edge_mul`.
- `ProbabilityTheory.paretoTestDensity`,
  `ProbabilityTheory.isSubexponentialDensity_paretoTestDensity`,
  `ProbabilityTheory.expTestDensity`, `ProbabilityTheory.isProbDensityIoi_expTestDensity`,
  `ProbabilityTheory.not_isSubexponentialDensity_expTestDensity`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal

namespace ProbabilityTheory

/-! ### 6. Laplace–Stieltjes Edge Abelian and Localization Theorem -/

private noncomputable def edgeCdf (ψ : Measure ℝ) (lam y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun z ↦ (ψ (Icc lam (lam + z))).toReal) y

private lemma measurable_edgeCdf (ψ : Measure ℝ) [IsFiniteMeasure ψ] (lam : ℝ) :
    Measurable (edgeCdf ψ lam) := by
  have hmono : Monotone fun y ↦ (ψ (Icc lam (lam + y))).toReal := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top ψ _) (measure_mono (Icc_subset_Icc_right (by linarith)))
  exact hmono.measurable.indicator measurableSet_Ioi

private lemma isSlowlyVarying_edgeSV (ψ : Measure ℝ) [IsFiniteMeasure ψ] {lam c κ : ℝ}
    {L : ℝ → ℝ} (hc : 0 < c) (hL : Asymptotics.IsSlowlyVarying L)
    (hU : Tendsto (fun y ↦ (ψ (Icc lam (lam + y))).toReal / (c * y ^ κ * L (1 / y)))
      (𝓝[>] 0) (𝓝 1)) :
    let L₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ edgeCdf ψ lam (1 / x) / (c * (1 / x) ^ κ)
    Measurable L₁ ∧ Asymptotics.IsSlowlyVarying L₁ ∧ L₁ ~[atTop] L := by
  intro L₁
  have hL₁_meas : Measurable L₁ :=
    (((measurable_edgeCdf ψ lam).comp (measurable_const.div measurable_id)).div
      (measurable_const.mul ((measurable_const.div measurable_id).pow_const κ))).indicator
      measurableSet_Ioi
  have h_lim : Tendsto (fun x ↦ L₁ x / L x) atTop (𝓝 1) := by
    refine (hU.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).and hL.eventually_pos] with x hx
    have hx_pos : 0 < x := hx.1
    dsimp only [Function.comp_apply, L₁, edgeCdf]
    rw [indicator_of_mem (mem_Ioi.mpr hx_pos),
      indicator_of_mem (mem_Ioi.mpr (by positivity : 0 < 1 / x)), one_div, inv_inv]
    field_simp [hc.ne', (Real.rpow_pos_of_pos (inv_pos.mpr hx_pos) κ).ne', hx.2.ne']
  have h_eq : L₁ ~[atTop] L := Asymptotics.isEquivalent_of_tendsto_one h_lim
  exact ⟨hL₁_meas, hL.of_isEquivalent h_eq, h_eq⟩

private lemma integrableOn_exp_neg_mul_Ici_of_finite {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {lam t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ Real.exp (-t * x)) (Ici lam) ψ := by
  refine (integrableOn_const (C := Real.exp (-t * lam)) (hs := measure_ne_top ψ _)).mono'
    (continuous_const.mul continuous_id).rexp.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx])

private lemma laplace_edge_tonelli {ψ : Measure ℝ} [IsFiniteMeasure ψ] {lam t : ℝ} (ht : 0 < t) :
    Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ =
      t * ∫ y in Ioi (0 : ℝ), Real.exp (-t * y) * edgeCdf ψ lam y := by
  let μy : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μx : Measure ℝ := ψ.restrict (Ici lam)
  let F : ℝ → ℝ → ℝ := fun x y ↦
    {p : ℝ × ℝ | p.1 - lam ≤ p.2}.indicator (fun p ↦ Real.exp (-t * p.2)) (x, y)
  have hF_meas : Measurable (Function.uncurry F) :=
    ((continuous_const.mul continuous_snd).rexp.measurable).indicator
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
  have h_dom : Integrable (Function.uncurry F) (μx.prod μy) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μx := integrable_const 1
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (-t * y)) μy := by
      change IntegrableOn (fun y : ℝ ↦ Real.exp (-t * y)) (Ioi 0) volume
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
    refine (h1.smul_prod h2).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards with ⟨x, y⟩
    dsimp only [Function.uncurry, F, smul_eq_mul]
    rw [one_mul]
    by_cases hmem : x - lam ≤ y
    · rw [indicator_of_mem (s := {p : ℝ × ℝ | p.1 - lam ≤ p.2}) hmem, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    · rw [indicator_of_notMem (s := {p : ℝ × ℝ | p.1 - lam ≤ p.2}) hmem, norm_zero]
      exact Real.exp_nonneg _
  have h_exp_tail : ∀ c : ℝ, 0 ≤ c →
      ∫ y in Ioi (0 : ℝ) ∩ Ici c, Real.exp (-t * y) = t⁻¹ * Real.exp (-t * c) := fun c hc ↦ by
    have hset : Ioi (0 : ℝ) ∩ Ici c =ᵐ[volume] Ioi c := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have heq : Ioi (0 : ℝ) ∩ Ici 0 = Ioi 0 :=
          inter_eq_left.mpr Ioi_subset_Ici_self
        rw [heq]
      · have heq : Ioi (0 : ℝ) ∩ Ici c = Ici c :=
          inter_eq_right.mpr (Ici_subset_Ioi.mpr hc_pos)
        rw [heq]; exact Ioi_ae_eq_Ici.symm
    rw [Measure.restrict_congr_set hset]
    have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ht) c
    simp only [neg_div, div_neg, neg_neg] at h
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]).trans
      (h.trans (by ring))
  have h_lhs : (∫ x, ∫ y, F x y ∂μy ∂μx) =
      t⁻¹ * (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) := by
    have h_in : ∀ x ∈ Ici lam, ∫ y, F x y ∂μy = t⁻¹ * Real.exp (-t * (x - lam)) := fun x hx ↦ by
      have h_eq : (fun y ↦ F x y) = (Ici (x - lam)).indicator fun y ↦ Real.exp (-t * y) := by
        ext y; simp [F, Set.indicator_apply]
      change ∫ y in Ioi (0 : ℝ), F x y = _
      rw [h_eq, setIntegral_indicator measurableSet_Ici]
      exact h_exp_tail (x - lam) (sub_nonneg.mpr hx)
    change ∫ x in Ici lam, (∫ y, F x y ∂μy) ∂ψ = _
    rw [setIntegral_congr_fun measurableSet_Ici h_in, integral_const_mul,
      show ∫ x in Ici lam, Real.exp (-t * (x - lam)) ∂ψ =
        Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by
          rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (lam * t)),
            show -(-t * lam) = lam * t by ring]]
  have h_rhs : (∫ y, ∫ x, F x y ∂μx ∂μy) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-t * y) * edgeCdf ψ lam y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have h_eq : (fun x ↦ F x y) = (Iic (lam + y)).indicator fun _ ↦ Real.exp (-t * y) := by
      ext x; simp only [F, Set.indicator_apply, mem_ofPred_eq, mem_Iic]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (by linarith))
      · exact False.elim (h1 (by linarith))
      · rfl
    change ∫ x in Ici lam, F x y ∂ψ = _
    rw [h_eq, setIntegral_indicator measurableSet_Iic,
      Ici_inter_Iic, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm, edgeCdf,
      indicator_of_mem hy]
  have h_swap := integral_integral_swap h_dom
  rw [h_lhs, h_rhs] at h_swap
  have h_mul := congr_arg (t * ·) h_swap
  rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h_mul

/-- Laplace–Stieltjes edge Abelian theorem: if $\psi$ is a finite Borel measure on $\mathbb{R}$
with $\psi((-\infty, \lambda)) = 0$, $c > 0$, $\kappa > 0$, $L$ is slowly varying at $+\infty$,
and $\psi([\lambda, \lambda + y]) \sim c y^\kappa L(1/y)$ as $y \to 0^+$, then
$e^{\lambda t} \int_{[\lambda, \infty)} e^{-t x}\,\mathrm{d}\psi(x) \sim
c \Gamma(\kappa + 1) t^{-\kappa} L(t)$ as $t \to +\infty$. -/
theorem isEquivalent_laplaceStieltjes_edge {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {lam c κ : ℝ} {L : ℝ → ℝ} (_hsupp : ψ (Iio lam) = 0) (hc : 0 < c) (hκ : 0 < κ)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hU : Tendsto (fun y ↦ (ψ (Icc lam (lam + y))).toReal / (c * y ^ κ * L (1 / y)))
      (𝓝[>] 0) (𝓝 1)) :
    (fun t ↦ Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) ~[atTop]
      (fun t ↦ c * Real.Gamma (κ + 1) * t ^ (-κ) * L t) := by
  obtain ⟨hL₁_meas, hL₁_sv, hL₁_eq⟩ := isSlowlyVarying_edgeSV ψ hc hL hU
  let L₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ edgeCdf ψ lam (1 / x) / (c * (1 / x) ^ κ)
  let δ : ℝ := min (κ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hκ) zero_lt_one
  obtain ⟨A_p, hA_p, T_p, hT_p, hpos_Tp, hpot⟩ := (hL₁_sv.hasPotterBound hL₁_meas) δ hδ_pos
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t u ↦ Real.exp (-u) * (edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t))
  have hF_meas : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      (continuous_neg.rexp.measurable.mul
        (((measurable_edgeCdf ψ lam).comp (measurable_id.div_const t)).div_const
          (t ^ (-κ) * L₁ t))).aestronglyMeasurable
  let M_b : ℝ := c * A_p + (ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p
  have hF_le : ∀ᶠ t in atTop, ∀ᵐ u ∂μ,
      ‖F t u‖ ≤ M_b * Real.exp (-u) * (u ^ (κ - δ) + u ^ (κ + δ)) := by
    filter_upwards [eventually_ge_atTop T_p] with t ht
    have ht_pos : 0 < t := hT_p.trans_le ht
    have hL1t_pos : 0 < L₁ t := hpos_Tp t ht
    have hL1Tp_pos : 0 < L₁ T_p := hpos_Tp T_p le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    dsimp only [F]
    have h_edge_nn : 0 ≤ edgeCdf ψ lam (u / t) :=
      Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (div_nonneg
      h_edge_nn (mul_nonneg (Real.rpow_nonneg ht_pos.le _) hL1t_pos.le)))]
    have h_sum_nn : 0 ≤ u ^ (κ - δ) + u ^ (κ + δ) :=
      add_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hu_pos.le _)
    have h_univ_nn : 0 ≤ (ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p :=
      div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hA_p.le)
        (Real.rpow_nonneg hT_p.le _)) hL1Tp_pos.le
    rcases le_or_gt u (t / T_p) with hu_le | hu_gt
    · have htu_Tp : T_p ≤ t / u :=
        (le_div_iff₀ hu_pos).mpr (by nlinarith [(le_div_iff₀ hT_p).mp hu_le])
      have h_pot := hpot t ht (t / u) htu_Tp
      rw [show (t / u) / t = u⁻¹ by field_simp [ht_pos.ne', hu_pos.ne']] at h_pot
      have hL_tu : L₁ (t / u) = edgeCdf ψ lam (u / t) / (c * (u / t) ^ κ) := by
        dsimp only [L₁]; rw [indicator_of_mem (div_pos ht_pos hu_pos), one_div_div]
      change L₁ (t / u) / L₁ t ≤ A_p * u⁻¹ ^ 0 * max (u⁻¹ ^ δ) (u⁻¹ ^ (-δ)) at h_pot
      rw [hL_tu] at h_pot
      have h1 : edgeCdf ψ lam (u / t) / (c * (u / t) ^ κ) ≤
          A_p * max (u ^ (-δ)) (u ^ δ) * L₁ t := by
        have h' := (div_le_iff₀ hL1t_pos).mp h_pot
        rwa [Real.rpow_zero, mul_one, Real.inv_rpow hu_pos.le, Real.inv_rpow hu_pos.le,
          ← Real.rpow_neg hu_pos.le, ← Real.rpow_neg hu_pos.le, neg_neg] at h'
      have h_mul := mul_le_mul_of_nonneg_right h1
        (mul_pos hc (Real.rpow_pos_of_pos (div_pos hu_pos ht_pos) κ)).le
      rw [div_mul_cancel₀ _
        (mul_pos hc (Real.rpow_pos_of_pos (div_pos hu_pos ht_pos) κ)).ne'] at h_mul
      have h2 : edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t) ≤
          c * A_p * u ^ κ * max (u ^ (-δ)) (u ^ δ) := by
        refine (div_le_div_of_nonneg_right h_mul
          (mul_pos (Real.rpow_pos_of_pos ht_pos _) hL1t_pos).le).trans_eq ?_
        rw [Real.div_rpow hu_pos.le ht_pos.le, Real.rpow_neg ht_pos.le]
        field_simp [(Real.rpow_pos_of_pos ht_pos κ).ne', hL1t_pos.ne']
      have h_sum_max : u ^ κ * max (u ^ (-δ)) (u ^ δ) ≤ u ^ (κ - δ) + u ^ (κ + δ) := by
        have h1' : 0 ≤ u ^ (-δ) := Real.rpow_nonneg hu_pos.le _
        have h2' : 0 ≤ u ^ δ := Real.rpow_nonneg hu_pos.le _
        calc u ^ κ * max (u ^ (-δ)) (u ^ δ) ≤ u ^ κ * (u ^ (-δ) + u ^ δ) :=
              mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith))
                (Real.rpow_nonneg hu_pos.le _)
          _ = u ^ (κ - δ) + u ^ (κ + δ) := by
              rw [mul_add, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos, sub_eq_add_neg]
      have h_all : edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t) ≤
          c * A_p * (u ^ (κ - δ) + u ^ (κ + δ)) := by
        calc edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t)
            ≤ c * A_p * u ^ κ * max (u ^ (-δ)) (u ^ δ) := h2
          _ = c * A_p * (u ^ κ * max (u ^ (-δ)) (u ^ δ)) := by ring
          _ ≤ c * A_p * (u ^ (κ - δ) + u ^ (κ + δ)) :=
              mul_le_mul_of_nonneg_left h_sum_max (by positivity)
      calc Real.exp (-u) * (edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t))
          ≤ Real.exp (-u) * (M_b * (u ^ (κ - δ) + u ^ (κ + δ))) :=
            mul_le_mul_of_nonneg_left (h_all.trans (mul_le_mul_of_nonneg_right
              (by dsimp only [M_b]; linarith) h_sum_nn)) (Real.exp_nonneg _)
        _ = M_b * Real.exp (-u) * (u ^ (κ - δ) + u ^ (κ + δ)) := by ring
    · have h_pot := hpot t ht T_p le_rfl
      change L₁ T_p / L₁ t ≤ A_p * (T_p / t) ^ 0 * max ((T_p / t) ^ δ) ((T_p / t) ^ (-δ)) at h_pot
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT_p ht_pos) ((div_le_one ht_pos).mpr ht)
          hδ_pos, Real.rpow_zero, mul_one,
        Real.rpow_neg (div_pos hT_p ht_pos).le, ← Real.inv_rpow (div_pos hT_p ht_pos).le,
        inv_div, Real.div_rpow ht_pos.le hT_p.le] at h_pot
      have h_inv_L : (L₁ t)⁻¹ ≤ A_p * (t ^ δ / T_p ^ δ) / L₁ T_p := by
        have h1 := (div_le_iff₀ hL1t_pos).mp h_pot
        have h2 : L₁ T_p / L₁ t ≤ A_p * (t ^ δ / T_p ^ δ) := (div_le_iff₀ hL1t_pos).mpr h1
        have h3 := div_le_div_of_nonneg_right h2 hL1Tp_pos.le
        rw [div_div, mul_comm (L₁ t), ← div_div, div_self hL1Tp_pos.ne'] at h3
        simpa only [one_div] using h3
      have h_inv_all : (t ^ (-κ) * L₁ t)⁻¹ ≤ (A_p * T_p ^ κ / L₁ T_p) * u ^ (κ + δ) := by
        rw [mul_inv, Real.rpow_neg ht_pos.le, inv_inv]
        calc t ^ κ * (L₁ t)⁻¹ ≤ t ^ κ * (A_p * (t ^ δ / T_p ^ δ) / L₁ T_p) :=
              mul_le_mul_of_nonneg_left h_inv_L (Real.rpow_nonneg ht_pos.le _)
          _ = (A_p / (T_p ^ δ * L₁ T_p)) * t ^ (κ + δ) := by rw [Real.rpow_add ht_pos]; ring
          _ ≤ (A_p / (T_p ^ δ * L₁ T_p)) * (u * T_p) ^ (κ + δ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le
                ((div_lt_iff₀ hT_p).mp hu_gt).le (by positivity)) (by positivity)
          _ = (A_p * T_p ^ κ / L₁ T_p) * u ^ (κ + δ) := by
              rw [Real.mul_rpow hu_pos.le hT_p.le, Real.rpow_add hT_p]
              field_simp [(Real.rpow_pos_of_pos hT_p δ).ne', hL1Tp_pos.ne']
      have h_edge_u : edgeCdf ψ lam (u / t) ≤ (ψ Set.univ).toReal := by
        by_cases hy : 0 < u / t
        · rw [edgeCdf, indicator_of_mem (mem_Ioi.mpr hy)]
          exact ENNReal.toReal_mono (measure_ne_top ψ _) (measure_mono (subset_univ _))
        · rw [edgeCdf, indicator_of_notMem (mem_Ioi.not.mpr hy)]
          exact ENNReal.toReal_nonneg
      have h_num_le : edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t) ≤
          ((ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p) * (u ^ (κ - δ) + u ^ (κ + δ)) := by
        rw [div_eq_mul_inv]
        calc edgeCdf ψ lam (u / t) * (t ^ (-κ) * L₁ t)⁻¹
            ≤ (ψ Set.univ).toReal * ((A_p * T_p ^ κ / L₁ T_p) * u ^ (κ + δ)) :=
              mul_le_mul h_edge_u h_inv_all (inv_nonneg.mpr (mul_nonneg
                (Real.rpow_nonneg ht_pos.le _) hL1t_pos.le)) ENNReal.toReal_nonneg
          _ ≤ ((ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p) * (u ^ (κ - δ) + u ^ (κ + δ)) := by
              have hu1 : 0 ≤ u ^ (κ - δ) := Real.rpow_nonneg hu_pos.le _
              have h_c_nn : 0 ≤ (ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p :=
                div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hA_p.le)
                  (Real.rpow_nonneg hT_p.le _)) hL1Tp_pos.le
              calc (ψ Set.univ).toReal * (A_p * T_p ^ κ / L₁ T_p * u ^ (κ + δ))
                  = ((ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p) * u ^ (κ + δ) := by ring
                _ ≤ ((ψ Set.univ).toReal * A_p * T_p ^ κ / L₁ T_p) * (u ^ (κ - δ) + u ^ (κ + δ)) :=
                    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu1) h_c_nn
      calc Real.exp (-u) * (edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t))
          ≤ Real.exp (-u) * (M_b * (u ^ (κ - δ) + u ^ (κ + δ))) :=
            mul_le_mul_of_nonneg_left (h_num_le.trans (mul_le_mul_of_nonneg_right
              (by dsimp only [M_b]; linarith [mul_nonneg hc.le hA_p.le]) h_sum_nn))
              (Real.exp_nonneg _)
        _ = M_b * Real.exp (-u) * (u ^ (κ - δ) + u ^ (κ + δ)) := by ring
  have hF_lim : ∀ᵐ u ∂μ, Tendsto (fun t ↦ F t u) atTop (𝓝 (c * (u ^ κ * Real.exp (-u)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have h_sv_lim : Tendsto (fun t : ℝ ↦ L₁ (u⁻¹ * t) / L₁ t) atTop (𝓝 1) := by
      have htd := hL₁_sv.tendsto_div (inv_pos.mpr hu_pos)
      refine htd.congr' (hL₁_sv.eventually_pos.mono fun t _ ↦ ?_)
      change L₁ (u⁻¹ * t) / L₁ t = L₁ (u⁻¹ * t) / L₁ t
      rfl
    have h_prod := (tendsto_const_nhds (x := c * (u ^ κ * Real.exp (-u)))).mul h_sv_lim
    rw [mul_one] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL₁_sv.eventually_pos] with t ht hL1t
    have h_l1 : L₁ (u⁻¹ * t) = edgeCdf ψ lam (u / t) / (c * (u / t) ^ κ) := by
      dsimp only [L₁]
      rw [indicator_of_mem (mul_pos (inv_pos.mpr hu_pos) ht), show 1 / (u⁻¹ * t) = u / t by
        field_simp [hu_pos.ne', ht.ne']]
    dsimp only [F]; rw [h_l1, Real.div_rpow hu_pos.le ht.le, Real.rpow_neg ht.le]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hu_pos κ).ne', (Real.rpow_pos_of_pos ht κ).ne',
      hL1t.ne']
  have h_bound_int : Integrable (fun u ↦ M_b * Real.exp (-u) * (u ^ (κ - δ) + u ^ (κ + δ))) μ := by
    have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (κ - δ) * Real.exp (-(1 * u))) (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := κ - δ + 1)
        (by dsimp only [δ]; linarith [min_le_left (κ / 2) 1]) zero_lt_one).congr_fun
        (fun _ _ ↦ by rw [add_sub_cancel_right]) measurableSet_Ioi
    have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (κ + δ) * Real.exp (-(1 * u))) (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := κ + δ + 1)
        (by positivity) zero_lt_one).congr_fun
        (fun _ _ ↦ by rw [add_sub_cancel_right]) measurableSet_Ioi
    have h12 : Integrable (fun u : ℝ ↦ u ^ (κ - δ) * Real.exp (-(1 * u)) +
        u ^ (κ + δ) * Real.exp (-(1 * u))) μ := h1.add h2
    exact IntegrableOn.congr_fun (Integrable.const_mul h12 M_b) (fun u _ ↦ by
      rw [one_mul]; ring) measurableSet_Ioi
  have h_dct := tendsto_integral_filter_of_dominated_convergence _ hF_meas hF_le h_bound_int hF_lim
  have h_eval : ∫ u, c * (u ^ κ * Real.exp (-u)) ∂μ = c * Real.Gamma (κ + 1) := by
    change ∫ u in Ioi (0 : ℝ), c * (u ^ κ * Real.exp (-u)) = c * Real.Gamma (κ + 1)
    have hγ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := κ + 1) (by positivity) zero_lt_one
    rw [add_sub_cancel_right, div_one, Real.one_rpow, one_mul] at hγ
    have h_eq1 : ∫ u in Ioi (0 : ℝ), u ^ κ * Real.exp (-u) = Real.Gamma (κ + 1) :=
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [one_mul]).trans hγ
    rw [integral_const_mul, h_eq1]
  rw [h_eval] at h_dct
  have h_eq_L1 : (fun t ↦ Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) ~[atTop]
      (fun t ↦ c * Real.Gamma (κ + 1) * t ^ (-κ) * L₁ t) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h_div := h_dct.div_const (c * Real.Gamma (κ + 1))
    rw [div_self (mul_ne_zero hc.ne' (Real.Gamma_pos_of_pos (by positivity)).ne')] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL₁_sv.eventually_pos] with t ht hL1t
    change (∫ u in Ioi (0 : ℝ), F t u) / (c * Real.Gamma (κ + 1)) = _
    dsimp only [F]
    have hcov' : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * edgeCdf ψ lam (u / t) =
        t * ∫ y in Ioi (0 : ℝ), Real.exp (-t * y) * edgeCdf ψ lam y := by
      have h_eq2 : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * edgeCdf ψ lam (u / t) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-t * (u / t)) * edgeCdf ψ lam (u / t) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          rw [show -t * (u / t) = -u by field_simp [ht.ne']]
      rw [h_eq2]
      have hcov2 := integral_comp_mul_left_Ioi'
        (fun x ↦ Real.exp (-t * (x / t)) * edgeCdf ψ lam (x / t)) 0 ht
      rw [mul_zero, smul_eq_mul] at hcov2
      have h_eq3 : ∫ x in Ioi (0 : ℝ), Real.exp (-t * (t * x / t)) * edgeCdf ψ lam (t * x / t) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-t * x) * edgeCdf ψ lam x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_div_cancel_left₀ x ht.ne']
      rw [← hcov2, h_eq3]
    have h_pull : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (edgeCdf ψ lam (u / t) / (t ^ (-κ) * L₁ t)) =
        (∫ u in Ioi (0 : ℝ), Real.exp (-u) * edgeCdf ψ lam (u / t)) / (t ^ (-κ) * L₁ t) := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [h_pull, hcov', ← laplace_edge_tonelli ht]
    dsimp only [Pi.div_apply]; field_simp [hc.ne', (Real.Gamma_pos_of_pos (by positivity)).ne',
      (Real.rpow_pos_of_pos ht (-κ)).ne', hL1t.ne']
  exact h_eq_L1.trans (Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl hL₁_eq)

/-- Weighted Laplace–Stieltjes edge localization with $o$-remainder: under the edge tail
hypothesis, if $R$ is $\psi|_{[\lambda, \infty)}$-a.e. strongly measurable, continuous from the
right at $\lambda$, and $\int_{[\lambda, \infty)} e^{-t_0 x} |R(x)|\,\mathrm{d}\psi(x) < \infty$
for some $t_0 > 0$, then
$e^{\lambda t} \int_{[\lambda, \infty)} e^{-t x} R(x)\,\mathrm{d}\psi(x) -
c \Gamma(\kappa + 1) R(\lambda) t^{-\kappa} L(t) = o(t^{-\kappa} L(t))$ as $t \to +\infty$. -/
theorem isLittleO_laplaceStieltjes_edge_mul {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {lam c κ t₀ : ℝ} {L R : ℝ → ℝ} (hsupp : ψ (Iio lam) = 0) (hc : 0 < c) (hκ : 0 < κ)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hU : Tendsto (fun y ↦ (ψ (Icc lam (lam + y))).toReal / (c * y ^ κ * L (1 / y)))
      (𝓝[>] 0) (𝓝 1))
    (hR_meas : AEStronglyMeasurable R (ψ.restrict (Ici lam)))
    (hR_cont : ContinuousWithinAt R (Ici lam) lam)
    (ht₀ : 0 < t₀) (hR_int : IntegrableOn (fun x ↦ Real.exp (-t₀ * x) * |R x|) (Ici lam) ψ) :
    (fun t ↦ Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) * R x ∂ψ -
      c * Real.Gamma (κ + 1) * R lam * t ^ (-κ) * L t) =o[atTop]
      (fun t ↦ t ^ (-κ) * L t) := by
  have h_main := isEquivalent_laplaceStieltjes_edge hsupp hc hκ hL hU
  obtain ⟨hL₁_meas, hL₁_sv, hL₁_eq⟩ := isSlowlyVarying_edgeSV ψ hc hL hU
  let L₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun x ↦ edgeCdf ψ lam (1 / x) / (c * (1 / x) ^ κ)
  have h_const_o : (fun t ↦ R lam * (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ -
      c * Real.Gamma (κ + 1) * t ^ (-κ) * L t)) =o[atTop] (fun t ↦ t ^ (-κ) * L t) := by
    have h_bg : (fun t : ℝ ↦ c * Real.Gamma (κ + 1) * t ^ (-κ) * L t) =O[atTop]
        (fun t ↦ t ^ (-κ) * L t) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖c * Real.Gamma (κ + 1)‖, Eventually.of_forall fun t ↦ ?_⟩
      rw [show c * Real.Gamma (κ + 1) * t ^ (-κ) * L t =
        (c * Real.Gamma (κ + 1)) * (t ^ (-κ) * L t) by ring, norm_mul]
    exact (h_main.isLittleO.trans_isBigO h_bg).const_mul_left (R lam)
  have h_rem_o :
      (fun t ↦ Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ)
      =o[atTop] (fun t ↦ t ^ (-κ) * L t) := by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    let M_main : ℝ := c * Real.Gamma (κ + 1) + 1
    have hM_pos : 0 < M_main := by positivity
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hR_cont (ε / (2 * M_main))
      (div_pos hε (by positivity))
    have h_main_ev : ∀ᶠ t in atTop,
        Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ ≤ M_main * (t ^ (-κ) * L t) := by
      have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht hLt
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc.ne'
          (Real.Gamma_pos_of_pos (by positivity)).ne')
          (Real.rpow_pos_of_pos ht _).ne') hLt.ne')).mp h_main
      have hG_pos : 0 < c * Real.Gamma (κ + 1) :=
        mul_pos hc (Real.Gamma_pos_of_pos (by positivity))
      filter_upwards [h1.eventually (gt_mem_nhds (lt_add_of_pos_right 1 (inv_pos.mpr hG_pos))),
        eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with t ht htp hLt
      have hden_pos : 0 < c * Real.Gamma (κ + 1) * t ^ (-κ) * L t :=
        mul_pos (mul_pos hG_pos (Real.rpow_pos_of_pos htp _)) hLt
      have hmul := (div_lt_iff₀ hden_pos).mp ht
      have hrhs : (1 + (c * Real.Gamma (κ + 1))⁻¹) * (c * Real.Gamma (κ + 1) * t ^ (-κ) * L t) =
          M_main * (t ^ (-κ) * L t) := by
        dsimp only [M_main]; field_simp [hG_pos.ne']
      linarith
    have h_tail_small : (fun t : ℝ ↦ Real.exp (-(t - t₀) * δ) *
        (Real.exp (lam * t₀) *
          ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ)) =o[atTop]
        (fun t ↦ t ^ (-κ) * L₁ t) := by
      have h_exp : (fun t : ℝ ↦ Real.exp (-δ * t)) =o[atTop] (fun t ↦ t ^ (-κ) * L₁ t) := by
        have h_inv_sv : Tendsto (fun t : ℝ ↦ (L₁ t)⁻¹ * Real.exp (-(δ / 2) * t)) atTop (𝓝 0) := by
          have h_prod := (hL₁_sv.inv.tendsto_rpow_neg_mul_nhds_zero
            hL₁_meas.inv zero_lt_one).mul
            (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (δ / 2) (half_pos hδ_pos))
          rw [mul_zero] at h_prod
          refine h_prod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
          dsimp only [Function.comp_apply, Pi.inv_apply]
          rw [Real.rpow_neg_one, Real.rpow_one]
          have h_id : t⁻¹ * (L₁ t)⁻¹ * (t * Real.exp (-(δ / 2) * t)) =
              (L₁ t)⁻¹ * Real.exp (-(δ / 2) * t) := by field_simp [ht.ne']
          exact h_id
        refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ), hL₁_sv.eventually_pos] with t ht hL1t h0
          exact absurd h0 (mul_pos (Real.rpow_pos_of_pos ht _) hL1t).ne'
        · have h_all := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero κ (δ / 2)
            (half_pos hδ_pos)).mul h_inv_sv
          rw [mul_zero] at h_all
          refine h_all.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
          change t ^ κ * Real.exp (-(δ / 2) * t) * ((L₁ t)⁻¹ * Real.exp (-(δ / 2) * t)) =
            Real.exp (-δ * t) / (t ^ (-κ) * L₁ t)
          rw [Real.rpow_neg ht.le]
          have hexp : Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t) = Real.exp (-δ * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc t ^ κ * Real.exp (-(δ / 2) * t) * ((L₁ t)⁻¹ * Real.exp (-(δ / 2) * t))
              = (Real.exp (-(δ / 2) * t) * Real.exp (-(δ / 2) * t)) * (t ^ κ * (L₁ t)⁻¹) := by ring
            _ = Real.exp (-δ * t) / ((t ^ κ)⁻¹ * L₁ t) := by
                rw [hexp, div_eq_mul_inv, mul_inv, inv_inv]
      refine (h_exp.const_mul_left (Real.exp (t₀ * δ) *
        (Real.exp (lam * t₀) * ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ))).congr'
        (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [show -(t - t₀) * δ = t₀ * δ + -δ * t by ring, Real.exp_add]
      ring
    have h_tail_o_L : (fun t : ℝ ↦ Real.exp (-(t - t₀) * δ) *
        (Real.exp (lam * t₀) *
          ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ)) =o[atTop]
        (fun t ↦ t ^ (-κ) * L t) :=
      h_tail_small.trans_isEquivalent (Asymptotics.IsEquivalent.refl.mul hL₁_eq)
    filter_upwards [eventually_gt_atTop t₀, eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
      h_main_ev, (Asymptotics.isLittleO_iff.mp h_tail_o_L) (half_pos hε)]
      with t ht_t₀ ht_pos hLt h_m h_ts
    have h_base_int : IntegrableOn (fun x ↦ Real.exp (-t * x)) (Ici lam) ψ :=
      integrableOn_exp_neg_mul_Ici_of_finite ht_pos.le
    have h_R_int_t : IntegrableOn (fun x ↦ Real.exp (-t * x) * R x) (Ici lam) ψ := by
      refine (hR_int.const_mul (Real.exp (-(t - t₀) * lam))).mono'
        (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hR_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx]))
        (abs_nonneg _)
    have h_diff_int : IntegrableOn (fun x ↦ Real.exp (-t * x) * (R x - R lam)) (Ici lam) ψ :=
      (h_R_int_t.sub (h_base_int.mul_const (R lam))).congr_fun
        (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ici
    have h_ab : IntegrableOn (fun x ↦ Real.exp (-t₀ * x) * (|R x| + |R lam|)) (Ici lam) ψ :=
      (hR_int.add ((integrableOn_exp_neg_mul_Ici_of_finite ht₀.le).mul_const |R lam|)).congr_fun
        (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ici
    have h_ab_t : IntegrableOn (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) (Ici lam) ψ := by
      refine (h_ab.const_mul (Real.exp (-(t - t₀) * lam))).mono'
        (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul
          (hR_meas.norm.add aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity),
        ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx]))
        (by positivity)
    have h_dom_t : IntegrableOn (fun x ↦ (ε / (2 * M_main)) * Real.exp (-t * x) +
        (Ici (lam + δ)).indicator (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x) (Ici lam) ψ :=
      (h_base_int.const_mul _).add (h_ab_t.indicator measurableSet_Ici)
    have h_pt_bound : ∀ x ∈ Ici lam, ‖Real.exp (-t * x) * (R x - R lam)‖ ≤
        (ε / (2 * M_main)) * Real.exp (-t * x) +
          (Ici (lam + δ)).indicator (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x := by
      intro x hx; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases h_close : x < lam + δ
      · have hd : dist x lam < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]; linarith
        have hRx := hδ_cont hx hd; rw [Real.dist_eq] at hRx
        have h_ind_nn : 0 ≤ (Ici (lam + δ)).indicator
            (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x :=
          Set.indicator_nonneg (fun _ _ ↦ by positivity) x
        nlinarith [Real.exp_pos (-t * x)]
      · rw [indicator_of_mem (s := Ici (lam + δ)) (not_lt.mp h_close)]
        have h1 : Real.exp (-t * x) * |R x - R lam| ≤ Real.exp (-t * x) * (|R x| + |R lam|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)
        have h2 : 0 ≤ (ε / (2 * M_main)) * Real.exp (-t * x) := by positivity
        linarith
    have h_int_bound : ‖∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ‖ ≤
        (ε / (2 * M_main)) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ +
          ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ := by
      calc ‖∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ‖
          ≤ ∫ x in Ici lam, ‖Real.exp (-t * x) * (R x - R lam)‖ ∂ψ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ici lam, ((ε / (2 * M_main)) * Real.exp (-t * x) +
              (Ici (lam + δ)).indicator (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x) ∂ψ :=
            setIntegral_mono_on h_diff_int.norm h_dom_t measurableSet_Ici h_pt_bound
        _ = (ε / (2 * M_main)) * (∫ x in Ici lam, Real.exp (-t * x) ∂ψ) +
              ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ := by
            have h_f1 : IntegrableOn (fun x ↦ (ε / (2 * M_main)) * Real.exp (-t * x))
                (Ici lam) ψ := h_base_int.const_mul (ε / (2 * M_main))
            have h_f2 : IntegrableOn
                ((Ici (lam + δ)).indicator fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|))
                (Ici lam) ψ := h_ab_t.indicator measurableSet_Ici
            have h_split := integral_add h_f1 h_f2
            have h_eq_add : ∫ x in Ici lam, (ε / (2 * M_main)) * Real.exp (-t * x) +
                (Ici (lam + δ)).indicator
                  (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x ∂ψ =
                (∫ x in Ici lam, (ε / (2 * M_main)) * Real.exp (-t * x) ∂ψ) +
                  ∫ x in Ici lam,
                    (Ici (lam + δ)).indicator
                      (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x ∂ψ :=
              h_split
            have h_ind_eq : ∫ x in Ici lam,
                (Ici (lam + δ)).indicator
                  (fun x ↦ Real.exp (-t * x) * (|R x| + |R lam|)) x ∂ψ =
                ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ := by
              rw [setIntegral_indicator measurableSet_Ici, Ici_inter_Ici,
                max_eq_right (le_add_of_nonneg_right hδ_pos.le)]
            rw [h_eq_add, integral_const_mul, h_ind_eq]
    have h_tail_Ici : Real.exp (lam * t) *
        ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ ≤
        Real.exp (-(t - t₀) * δ) *
          (Real.exp (lam * t₀) * ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ) := by
      have h_ab_t2 := h_ab_t.mono_set (Ici_subset_Ici.mpr (by linarith : lam ≤ lam + δ))
      calc Real.exp (lam * t) * ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ
          ≤ Real.exp (lam * t) * ∫ x in Ici (lam + δ),
              (Real.exp (-(t - t₀) * (lam + δ))) *
                (Real.exp (-t₀ * x) * (|R x| + |R lam|)) ∂ψ := by
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_on h_ab_t2
              ((h_ab.mono_set (Ici_subset_Ici.mpr (by linarith))).const_mul _) measurableSet_Ici
              fun x hx ↦ ?_) (Real.exp_nonneg _)
            rw [← mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx]))
              (by positivity)
        _ = Real.exp (lam * t) * (Real.exp (-(t - t₀) * (lam + δ)) *
              ∫ x in Ici (lam + δ), Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ) := by
            rw [integral_const_mul]
        _ ≤ Real.exp (lam * t) * (Real.exp (-(t - t₀) * (lam + δ)) *
              ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (setIntegral_mono_set h_ab (ae_restrict_of_forall_mem measurableSet_Ici fun x _ ↦
                by positivity) (Ici_subset_Ici.mpr (by linarith)).eventuallySubset)
              (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = Real.exp (-(t - t₀) * δ) *
              (Real.exp (lam * t₀) *
                ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ) := by
            rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
              show lam * t + -(t - t₀) * (lam + δ) = -(t - t₀) * δ + lam * t₀ by ring,
              Real.exp_add, mul_assoc]
    have h_ts' : Real.exp (-(t - t₀) * δ) *
        (Real.exp (lam * t₀) * ∫ x in Ici lam, Real.exp (-t₀ * x) * (|R x| + |R lam|) ∂ψ) ≤
        (ε / 2) * (t ^ (-κ) * L t) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos (-κ)) hLt),
        abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _)
          (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ by positivity)))] at h_ts
      exact h_ts
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos (-κ)) hLt)]
    have h_m1 : Real.exp (lam * t) * ‖∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ‖ ≤
        (ε / (2 * M_main)) * (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) +
          Real.exp (lam * t) *
            ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ := by
      calc Real.exp (lam * t) * ‖∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ‖
          ≤ Real.exp (lam * t) * ((ε / (2 * M_main)) * (∫ x in Ici lam, Real.exp (-t * x) ∂ψ) +
              ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ) :=
            mul_le_mul_of_nonneg_left h_int_bound (Real.exp_nonneg _)
        _ = (ε / (2 * M_main)) * (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) +
              Real.exp (lam * t) *
                ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ := by
            ring
    have h_eps1 : (ε / (2 * M_main)) *
        (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ) ≤
        (ε / 2) * (t ^ (-κ) * L t) := by
      calc (ε / (2 * M_main)) * (Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ)
          ≤ (ε / (2 * M_main)) * (M_main * (t ^ (-κ) * L t)) :=
            mul_le_mul_of_nonneg_left h_m (by positivity)
        _ = (ε / 2) * (t ^ (-κ) * L t) := by field_simp [hM_pos.ne']
    have h_t1 : Real.exp (lam * t) *
        ∫ x in Ici (lam + δ), Real.exp (-t * x) * (|R x| + |R lam|) ∂ψ ≤
        (ε / 2) * (t ^ (-κ) * L t) := h_tail_Ici.trans h_ts'
    rw [Real.norm_eq_abs] at h_m1
    linarith [h_m1, h_eps1, h_t1]
  refine (h_rem_o.add h_const_o).congr'
    ((eventually_gt_atTop t₀).and (eventually_gt_atTop (0 : ℝ)) |>.mono fun t ht ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  have h_R_int_t : IntegrableOn (fun x ↦ Real.exp (-t * x) * R x) (Ici lam) ψ := by
    refine (hR_int.const_mul (Real.exp (-(t - t₀) * lam))).mono'
      (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hR_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hx, ht.1]))
      (abs_nonneg _)
  have h_base_int : IntegrableOn (fun x ↦ Real.exp (-t * x)) (Ici lam) ψ :=
    integrableOn_exp_neg_mul_Ici_of_finite ht.2.le
  dsimp only [Pi.add_apply]
  have h_sub_int : ∫ x in Ici lam, Real.exp (-t * x) * (R x - R lam) ∂ψ =
      (∫ x in Ici lam, Real.exp (-t * x) * R x ∂ψ) -
        R lam * ∫ x in Ici lam, Real.exp (-t * x) ∂ψ := by
    have h_eq1 : (fun x ↦ Real.exp (-t * x) * (R x - R lam)) =
        (fun x ↦ Real.exp (-t * x) * R x - Real.exp (-t * x) * R lam) := by
      ext x; ring
    rw [h_eq1, integral_sub h_R_int_t (h_base_int.mul_const (R lam)), integral_mul_const]
    ring
  rw [h_sub_int]; ring

/-- Multiplicative equivalence corollary of `isLittleO_laplaceStieltjes_edge_mul` when
$R(\lambda) \ne 0$. -/
theorem isEquivalent_laplaceStieltjes_edge_mul {ψ : Measure ℝ} [IsFiniteMeasure ψ]
    {lam c κ t₀ : ℝ} {L R : ℝ → ℝ} (hsupp : ψ (Iio lam) = 0) (hc : 0 < c) (hκ : 0 < κ)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hU : Tendsto (fun y ↦ (ψ (Icc lam (lam + y))).toReal / (c * y ^ κ * L (1 / y)))
      (𝓝[>] 0) (𝓝 1))
    (hR_meas : AEStronglyMeasurable R (ψ.restrict (Ici lam)))
    (hR_cont : ContinuousWithinAt R (Ici lam) lam)
    (ht₀ : 0 < t₀) (hR_int : IntegrableOn (fun x ↦ Real.exp (-t₀ * x) * |R x|) (Ici lam) ψ)
    (hR_ne : R lam ≠ 0) :
    (fun t ↦ Real.exp (lam * t) * ∫ x in Ici lam, Real.exp (-t * x) * R x ∂ψ) ~[atTop]
      (fun t ↦ c * Real.Gamma (κ + 1) * R lam * t ^ (-κ) * L t) := by
  have ho := isLittleO_laplaceStieltjes_edge_mul hsupp hc hκ hL hU hR_meas hR_cont ht₀ hR_int
  have h_bg : (fun t : ℝ ↦ t ^ (-κ) * L t) =O[atTop]
      (fun t ↦ c * Real.Gamma (κ + 1) * R lam * t ^ (-κ) * L t) := by
    rw [Asymptotics.isBigO_iff]
    have hcoeff : c * Real.Gamma (κ + 1) * R lam ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc.ne' (Real.Gamma_pos_of_pos (by positivity)).ne') hR_ne
    refine ⟨‖(c * Real.Gamma (κ + 1) * R lam)⁻¹‖, Eventually.of_forall fun t ↦ ?_⟩
    exact le_of_eq (by
      calc ‖t ^ (-κ) * L t‖
          = ‖((c * Real.Gamma (κ + 1) * R lam)⁻¹ * (c * Real.Gamma (κ + 1) * R lam)) *
              (t ^ (-κ) * L t)‖ := by rw [inv_mul_cancel₀ hcoeff, one_mul]
        _ = ‖(c * Real.Gamma (κ + 1) * R lam)⁻¹‖ *
              ‖c * Real.Gamma (κ + 1) * R lam * t ^ (-κ) * L t‖ := by
            rw [← norm_mul]; congr 1; ring)
  exact ho.trans_isBigO h_bg

/-! ### 7. Positive and Negative Benchmark Witnesses -/

/-- Standard Pareto probability density $f_\kappa(t) = (\kappa - 1)(1 + t)^{-\kappa}
\mathbf{1}_{t > 0}$ for $\kappa > 1$. -/
noncomputable def paretoTestDensity (κ t : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x ↦ (κ - 1) * (1 + x) ^ (-κ)) t

/-- Definitional unfolding of `paretoTestDensity`. -/
theorem paretoTestDensity_def (κ : ℝ) :
    paretoTestDensity κ = (Ioi (0 : ℝ)).indicator (fun x ↦ (κ - 1) * (1 + x) ^ (-κ)) := by rfl

@[simp, grind =]
theorem paretoTestDensity_apply (κ t : ℝ) :
    paretoTestDensity κ t = (Ioi (0 : ℝ)).indicator (fun x ↦ (κ - 1) * (1 + x) ^ (-κ)) t :=
  by rfl

/-- Standard unit-rate exponential density $e(t) = e^{-t}\mathbf{1}_{t > 0}$. -/
noncomputable def expTestDensity (t : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) t

/-- Definitional unfolding of `expTestDensity`. -/
theorem expTestDensity_def : expTestDensity = (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) :=
  by rfl

@[simp, grind =]
theorem expTestDensity_apply (t : ℝ) :
    expTestDensity t = (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) t := by rfl

/-- For $\kappa > 1$, `paretoTestDensity κ` is a bounded subexponential probability density on
$(0, \infty)$. -/
theorem isSubexponentialDensity_paretoTestDensity {κ : ℝ} (hκ : 1 < κ) :
    IsSubexponentialDensity (paretoTestDensity κ) ∧ ∀ t > 0, paretoTestDensity κ t ≤ κ - 1 := by
  have h_meas : Measurable (paretoTestDensity κ) :=
    (measurable_const.mul ((measurable_const.add measurable_id).pow_const (-κ))).indicator
      measurableSet_Ioi
  have h_nn : ∀ t > 0, 0 ≤ paretoTestDensity κ t := fun t ht ↦ by
    rw [paretoTestDensity_apply, indicator_of_mem ht]
    exact mul_nonneg (sub_nonneg.mpr hκ.le) (Real.rpow_nonneg (by linarith) _)
  have h_bdd : ∀ t > 0, paretoTestDensity κ t ≤ κ - 1 := fun t ht ↦ by
    rw [paretoTestDensity_apply, indicator_of_mem ht]
    have h1t : (1 + t) ^ (-κ) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith))
    nlinarith
  have h_int_eval : IntegrableOn (paretoTestDensity κ) (Ioi 0) volume ∧
      ∫ t in Ioi 0, paretoTestDensity κ t = 1 := by
    have h_shift := integrableOn_Ioi_rpow_of_lt (a := -κ) (c := (1 : ℝ)) (by linarith) zero_lt_one
    have h_int_pow : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ (-κ)) (Ioi 0) volume := by
      have heq : (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ (1 + x) ^ (-κ)) =
          fun x ↦ (Ioi (1 : ℝ)).indicator (fun y : ℝ ↦ y ^ (-κ)) (1 + x) := by
        ext x; by_cases hx : 0 < x
        · rw [indicator_of_mem hx, indicator_of_mem (by linarith : (1 : ℝ) < 1 + x)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (by linarith : ¬ (1 : ℝ) < 1 + x)]
      exact (integrable_indicator_iff measurableSet_Ioi).mp
        (heq ▸ ((integrable_indicator_iff measurableSet_Ioi).mpr h_shift).comp_add_left 1)
    have h_val : ∫ x in Ioi 0, (1 + x) ^ (-κ) = (κ - 1)⁻¹ := by
      have h_iv := integral_Ioi_rpow_of_lt (a := -κ) (by linarith) zero_lt_one
      have h_tr : ∫ x in Ioi 0, (1 + x) ^ (-κ) = ∫ y in Ioi (1 : ℝ), y ^ (-κ) := by
        simp only [← integral_indicator measurableSet_Ioi]
        rw [← integral_add_left_eq_self (fun y ↦ (Ioi (1 : ℝ)).indicator (fun z : ℝ ↦ z ^ (-κ)) y)
          (μ := volume) 1]
        congr 1; ext x; by_cases hx : 0 < x
        · rw [indicator_of_mem (mem_Ioi.mpr hx),
            indicator_of_mem (mem_Ioi.mpr (by linarith : (1 : ℝ) < 1 + x))]
        · rw [indicator_of_notMem (mem_Ioi.not.mpr hx),
            indicator_of_notMem (mem_Ioi.not.mpr (by linarith : ¬ (1 : ℝ) < 1 + x))]
      rw [h_tr, h_iv, Real.one_rpow, show -κ + 1 = -(κ - 1) by ring, div_neg, neg_div,
        neg_neg, one_div]
    refine ⟨IntegrableOn.congr_fun (Integrable.const_mul h_int_pow (κ - 1))
        (fun x hx ↦ by rw [paretoTestDensity_apply, indicator_of_mem hx]) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
        rw [paretoTestDensity_apply, indicator_of_mem hx]), integral_const_mul, h_val,
      mul_inv_cancel₀ (sub_ne_zero.mpr hκ.ne')]
  have h_prob : IsProbDensityIoi (paretoTestDensity κ) :=
    isProbDensityIoi_iff.mpr ⟨h_meas, h_nn, h_int_eval.1, h_int_eval.2⟩
  have h_rv : Asymptotics.IsRegularlyVarying (paretoTestDensity κ) (-κ) := by
    have h_base : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ (κ - 1) * t ^ (-κ)) (-κ) := by
      rw [Asymptotics.isRegularlyVarying_iff]
      refine ⟨eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
        mul_pos (sub_pos.mpr hκ) (Real.rpow_pos_of_pos hx _), fun c hc ↦ ?_⟩
      refine ((Asymptotics.isRegularlyVarying_rpow (-κ)).tendsto_div hc).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun x _ ↦ ?_)
      dsimp only [Pi.div_apply]; field_simp [(sub_pos.mpr hκ).ne']
    refine h_base.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
    have h_lim : Tendsto (fun t : ℝ ↦ ((1 + t) / t) ^ (-κ)) atTop (𝓝 ((1 : ℝ) ^ (-κ))) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h1
      refine (h1.rpow_const (p := -κ) (Or.inl one_ne_zero)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [add_div, div_self ht.ne', one_div, add_comm]
    rw [Real.one_rpow] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [paretoTestDensity_apply, indicator_of_mem ht, Real.div_rpow (by linarith) ht.le]
    field_simp [(sub_pos.mpr hκ).ne', (Real.rpow_pos_of_pos ht (-κ)).ne']
  exact ⟨h_prob.isSubexponentialDensity_of_isRegularlyVarying hκ h_rv, h_bdd⟩

/-- `expTestDensity` is a bounded probability density on $(0, \infty)$. -/
theorem isProbDensityIoi_expTestDensity :
    IsProbDensityIoi expTestDensity ∧ ∀ t > 0, expTestDensity t ≤ 1 := by
  have h_meas : Measurable expTestDensity :=
    (continuous_neg.rexp.measurable).indicator measurableSet_Ioi
  have h_nn : ∀ t > 0, 0 ≤ expTestDensity t := fun t ht ↦ by
    rw [expTestDensity_apply, indicator_of_mem ht]; exact (Real.exp_pos _).le
  have h_bdd : ∀ t > 0, expTestDensity t ≤ 1 := fun t ht ↦ by
    rw [expTestDensity_apply, indicator_of_mem ht]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h_int : IntegrableOn expTestDensity (Ioi 0) volume :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun t ht ↦ by rw [expTestDensity_apply, indicator_of_mem ht]) measurableSet_Ioi
  have h_eval : ∫ t in Ioi 0, expTestDensity t = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [expTestDensity_apply, indicator_of_mem ht]).trans integral_exp_neg_Ioi_zero
  exact ⟨isProbDensityIoi_iff.mpr ⟨h_meas, h_nn, h_int, h_eval⟩, h_bdd⟩

/-- `expTestDensity` is not a subexponential density. -/
theorem not_isSubexponentialDensity_expTestDensity : ¬ IsSubexponentialDensity expTestDensity := by
  intro hsub
  have hlt := (isSubexponentialDensity_iff.mp hsub).2.1
  have h1 := (isLongTailedDensity_iff.mp hlt).2 1
  have h_const : Tendsto (fun t : ℝ ↦ expTestDensity (t + 1) / expTestDensity t) atTop
      (𝓝 (Real.exp (-1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [expTestDensity_apply, expTestDensity_apply, indicator_of_mem (mem_Ioi.mpr ht),
      indicator_of_mem (mem_Ioi.mpr (by linarith : (0 : ℝ) < t + 1)), neg_add_rev, Real.exp_add,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have heq : (1 : ℝ) = Real.exp (-1) := tendsto_nhds_unique h1 h_const
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end ProbabilityTheory
