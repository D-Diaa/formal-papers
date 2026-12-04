module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentially Weighted Mild Estimates, Hitting-Time Truncations, and Weighted BDG Trace Bounds

Paper-independent $L^p$ and stopping-time estimates under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for mild stochastic PDEs on Hilbert spaces:

1. **Exponentially weighted $L^p \to L^\infty$ convolution bounds**
   (`PaperLib.ProbabilityTheory.exp_neg_mul_norm_factorizationOp_rpow_le`,
   `PaperLib.ProbabilityTheory.exp_neg_mul_norm_burgersConvOp_rpow_le`): weighted Hölder bounds
   with Abel–Laplace gamma prefactors vanishing as the exponential weight rate $L \to +\infty$.
2. **Continuous hitting-time truncation and measurability of stopped suprema**
   (`PaperLib.ProbabilityTheory.boundedHitStop`,
   `PaperLib.ProbabilityTheory.norm_le_of_le_boundedHitStop`,
   `PaperLib.ProbabilityTheory.measurable_sSup_Iic`,
   `PaperLib.ProbabilityTheory.measurable_sSup_Iic_stopped`):
   stopping-time localization on compact intervals `[0, T]` via countable dense evaluation.
3. **Weighted singular BDG trace integral bound**
   (`PaperLib.ProbabilityTheory.weighted_bdg_trace_rpow_integral_le`): weighted space-time
   $L^p$ estimate for singular mild stochastic convolutions from trace-class semigroup bounds.

## Main definitions

- `PaperLib.ProbabilityTheory.boundedHitStop`: truncated hitting time
  `T ⊓ firstHittingTime {x | R ≤ ‖x‖} X`.

## Main results

- `PaperLib.ProbabilityTheory.rpow_add_two_le`, `PaperLib.ProbabilityTheory.rpow_add_four_le`
- `PaperLib.ProbabilityTheory.exp_neg_mul_norm_factorizationOp_rpow_le`
- `PaperLib.ProbabilityTheory.exp_neg_mul_norm_burgersConvOp_rpow_le`
- `PaperLib.ProbabilityTheory.norm_le_of_le_boundedHitStop`
- `PaperLib.ProbabilityTheory.measurable_sSup_Iic`,
  `PaperLib.ProbabilityTheory.measurable_sSup_Iic_stopped`
- `PaperLib.ProbabilityTheory.weighted_bdg_trace_rpow_integral_le`

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapters 5 and 7, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponentially Weighted $L^p \to L^\infty$ Convolution Bounds -/

section WeightedConvolutionBounds

/-- Elementary $L^p$ convexity inequality $(a + b)^p \le 2^{p - 1}(a^p + b^p)$ for
$a, b \ge 0$ and $p \ge 1$. -/
theorem rpow_add_two_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr ha) (mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two p)
  have hL : 2 ^ p * (1 / 2 * a + 1 / 2 * b) ^ p = (a + b) ^ p := by
    rw [← Real.mul_rpow zero_le_two (by linarith : 0 ≤ 1 / 2 * a + 1 / 2 * b)]
    congr 1; ring
  have hR : 2 ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
    have h2 : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
      rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, sub_eq_add_neg]
    calc 2 ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p)
        = (2 ^ p * (1 / 2)) * (a ^ p + b ^ p) := by ring
      _ = 2 ^ (p - 1) * (a ^ p + b ^ p) := by rw [h2]
  exact hL ▸ hR ▸ hmul

/-- Four-term $L^p$ convexity inequality $(a + b + c + d)^p \le 4^{p - 1}(a^p + b^p + c^p + d^p)$
for nonnegative reals and $p \ge 1$. -/
theorem rpow_add_four_le {p a b c d : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ p ≤ 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h1 : (a + b + c + d) ^ p = ((a + b) + (c + d)) ^ p := by ring_nf
  rw [h1]
  have h2 := rpow_add_two_le hp (add_nonneg ha hb) (add_nonneg hc hd)
  have h3 := rpow_add_two_le hp ha hb
  have h4 := rpow_add_two_le hp hc hd
  have h2p : (0 : ℝ) ≤ 2 ^ (p - 1) := Real.rpow_nonneg zero_le_two _
  have hsq : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) = (4 : ℝ) ^ (p - 1) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  calc ((a + b) + (c + d)) ^ p
      ≤ 2 ^ (p - 1) * ((a + b) ^ p + (c + d) ^ p) := h2
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * (a ^ p + b ^ p) + 2 ^ (p - 1) * (c ^ p + d ^ p)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) h2p
    _ = (2 ^ (p - 1) * 2 ^ (p - 1)) * (a ^ p + b ^ p + c ^ p + d ^ p) := by ring
    _ = 4 ^ (p - 1) * (a ^ p + b ^ p + c ^ p + d ^ p) := by rw [hsq]

private lemma holder_rpow_weighted_jensen {γ t : ℝ} (hγ : 1 < γ) (ht0 : 0 ≤ t)
    {k g : ℝ → ℝ} (hk_nn : ∀ r ∈ Ioo 0 t, 0 ≤ k r) (hg_nn : ∀ r ∈ Ioo 0 t, 0 ≤ g r)
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ioo 0 t)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hk_int : IntegrableOn k (Ioo 0 t) volume)
    (hkg_int : IntegrableOn (fun r ↦ k r * g r ^ γ) (Ioo 0 t) volume) :
    (∫ r in Ioo 0 t, k r * g r) ^ γ ≤
      (∫ r in Ioo 0 t, k r) ^ (γ - 1) * ∫ r in Ioo 0 t, k r * g r ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rcases ht0.eq_or_lt with rfl | _
  · simp [Real.zero_rpow hγ0.ne']
  · let γ' : ℝ := γ / (γ - 1)
    have hγ'_pos : 0 < γ' := div_pos hγ0 hγ1
    have hγγ' : γ'.HolderConjugate γ := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · exact (one_lt_div hγ1).mpr (by linarith)
      · dsimp [γ']; field_simp [hγ0.ne', hγ1.ne']; ring
    have h1γ : 1 - 1 / γ = 1 / γ' := by
      dsimp [γ']; field_simp [hγ0.ne', hγ1.ne']
    let μ := volume.restrict (Ioo 0 t)
    have hk1_mem : MemLp (fun r ↦ k r ^ (1 - 1 / γ)) (ENNReal.ofReal γ') μ := by
      have h1γ0 : 0 ≤ 1 - 1 / γ := by rw [h1γ]; positivity
      refine (integrable_norm_rpow_iff
        ((Real.continuous_rpow_const h1γ0).comp_aestronglyMeasurable hk_meas)
        (ENNReal.ofReal_pos.mpr hγ'_pos).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hγ'_pos.le]
      refine hk_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
      have hkr := hk_nn r hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hkr _), ← Real.rpow_mul hkr, h1γ,
        one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
    have hk2_mem : MemLp (fun r ↦ k r ^ (1 / γ) * g r) (ENNReal.ofReal γ) μ := by
      have hγ_inv_nn : 0 ≤ 1 / γ := by positivity
      refine (integrable_norm_rpow_iff
        (((Real.continuous_rpow_const hγ_inv_nn).comp_aestronglyMeasurable hk_meas).mul hg_meas)
        (ENNReal.ofReal_pos.mpr hγ0).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hγ0.le]
      refine hkg_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
      have hkr := hk_nn r hr
      have hgr := hg_nn r hr
      rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hkr _) hgr),
        Real.mul_rpow (Real.rpow_nonneg hkr _) hgr, ← Real.rpow_mul hkr,
        one_div_mul_cancel hγ0.ne', Real.rpow_one]
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hγγ'
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        Real.rpow_nonneg (hk_nn r hr) _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (hk_nn r hr) _) (hg_nn r hr))
      hk1_mem hk2_mem
    have hlhs : (∫ r in Ioo 0 t, k r ^ (1 - 1 / γ) * (k r ^ (1 / γ) * g r)) =
        ∫ r in Ioo 0 t, k r * g r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hkr := hk_nn r hr
      rcases hkr.eq_or_lt with h0 | hk_pos
      · have he1 : 1 - 1 / γ ≠ 0 := by rw [h1γ]; positivity
        rw [← h0, Real.zero_rpow he1, zero_mul, zero_mul]
      · rw [← mul_assoc, ← Real.rpow_add hk_pos, sub_add_cancel, Real.rpow_one]
    have hk1_int : (∫ r, (k r ^ (1 - 1 / γ)) ^ γ' ∂μ) = ∫ r in Ioo 0 t, k r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [← Real.rpow_mul (hk_nn r hr), h1γ, one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
    have hk2_int : (∫ r, (k r ^ (1 / γ) * g r) ^ γ ∂μ) =
        ∫ r in Ioo 0 t, k r * g r ^ γ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (hk_nn r hr) _) (hg_nn r hr),
        ← Real.rpow_mul (hk_nn r hr), one_div_mul_cancel hγ0.ne', Real.rpow_one]
    rw [hlhs] at hhold
    change ∫ r in Ioo 0 t, k r * g r ≤
      (∫ r, (k r ^ (1 - 1 / γ)) ^ γ' ∂μ) ^ (1 / γ') *
        (∫ r, (k r ^ (1 / γ) * g r) ^ γ ∂μ) ^ (1 / γ) at hhold
    rw [hk1_int, hk2_int] at hhold
    have hpow := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun r hr ↦ mul_nonneg (hk_nn r hr) (hg_nn r hr))
      hhold hγ0.le
    have hI1_nn : 0 ≤ ∫ r in Ioo 0 t, k r :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦ hk_nn r hr
    have hI2_nn : 0 ≤ ∫ r in Ioo 0 t, k r * g r ^ γ :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (hk_nn r hr) (Real.rpow_nonneg (hg_nn r hr) _)
    rw [Real.mul_rpow (Real.rpow_nonneg hI1_nn _) (Real.rpow_nonneg hI2_nn _),
      ← Real.rpow_mul hI1_nn, ← Real.rpow_mul hI2_nn, one_div_mul_cancel hγ0.ne',
      Real.rpow_one, one_div_mul_eq_div,
      show γ / γ' = γ - 1 by dsimp [γ']; field_simp [hγ0.ne', hγ1.ne']] at hpow
    exact hpow

private lemma holder_exp_rpow_kernel_bound {a p L t : ℝ} (hp : 1 < p)
    (ha : -(1 - 1 / p) < a) (hL : 0 < L) (ht0 : 0 ≤ t) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Ioo 0 t, 0 ≤ g s)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hg_lp : IntegrableOn (fun s ↦ (Real.exp (-L * s) * g s) ^ p) (Ioo 0 t) volume) :
    let q := p / (p - 1)
    let γ := -a * q
    IntegrableOn (fun s ↦ (t - s) ^ a * g s) (Ioo 0 t) volume ∧
    (Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ a * g s) ^ p ≤
      ((q * L) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1) *
        ∫ s in Ioo 0 t, (Real.exp (-L * s) * g s) ^ p := by
  intro q γ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < q := div_pos hp0 hp1
  have h1p : 1 - 1 / p = 1 / q := by dsimp [q]; field_simp [hp0.ne', hp1.ne']
  have hγ_lt1 : γ < 1 := by
    have h1 : -a < 1 - 1 / p := by linarith
    have h2 : (-a) * q < (1 / q) * q := mul_lt_mul_of_pos_right (h1p ▸ h1) hq_pos
    rw [one_div_mul_cancel hq_pos.ne'] at h2
    exact h2
  have hqL_pos : 0 < q * L := mul_pos hq_pos hL
  have hg_unw_lp : IntegrableOn (fun s ↦ g s ^ p) (Ioo 0 t) volume := by
    refine (hg_lp.const_mul (Real.exp (p * L * t))).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hg_meas)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hgs := hg_nn s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hgs _)]
    have hexp_eq : Real.exp (p * L * s) * (Real.exp (-L * s) * g s) ^ p = g s ^ p := by
      rw [Real.mul_rpow (Real.exp_nonneg _) hgs, ← Real.exp_mul,
        show -L * s * p = -(p * L * s) by ring, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    rw [← hexp_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le (mul_nonneg hp0.le hL.le)))
      (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hgs) _)
  have hker_int_t : IntegrableOn
      (fun s ↦ (t - s) ^ (-γ) * Real.exp (-(q * L) * (t - s))) (Ioo 0 t) volume ∧
      (∫ s in Ioo 0 t, (t - s) ^ (-γ) * Real.exp (-(q * L) * (t - s))) =
        abelLaplaceFactor γ (q * L) t := by
    have hIoc := (integrableOn_rpow_neg_mul_exp_neg_mul_Ioi hγ_lt1 hqL_pos).mono_set
      (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0)
    have hInt : IntervalIntegrable (fun r ↦ r ^ (-γ) * Real.exp (-(q * L) * r)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr hIoc
    have hSub : IntegrableOn (fun s ↦ (t - s) ^ (-γ) * Real.exp (-(q * L) * (t - s)))
        (Ioo 0 t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
        (by simpa [sub_self, sub_zero] using hInt.comp_sub_left t |>.symm)).mono_set
        Ioo_subset_Ioc_self
    refine ⟨hSub, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-γ) * Real.exp (-(q * L) * r)) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht0, abelLaplaceFactor_def]
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; exact ⟨hp, by dsimp [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  let μ := volume.restrict (Ioo 0 t)
  have hint_prod : IntegrableOn (fun s ↦ (t - s) ^ a * g s) (Ioo 0 t) volume := by
    have haq : -1 < a * q := by nlinarith
    have hsub_int : IntegrableOn (fun s ↦ (t - s) ^ (a * q)) (Ioo 0 t) volume := by
      rcases ht0.eq_or_lt with rfl | ht_pos
      · simp
      · have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          haq).comp_sub_left t).symm
        rw [sub_self, sub_zero] at h1
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp h1).mono_set
          Ioo_subset_Ioc_self
    have hprod_sm : AEStronglyMeasurable (fun s ↦ (t - s) ^ a * g s) μ :=
      (Measurable.aestronglyMeasurable (by fun_prop)).mul hg_meas
    refine (hsub_int.add hg_unw_lp).mono' hprod_sm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have hxa : 0 ≤ (t - s) ^ a := Real.rpow_nonneg hts a
    have hgs : 0 ≤ g s := hg_nn s hs
    rw [Real.norm_of_nonneg (mul_nonneg hxa hgs)]
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / q)
      (by positivity : (0 : ℝ) ≤ 1 / p) (Real.rpow_nonneg hxa q)
      (Real.rpow_nonneg hgs p) (by rw [← h1p]; ring)
    have hL1 : (((t - s) ^ a) ^ q) ^ (1 / q) = (t - s) ^ a := by
      rw [← Real.rpow_mul hxa, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hR1 : (g s ^ p) ^ (1 / p) = g s := by
      rw [← Real.rpow_mul hgs, mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [hL1, hR1] at hgm
    have hq_le1 : 1 / q ≤ 1 := by rw [← h1p]; linarith [one_div_pos.mpr hp0]
    have hp_le1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp.le hp0.le
    have hpow_q : ((t - s) ^ a) ^ q = (t - s) ^ (a * q) := (Real.rpow_mul hts a q).symm
    calc (t - s) ^ a * g s ≤ 1 / q * ((t - s) ^ a) ^ q + 1 / p * g s ^ p := hgm
      _ ≤ 1 * (t - s) ^ (a * q) + 1 * g s ^ p := by
        rw [hpow_q]
        exact add_le_add
          (mul_le_mul_of_nonneg_right hq_le1 (Real.rpow_nonneg hts _))
          (mul_le_mul_of_nonneg_right hp_le1 (Real.rpow_nonneg hgs _))
      _ = (t - s) ^ (a * q) + g s ^ p := by ring
  refine ⟨hint_prod, ?_⟩
  rcases ht0.eq_or_lt with rfl | _
  · simp only [Ioo_self, setIntegral_empty, mul_zero, Real.zero_rpow hp0.ne', le_rfl]
  · have hrew : Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ a * g s =
        ∫ s in Ioo 0 t, ((t - s) ^ a * Real.exp (-L * (t - s))) *
          (Real.exp (-L * s) * g s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      have hexp : Real.exp (-L * t) = Real.exp (-L * (t - s)) * Real.exp (-L * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hker_mem : MemLp (fun s ↦ (t - s) ^ a * Real.exp (-L * (t - s)))
        (ENNReal.ofReal q) μ := by
      have hker_m : Measurable (fun s ↦ (t - s) ^ a * Real.exp (-L * (t - s))) :=
        ((measurable_const.sub measurable_id).pow_const a).mul
          (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)))
      refine (integrable_norm_rpow_iff hker_m.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hq_pos.le]
      refine hker_int_t.1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have hts := sub_nonneg.mpr hs.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hts _) (Real.exp_nonneg _)),
        Real.mul_rpow (Real.rpow_nonneg hts _) (Real.exp_nonneg _), ← Real.rpow_mul hts,
        ← Real.exp_mul, show a * q = -γ by dsimp [γ]; ring,
        show -L * (t - s) * q = -(q * L) * (t - s) by ring]
    have hg_exp_mem : MemLp (fun s ↦ Real.exp (-L * s) * g s) (ENNReal.ofReal p) μ := by
      have hexp_m : Measurable (fun s : ℝ ↦ Real.exp (-L * s)) :=
        Real.measurable_exp.comp (measurable_const.mul measurable_id)
      refine (integrable_norm_rpow_iff (hexp_m.aestronglyMeasurable.mul hg_meas)
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hg_lp.congr_fun (fun s hs ↦ by
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nn s hs))])
        measurableSet_Ioo
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.exp_nonneg _))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hg_nn s hs))
      hker_mem hg_exp_mem
    have hker_eq : (∫ s, ((t - s) ^ a * Real.exp (-L * (t - s))) ^ q ∂μ) =
        abelLaplaceFactor γ (q * L) t := by
      rw [← hker_int_t.2]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts := sub_nonneg.mpr hs.2.le
      rw [Real.mul_rpow (Real.rpow_nonneg hts _) (Real.exp_nonneg _), ← Real.rpow_mul hts,
        ← Real.exp_mul, show a * q = -γ by dsimp [γ]; ring,
        show -L * (t - s) * q = -(q * L) * (t - s) by ring]
    rw [← hrew] at hhold
    rw [hker_eq] at hhold
    have hI_nn : 0 ≤ Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ a * g s :=
      mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (hg_nn s hs))
    have hpow := Real.rpow_le_rpow hI_nn hhold hp0.le
    have hAL_nn := abelLaplaceFactor_nonneg γ (q * L) t
    have hG_nn : 0 ≤ ∫ s in Ioo 0 t, (Real.exp (-L * s) * g s) ^ p :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nn s hs)) _
    rw [Real.mul_rpow (Real.rpow_nonneg hAL_nn _) (Real.rpow_nonneg hG_nn _),
      ← Real.rpow_mul hAL_nn, ← Real.rpow_mul hG_nn, one_div_mul_cancel hp0.ne',
      Real.rpow_one, one_div_mul_eq_div,
      show p / q = p - 1 by dsimp [q]; field_simp [hp0.ne', hp1.ne']] at hpow
    have hAL_le := Real.rpow_le_rpow hAL_nn
      (abelLaplaceFactor_le_rpow_mul_gamma hγ_lt1 hqL_pos t) hp1.le
    exact hpow.trans (mul_le_mul_of_nonneg_right hAL_le hG_nn)

/-- Exponentially weighted $L^p \to L^\infty$ bound for the factorization operator
`factorizationOp b ev hev α 0`: for $1 < p$, $1/p < \alpha$, $L > 0$, and $t \ge 0$,
$(e^{-L t} \|(G_{\alpha, 0} f)(t)\|)^p \le
  ((q L)^{(1 - \alpha)q - 1} \Gamma(1 - (1 - \alpha)q))^{p - 1}
  \int_0^t (e^{-L s} \|f(s)\|)^p\,\mathrm{d}s$
where $q = p / (p - 1)$. -/
theorem exp_neg_mul_norm_factorizationOp_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {α L p t : ℝ} (hp : 1 < p) (hα0 : 1 / p < α) (hL : 0 < L) (ht0 : 0 ≤ t) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)))
    (hf_lp : IntegrableOn (fun s ↦ (Real.exp (-L * s) * ‖f s‖) ^ p) (Ioo 0 t) volume) :
    let q := p / (p - 1)
    let γ := (1 - α) * q
    (Real.exp (-L * t) * ‖factorizationOp b ev hev α 0 f t‖) ^ p ≤
      ((q * L) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1) *
        ∫ s in Ioo 0 t, (Real.exp (-L * s) * ‖f s‖) ^ p := by
  intro q γ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmain := holder_exp_rpow_kernel_bound (a := α - 1) hp (by linarith) hL ht0
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
  have hnorm_le : ‖factorizationOp b ev hev α 0 f t‖ ≤
      ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖ := by
    rw [factorizationOp_apply]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : ∀ s ∈ Ioo 0 t,
        ‖(t - s) ^ (α - 1) •
          (Real.exp (-(0 : ℝ) * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s))‖ ≤
          (t - s) ^ (α - 1) * ‖f s‖ := fun s ⟨_, hst⟩ ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
      simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hts _)
      simpa only [one_mul] using (ContinuousLinearMap.le_opNorm _ (f s)).trans
        (mul_le_mul_of_nonneg_right (b.norm_spectralSemigroupOp_le_one ev hev (t - s))
          (norm_nonneg _))
    have hlhs_meas : AEStronglyMeasurable
        (fun s ↦ (t - s) ^ (α - 1) •
          (Real.exp (-(0 : ℝ) * (t - s)) • b.spectralSemigroupOp ev hev (t - s) (f s)))
        (volume.restrict (Ioo 0 t)) := by
      let G : ℕ → ℝ → H := fun N s ↦ (t - s) ^ (α - 1) •
        ∑ k ∈ Finset.range N, (Real.exp (-ev k * max (t - s) 0) * b.repr (f s) k) • b k
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
        (Measurable.aestronglyMeasurable (by fun_prop)).smul
          (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
            ((Measurable.aestronglyMeasurable (by fun_prop)).mul
              (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hf_meas).congr
                (Eventually.of_forall fun s ↦ by
                  simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
              aestronglyMeasurable_const)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      refine ((b.tendsto_galerkinProj _).const_smul ((t - s) ^ (α - 1))).congr fun N ↦ ?_
      · simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
        dsimp only [G]; congr 1; rw [b.galerkinProj_eq_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [b.repr_spectralSemigroupOp]
    refine setIntegral_mono_on (hmain.1.mono' hlhs_meas.norm ?_) hmain.1 measurableSet_Ioo hdom
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_norm]; exact hdom s hs
  have hmul : Real.exp (-L * t) * ‖factorizationOp b ev hev α 0 f t‖ ≤
      Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * ‖f s‖ :=
    mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hmul hp0.le
  have hmain2 := hmain.2
  rw [show -(α - 1) * (p / (p - 1)) = γ by dsimp [γ]; ring] at hmain2
  exact hpow.trans hmain2

/-- Exponentially weighted $L^p \to L^\infty$ bound for the Burgers fractional-power convolution
operator `burgersConvOp b ev hev ϑ 0`: for $\vartheta \in (0, 1)$, $p > 1 / (1 - \vartheta)$,
$L > 0$, and $t \ge 0$,
$(e^{-L t} \|(B_{\vartheta, 0} f)(t)\|)^p \le
  ((\vartheta / e)^\vartheta)^p ((q L)^{\vartheta q - 1} \Gamma(1 - \vartheta q))^{p - 1}
  \int_0^t (e^{-L s} \|f(s)\|)^p\,\mathrm{d}s$
where $q = p / (p - 1)$. -/
theorem exp_neg_mul_norm_burgersConvOp_rpow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {ϑ L p t : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hp : 1 / (1 - ϑ) < p) (hL : 0 < L)
    (ht0 : 0 ≤ t) {f : ℝ → H}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 t)))
    (hf_lp : IntegrableOn (fun s ↦ (Real.exp (-L * s) * ‖f s‖) ^ p) (Ioo 0 t) volume) :
    let q := p / (p - 1)
    let γ := ϑ * q
    (Real.exp (-L * t) * ‖burgersConvOp b ev hev ϑ 0 f t‖) ^ p ≤
      ((ϑ / Real.exp 1) ^ ϑ) ^ p *
        ((q * L) ^ (γ - 1) * Real.Gamma (1 - γ)) ^ (p - 1) *
        ∫ s in Ioo 0 t, (Real.exp (-L * s) * ‖f s‖) ^ p := by
  intro q γ
  have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ.2
  have hp1_lt : 1 < p := ((one_lt_div h1ϑ).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1_lt
  have hϑ_cond : -(1 - 1 / p) < -ϑ := by
    have h1 : 1 / p < 1 - ϑ := (div_lt_iff₀ hp0).mpr (by
      have := (div_lt_iff₀ h1ϑ).mp hp; linarith)
    linarith
  have hC_nn : 0 ≤ (ϑ / Real.exp 1) ^ ϑ :=
    Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) ϑ
  have hmain := holder_exp_rpow_kernel_bound (a := -ϑ) hp1_lt hϑ_cond hL ht0
    (fun s _ ↦ norm_nonneg (f s)) hf_meas.norm hf_lp
  have hnorm_le : ‖burgersConvOp b ev hev ϑ 0 f t‖ ≤
      (ϑ / Real.exp 1) ^ ϑ * ∫ s in Ioo 0 t, (t - s) ^ (-ϑ) * ‖f s‖ := by
    rw [burgersConvOp_apply, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : ∀ s ∈ Ioo 0 t,
        ‖if hs : s < t then
            Real.exp (-(0 : ℝ) * (t - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
          else 0‖ ≤ (ϑ / Real.exp 1) ^ ϑ * ((t - s) ^ (-ϑ) * ‖f s‖) := fun s ⟨_, hst⟩ ↦ by
      simp only [hst, ↓reduceDIte, neg_zero, zero_mul, Real.exp_zero, one_smul]
      have hts : 0 < t - s := sub_pos.mpr hst
      have hsg : ‖b.spectralWeightedSemigroup ev hev ϑ (t - s) hts (f s)‖ ≤
          ((ϑ / Real.exp 1) ^ ϑ * (t - s) ^ (-ϑ)) * ‖f s‖ :=
        (ContinuousLinearMap.le_opNorm _ (f s)).trans
          (mul_le_mul_of_nonneg_right
            (norm_spectralWeightedSemigroup_le_exact b hev hϑ hts) (norm_nonneg _))
      exact hsg.trans_eq (by ring)
    have hlhs_meas : AEStronglyMeasurable
        (fun s ↦ if hs : s < t then
            Real.exp (-(0 : ℝ) * (t - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (f s)
          else 0) (volume.restrict (Ioo 0 t)) := by
      let G : ℕ → ℝ → H := fun N s ↦
        ∑ k ∈ Finset.range N, ((ev k) ^ ϑ * Real.exp (-ev k * (t - s)) * b.repr (f s) k) • b k
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
        Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          ((Measurable.aestronglyMeasurable (by fun_prop)).mul
            (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hf_meas).congr
              (Eventually.of_forall fun s ↦ by
                simp [innerSL_apply_apply, b.repr_apply_apply]))).smul
            aestronglyMeasurable_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨_, hst⟩
      simp only [hst, ↓reduceDIte, neg_zero, zero_mul, Real.exp_zero, one_smul]
      have hts : 0 < t - s := sub_pos.mpr hst
      refine (b.tendsto_galerkinProj _).congr fun N ↦ ?_
      dsimp only [G]; rw [b.galerkinProj_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (t - s) hts (f s) k]
    refine setIntegral_mono_on
      ((hmain.1.const_mul ((ϑ / Real.exp 1) ^ ϑ)).mono' hlhs_meas.norm ?_)
      (hmain.1.const_mul ((ϑ / Real.exp 1) ^ ϑ)) measurableSet_Ioo hdom
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_norm]; exact hdom s hs
  have hmul : Real.exp (-L * t) * ‖burgersConvOp b ev hev ϑ 0 f t‖ ≤
      (ϑ / Real.exp 1) ^ ϑ *
        (Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ (-ϑ) * ‖f s‖) :=
    (mul_le_mul_of_nonneg_left hnorm_le (Real.exp_nonneg _)).trans_eq (by ring)
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hmul hp0.le
  have hI_nn : 0 ≤ Real.exp (-L * t) * ∫ s in Ioo 0 t, (t - s) ^ (-ϑ) * ‖f s‖ :=
    mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _))
  rw [Real.mul_rpow hC_nn hI_nn] at hpow
  have hmain2 := hmain.2
  rw [show -(-ϑ) * (p / (p - 1)) = γ by dsimp [γ]; ring] at hmain2
  have hmain' := mul_le_mul_of_nonneg_left hmain2 (Real.rpow_nonneg hC_nn p)
  exact hpow.trans (hmain'.trans_eq (by ring))

end WeightedConvolutionBounds

/-! ### 2. Continuous Stopping-Time Truncation and Weighted BDG Trace Bounds -/

section StoppingTimeAndTraceBounds

private def icDense (t : ℝ≥0) : Set ℝ≥0 :=
  {t} ∪ (fun q : ℚ ↦ (q : ℝ).toNNReal) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t}

private lemma icDense_countable (t : ℝ≥0) : (icDense t).Countable :=
  (Set.countable_singleton t).union ((Set.to_countable _).image _)

private lemma icDense_subset_Iic (t : ℝ≥0) : icDense t ⊆ Iic t := by
  rintro s (rfl | ⟨q, hq, rfl⟩)
  · exact le_rfl
  · exact Real.toNNReal_le_iff_le_coe.mpr hq.2

private lemma forall_Iic_le_of_icDense_le {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0)
    {r : ℝ} (h : ∀ s ∈ icDense t, f s ≤ r) : ∀ s ∈ Iic t, f s ≤ r := by
  intro s hs
  by_cases hst : s = t
  · subst hst; exact h s (Or.inl rfl)
  · have hlt : s < t := lt_of_le_of_ne hs hst
    have hex : ∀ n : ℕ, ∃ q : ℚ,
        (s : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (t : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) := fun n ↦
      exists_rat_btwn (lt_min (NNReal.coe_lt_coe.mpr hlt) (lt_add_of_pos_right _ (by positivity)))
    choose q hq1 hq2 using hex
    let sn : ℕ → ℝ≥0 := fun n ↦ ((q n : ℝ)).toNNReal
    have hq_mem : ∀ n, sn n ∈ icDense t := fun n ↦ by
      refine Or.inr ⟨q n, ⟨s.coe_nonneg.trans (hq1 n).le, ?_⟩, rfl⟩
      exact (hq2 n).le.trans (min_le_left _ _)
    have hhi_lim : Tendsto (fun n : ℕ ↦ (s : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hsn_lim : Tendsto sn atTop (𝓝 s) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_lim
        (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [Real.coe_toNNReal _ (s.coe_nonneg.trans (hq1 n).le)]
        exact (hq1 n).le
      · rw [Real.coe_toNNReal _ (s.coe_nonneg.trans (hq1 n).le)]
        exact (hq2 n).le.trans (min_le_right _ _)
    exact le_of_tendsto ((hf.tendsto s).comp hsn_lim)
      (Eventually.of_forall fun n ↦ h (sn n) (hq_mem n))

/-- Measurability of the running supremum $\sup_{s \in [0, t]} \|X_s(\omega)\|$ with respect to
`ℱ t` for any adapted continuous Hilbert-valued process `X`. -/
theorem measurable_sSup_Iic {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t)) := by
  refine measurable_of_Iic fun r ↦ ?_
  have heq : (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t)) ⁻¹' Iic r =
      ⋂ s ∈ icDense t, {ω | ‖X s ω‖ ≤ r} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hsup s hs
      have hbdd : BddAbove ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic t) := by
        have hcomp : IsCompact (Iic t) := by simpa only [← Icc_bot] using isCompact_Icc
        exact (hcomp.image (hX_cont ω).norm).bddAbove
      exact (le_csSup hbdd ⟨s, icDense_subset_Iic t hs, rfl⟩).trans hsup
    · intro hd
      have hne : ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic t).Nonempty := ⟨‖X 0 ω‖, 0, by simp, rfl⟩
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      exact forall_Iic_le_of_icDense_le (hX_cont ω).norm t hd s hs
  rw [heq]
  refine MeasurableSet.biInter (icDense_countable t) fun s hs ↦ ?_
  have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ‖X s ω‖) :=
    ((hX_adapt s).mono (ℱ.mono (icDense_subset_Iic t hs))).norm
  exact measurableSet_Iic.preimage hsm.measurable

/-- Truncated hitting time $\tau_{T, R}(\omega) = T \wedge \inf \{t \ge 0 : \|X_t(\omega)\| \ge R\}$
for a continuous normed-space-valued process `X`. -/
def boundedHitStop {Ω H : Type*} [NormedAddCommGroup H] (T : ℝ≥0) (R : ℝ)
    (X : ℝ≥0 → Ω → H) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) : ℝ≥0 :=
  (min (T : ℝ≥0∞)
    (firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩)).toNNReal

/-- Pointwise evaluation formula for `boundedHitStop`. -/
theorem boundedHitStop_apply {Ω H : Type*} [NormedAddCommGroup H] (T : ℝ≥0) (R : ℝ)
    (X : ℝ≥0 → Ω → H) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    boundedHitStop T R X hcont ω =
      (min (T : ℝ≥0∞)
        (firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩)).toNNReal := by rfl

/-- `boundedHitStop T R X hcont ω ≤ T` unconditionally. -/
theorem boundedHitStop_le {Ω H : Type*} [NormedAddCommGroup H] (T : ℝ≥0) (R : ℝ)
    (X : ℝ≥0 → Ω → H) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    boundedHitStop T R X hcont ω ≤ T := by
  have hne : min (T : ℝ≥0∞) (firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  rw [boundedHitStop_apply, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
  exact min_le_left _ _

/-- Monotonicity of `boundedHitStop` in the norm threshold `R`. -/
theorem boundedHitStop_mono {Ω H : Type*} [NormedAddCommGroup H]
    (T : ℝ≥0) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (X : ℝ≥0 → Ω → H)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    boundedHitStop T R₁ X hcont ω ≤ boundedHitStop T R₂ X hcont ω := by
  have h1 : firstHittingTime {x : H | R₁ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩ ≤
      firstHittingTime {x : H | R₂ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩ := by
    by_cases htop :
        firstHittingTime {x : H | R₂ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩ = ⊤
    · simp [htop]
    · set τ₂ := (firstHittingTime {x : H | R₂ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩).toNNReal
      have hτ₂_eq : (τ₂ : ℝ≥0∞) =
          firstHittingTime {x : H | R₂ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩ :=
        ENNReal.coe_toNNReal htop
      rw [← hτ₂_eq]
      refine (firstHittingTime_le_iff
        (isClosed_le continuous_const continuous_norm) ⟨fun s ↦ X s ω, hcont ω⟩ τ₂).mpr ?_
      obtain ⟨s, hst, hs⟩ := (firstHittingTime_le_iff
        (isClosed_le continuous_const continuous_norm)
        ⟨fun s ↦ X s ω, hcont ω⟩ τ₂).mp hτ₂_eq.symm.le
      exact ⟨s, hst, hR.trans hs⟩
  have hne₁ : min (T : ℝ≥0∞)
      (firstHittingTime {x : H | R₁ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hne₂ : min (T : ℝ≥0∞)
      (firstHittingTime {x : H | R₂ ≤ ‖x‖} ⟨fun s ↦ X s ω, hcont ω⟩) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  rw [boundedHitStop_apply, boundedHitStop_apply, ← ENNReal.coe_le_coe,
    ENNReal.coe_toNNReal hne₁, ENNReal.coe_toNNReal hne₂]
  exact min_le_min le_rfl h1

/-- `boundedHitStop` is an `ℱ`-stopping time up to horizon `T`. -/
theorem boundedHitStop_measurableSet {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (T : ℝ≥0) (R : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    MeasurableSet[ℱ t] {ω | boundedHitStop T R X hX_cont ω ≤ t} := by
  by_cases hteq : t = T
  · have huniv : {ω | boundedHitStop T R X hX_cont ω ≤ t} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (boundedHitStop_le T R X hX_cont ω).trans_eq hteq.symm
    rw [huniv]; exact MeasurableSet.univ
  · have ht_lt : t < T := lt_of_le_of_ne ht hteq
    have heq : {ω | boundedHitStop T R X hX_cont ω ≤ t} =
        {ω | R ≤ sSup ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t)} := by
      ext ω
      simp only [boundedHitStop_apply, mem_ofPred_eq]
      have hne_top : min (T : ℝ≥0∞)
          (firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun s ↦ X s ω, hX_cont ω⟩) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne_top, min_le_iff]
      have hnotT : ¬ (T : ℝ≥0∞) ≤ (t : ℝ≥0∞) := not_le_of_gt (ENNReal.coe_lt_coe.mpr ht_lt)
      simp only [hnotT, false_or]
      have hclosed : IsClosed {x : H | R ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
      rw [firstHittingTime_le_iff hclosed]
      constructor
      · rintro ⟨s, hs, hRs⟩
        have hcomp : IsCompact (Iic t) := by simpa only [← Icc_bot] using isCompact_Icc
        exact hRs.trans (le_csSup (hcomp.image (hX_cont ω).norm).bddAbove ⟨s, hs, rfl⟩)
      · intro hRs
        have hcomp : IsCompact ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t) := by
          have hc : IsCompact (Iic t) := by simpa only [← Icc_bot] using isCompact_Icc
          exact hc.image (hX_cont ω).norm
        have hne : ((fun s : ℝ≥0 ↦ ‖X s ω‖) '' Iic t).Nonempty := ⟨‖X 0 ω‖, 0, by simp, rfl⟩
        obtain ⟨s, hs, hs_eq⟩ := hcomp.sSup_mem hne
        refine ⟨s, hs, ?_⟩
        change R ≤ ‖X s ω‖
        exact hRs.trans_eq hs_eq.symm
    rw [heq]
    exact measurableSet_Ici.preimage (measurable_sSup_Iic hX_adapt hX_cont t)

/-- Product measurability of `{ (s, ω) ∈ [0, u] × Ω : s ≤ τ ω }` with respect to `ℬ([0, u]) ⊗ ℱ u`
for any bounded stopping time `τ ≤ T`. -/
theorem measurableSet_le_stopping_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T u : ℝ≥0} (hu : u ≤ T) {τ : Ω → ℝ≥0}
    (hτ_meas : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u))
      {p : Iic u × Ω | (p.1 : ℝ≥0) ≤ τ p.2} := by
  have hcomp : {p : Iic u × Ω | (p.1 : ℝ≥0) ≤ τ p.2} =
      ({p : Iic u × Ω | τ p.2 < (p.1 : ℝ≥0)})ᶜ := by
    ext p; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
  rw [hcomp]
  refine MeasurableSet.compl ?_
  have hunion : {p : Iic u × Ω | τ p.2 < (p.1 : ℝ≥0)} =
      ⋃ (q : ℚ), ⋃ (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ).toNNReal ≤ u),
        {p : Iic u × Ω | (q : ℝ).toNNReal < (p.1 : ℝ≥0) ∧ τ p.2 ≤ (q : ℝ).toNNReal} := by
    ext ⟨⟨s, hs⟩, ω⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
      have hq0 : 0 ≤ (q : ℝ) := (τ ω).coe_nonneg.trans h1.le
      refine ⟨q, ⟨hq0, (Real.toNNReal_le_iff_le_coe.mpr h2.le).trans hs⟩, ?_, ?_⟩
      · exact (Real.toNNReal_lt_iff_lt_coe hq0).mpr h2
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact h1.le
    · rintro ⟨q, _, hqs, hτq⟩
      exact hτq.trans_lt hqs
  rw [hunion]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun ⟨_, hqu⟩ ↦ ?_
  have hfst : @Measurable (Iic u × Ω) ℝ≥0 (Subtype.instMeasurableSpace.prod (ℱ u)) _
      (fun p ↦ (p.1 : ℝ≥0)) :=
    measurable_subtype_coe.comp (@measurable_fst (Iic u) Ω Subtype.instMeasurableSpace (ℱ u))
  have h1 : @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u))
      {p : Iic u × Ω | (q : ℝ).toNNReal < (p.1 : ℝ≥0)} :=
    (measurableSet_Ioi (a := (q : ℝ).toNNReal)).preimage hfst
  have h2 : @MeasurableSet (Iic u × Ω) (Subtype.instMeasurableSpace.prod (ℱ u))
      {p : Iic u × Ω | τ p.2 ≤ (q : ℝ).toNNReal} :=
    (@measurable_snd (Iic u) Ω Subtype.instMeasurableSpace (ℱ u))
      (ℱ.mono hqu _ (hτ_meas _ (hqu.trans hu)))
  exact h1.inter h2

/-- Pointwise norm bound `‖X t ω‖ ≤ R` on `[0, boundedHitStop T R X hcont ω]` whenever
`‖X 0 ω‖ ≤ R`. -/
theorem norm_le_of_le_boundedHitStop {Ω H : Type*} [NormedAddCommGroup H]
    (T : ℝ≥0) (R : ℝ) (X : ℝ≥0 → Ω → H) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    {ω : Ω} (h0 : ‖X 0 ω‖ ≤ R) {t : ℝ≥0} (ht : t ≤ boundedHitStop T R X hcont ω) :
    ‖X t ω‖ ≤ R := by
  by_cases h0t : t = 0
  · subst h0t; exact h0
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr h0t
    have hlt_all : ∀ s < t, ‖X s ω‖ < R := fun s hst ↦ by
      have hst_e : (s : ℝ≥0∞) < (boundedHitStop T R X hcont ω : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (hst.trans_le ht)
      have hmin_le : (boundedHitStop T R X hcont ω : ℝ≥0∞) ≤
          firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun u ↦ X u ω, hcont ω⟩ := by
        rw [boundedHitStop_apply, ENNReal.coe_toNNReal
          (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
        exact min_le_right _ _
      have hnot := not_mem_of_lt_firstHittingTime (hst_e.trans_le hmin_le)
      exact lt_of_not_ge fun hge ↦ hnot hge
    let s : ℕ → ℝ≥0 := fun n ↦ ((t : ℝ) - (t : ℝ) / ((n : ℝ) + 2)).toNNReal
    have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by
      have ht_coe : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
      exact (Real.toNNReal_lt_iff_lt_coe
        (sub_nonneg.mpr (div_le_self ht_coe.le (by linarith)))).mpr
        (sub_lt_self _ (by positivity))
    have h0_lim : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hs_lim : Tendsto s atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      simpa only [sub_zero] using Tendsto.congr'
        (Eventually.of_forall fun n ↦ by
          have hnn : 0 ≤ (t : ℝ) - (t : ℝ) / ((n : ℝ) + 2) :=
            sub_nonneg.mpr (div_le_self t.coe_nonneg (by linarith))
          exact (Real.coe_toNNReal _ hnn).symm)
        (tendsto_const_nhds.sub h0_lim)
    exact le_of_tendsto (((hcont ω).norm.tendsto t).comp hs_lim)
      (Eventually.of_forall fun n ↦ (hlt_all (s n) (hs_lt n)).le)

/-- `boundedHitStop T R X hcont ω = T` whenever `‖X t ω‖ < R` for all `t ≤ T`. -/
theorem boundedHitStop_eq_of_forall_lt {Ω H : Type*} [NormedAddCommGroup H]
    (T : ℝ≥0) (R : ℝ) (X : ℝ≥0 → Ω → H) (hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    {ω : Ω} (hlt : ∀ t ≤ T, ‖X t ω‖ < R) :
    boundedHitStop T R X hcont ω = T := by
  have hge : (T : ℝ≥0∞) ≤ firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun u ↦ X u ω, hcont ω⟩ := by
    by_contra hlt_hit
    have hle : firstHittingTime {x : H | R ≤ ‖x‖} ⟨fun u ↦ X u ω, hcont ω⟩ ≤ (T : ℝ≥0∞) :=
      (not_le.mp hlt_hit).le
    obtain ⟨t, htT, hRt⟩ :=
      (firstHittingTime_le_iff (isClosed_le continuous_const continuous_norm) _ T).mp hle
    exact (hlt t htT).not_ge hRt
  rw [boundedHitStop_apply, min_eq_left hge, ENNReal.toNNReal_coe]

/-- Measurability of the exponentially weighted stopped supremum
$\sup_{s \in [0, \tau(\omega)]} e^{-L s} \|X_s(\omega)\|$ with respect to `ℱ T`. -/
theorem measurable_sSup_Iic_stopped {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → H}
    (hX_adapt : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω))
    (T : ℝ≥0) {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_meas : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) (L : ℝ) :
    Measurable[ℱ T]
      (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic (τ ω))) := by
  have himg_eq : ∀ ω,
      ((fun s : ℝ≥0 ↦ Real.exp (-L * s) * ‖X s ω‖) '' Iic (τ ω)) =
        ((fun s : ℝ≥0 ↦ Real.exp (-L * ((min s (τ ω) : ℝ≥0) : ℝ)) *
          ‖X (min s (τ ω)) ω‖) '' Iic T) := by
    intro ω
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs.trans (hτ_le ω), by dsimp only; rw [min_eq_left (mem_Iic.mp hs)]⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨min s (τ ω), min_le_right _ _, rfl⟩
  simp_rw [himg_eq]
  have hτ_m : Measurable[ℱ T] τ := by
    refine measurable_of_Iic fun t ↦ ?_
    by_cases ht : t ≤ T
    · exact ℱ.mono ht _ (hτ_meas t ht)
    · have huniv : τ ⁻¹' Iic t = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hτ_le ω).trans (not_le.mp ht).le
      rw [huniv]; exact MeasurableSet.univ
  have hX_prog : IsStronglyProgressive ℱ X := hX_adapt.isStronglyProgressive_of_continuous hX_cont
  refine measurable_of_Iic fun r ↦ ?_
  have heq : (fun ω ↦ sSup
        ((fun s : ℝ≥0 ↦ Real.exp (-L * ((min s (τ ω) : ℝ≥0) : ℝ)) *
          ‖X (min s (τ ω)) ω‖) '' Iic T)) ⁻¹' Iic r =
      ⋂ s ∈ icDense T, {ω | Real.exp (-L * ((min s (τ ω) : ℝ≥0) : ℝ)) *
        ‖X (min s (τ ω)) ω‖ ≤ r} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    have hcont_stop : Continuous fun s : ℝ≥0 ↦
        Real.exp (-L * ((min s (τ ω) : ℝ≥0) : ℝ)) * ‖X (min s (τ ω)) ω‖ :=
      (Real.continuous_exp.comp (continuous_const.mul
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).mul
        (((hX_cont ω).comp (continuous_id.min continuous_const)).norm)
    constructor
    · intro hsup s hs
      have hcomp : IsCompact (Iic T) := by simpa only [← Icc_bot] using isCompact_Icc
      exact (le_csSup (hcomp.image hcont_stop).bddAbove
        ⟨s, icDense_subset_Iic T hs, rfl⟩).trans hsup
    · intro hd
      refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact forall_Iic_le_of_icDense_le hcont_stop T hd s hs
  rw [heq]
  refine MeasurableSet.biInter (icDense_countable T) fun s _ ↦ ?_
  have hmin_m : Measurable[ℱ T] (fun ω ↦ min s (τ ω)) := measurable_const.min hτ_m
  have hsub_m : @Measurable Ω (Iic T) (ℱ T) Subtype.instMeasurableSpace
      (fun ω ↦ ⟨min s (τ ω), (min_le_right _ _).trans (hτ_le ω)⟩) :=
    hmin_m.subtype_mk
  have hpair_m : @Measurable Ω (Iic T × Ω) (ℱ T) (Subtype.instMeasurableSpace.prod (ℱ T))
      (fun ω ↦ (⟨min s (τ ω), (min_le_right _ _).trans (hτ_le ω)⟩, ω)) :=
    hsub_m.prodMk (@measurable_id Ω (ℱ T))
  have hXs_sm : StronglyMeasurable[ℱ T] (fun ω ↦ X (min s (τ ω)) ω) :=
    (hX_prog T).comp_measurable hpair_m
  have hexp_m : Measurable[ℱ T] (fun ω ↦ Real.exp (-L * ((min s (τ ω) : ℝ≥0) : ℝ))) :=
    Real.measurable_exp.comp (measurable_const.mul (NNReal.continuous_coe.measurable.comp hmin_m))
  exact measurableSet_Iic.preimage (hexp_m.mul hXs_sm.norm.measurable)

/-- Exact power-kernel integral $\int_0^t (t - s)^{-\delta}\,\mathrm{d}s = t^{1-\delta}/(1-\delta)$
for $\delta < 1$ and $t \ge 0$. -/
theorem setIntegral_Ioo_sub_rpow {δ t : ℝ} (hδ : δ < 1) (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, (t - s) ^ (-δ) = t ^ (1 - δ) / (1 - δ) := by
  have h_gt : -1 < -δ := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-δ)) t, sub_self, sub_zero,
    integral_rpow (Or.inl h_gt), Real.zero_rpow (by linarith), sub_zero]
  ring_nf

private lemma weighted_bdg_trace_omega_le {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {p η T r C₀ : ℝ} (hp : 2 < p) (hC₀ : 0 < C₀) (h2ηr : 2 * η + r < 1)
    (htr : ∀ {u : ℝ}, 0 < u →
      Summable (fun k : ℕ ↦ Real.exp (-2 * ev k * u)) ∧
      u ^ (-2 * η) * (∑' k : ℕ, Real.exp (-2 * ev k * u)) ≤ C₀ * u ^ (-(2 * η + r)))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {g : ℝ → Ω → ℝ} {M_Φ : Ω → ℝ}
    (hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ g s ω) (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) T, g s ω ≤ M_Φ ω)
    (hΦ_bd : ∀ s ∈ Ioo (0 : ℝ) T, ∀ ω, ‖Φ s.toNNReal ω‖ ≤ g s ω)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hprod_t_int : Integrable (fun q : ℝ × Ω ↦ (t - q.1) ^ (-(2 * η + r)) * g q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 t)).prod P)) :
    let δ₁ := 2 * η + r
    ∀ᵐ ω ∂P,
      (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
            (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ≤
      (C₀ * M₀ ^ 2) ^ (p / 2) * (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1) *
        ∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p := by
  intro δ₁
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have ht0 : 0 ≤ t := ht.1.le
  have hp2 : 1 < p / 2 := by linarith
  have h1δ : 0 < 1 - δ₁ := sub_pos.mpr h2ηr
  have hker_int_t : IntegrableOn (fun s ↦ (t - s) ^ (-δ₁)) (Ioo 0 t) volume := by
    have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by linarith : -1 < -δ₁)).comp_sub_left t).symm
    rw [sub_self, sub_zero] at h1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h1).mono_set Ioo_subset_Ioc_self
  filter_upwards [hg_bd, hprod_t_int.prod_left_ae] with ω hω_bd hω_int
  have hg_lp_ω : IntegrableOn (fun s ↦ (t - s) ^ (-δ₁) * (g s ω ^ 2) ^ (p / 2))
      (Ioo 0 t) volume := by
    refine IntegrableOn.congr_fun hω_int (fun s _ ↦ ?_) measurableSet_Ioo
    congr 1
    rw [← Real.rpow_natCast (g s ω) 2, ← Real.rpow_mul (hg_nn s ω)]
    simp only [Nat.cast_ofNat]; congr 1; ring
  have hg_sq_meas : AEStronglyMeasurable (fun s ↦ g s ω ^ 2) (volume.restrict (Ioo 0 t)) :=
    ((hg_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)).pow 2
  have hjen := holder_rpow_weighted_jensen hp2 ht0
    (fun s hs ↦ Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    (fun s _ ↦ sq_nonneg (g s ω))
    ((measurable_const.sub measurable_id).pow_const (-δ₁)).aestronglyMeasurable
    hg_sq_meas hker_int_t hg_lp_ω
  have hker_val : (∫ s in Ioo 0 t, (t - s) ^ (-δ₁)) ^ (p / 2 - 1) ≤
      (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1) := by
    rw [setIntegral_Ioo_sub_rpow h2ηr ht0]
    refine Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht0 ht.2.le h1δ.le) h1δ.le)
      (by linarith)
  have hpt_trace : ∀ s ∈ Ioo 0 t,
      (t - s) ^ (-2 * η) * ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
          (Φ s.toNNReal ω (e₀ j))‖ ^ 2 ≤
      (C₀ * M₀ ^ 2) * ((t - s) ^ (-δ₁) * g s ω ^ 2) := fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hsymm_s : IsSymmetricOnBasis b e₀ (Φ s.toNNReal ω) :=
      hΦ_symm s.toNNReal ω (hs_nn.symm ▸ hs.1) (hs_nn.symm ▸ hsT.2.le)
    have htr_s := htr hts
    have htsum := tsum_norm_sq_damped_spectralSemigroupOp_le b
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (isSpectralEmbedding_iff.mp hemb).2.2.2.2
      (isSymmetricOnBasis_iff.mp hsymm_s) (lam := 0) hts.le (by simpa using htr_s.1)
    have hnorm_s : ‖Φ s.toNNReal ω‖ ^ 2 ≤ g s ω ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hΦ_bd s hsT ω) 2
    calc (t - s) ^ (-2 * η) * ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ j))‖ ^ 2
        ≤ (t - s) ^ (-2 * η) *
            (M₀ ^ 2 * ‖Φ s.toNNReal ω‖ ^ 2 * ∑' k, Real.exp (-2 * ev k * (t - s))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hts.le _)
          simpa using htsum.2
      _ ≤ (t - s) ^ (-2 * η) *
            (M₀ ^ 2 * g s ω ^ 2 * ∑' k, Real.exp (-2 * ev k * (t - s))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm_s (sq_nonneg M₀))
            (tsum_nonneg fun _ ↦ Real.exp_nonneg _)) (Real.rpow_nonneg hts.le _)
      _ = M₀ ^ 2 * g s ω ^ 2 *
            ((t - s) ^ (-2 * η) * ∑' k, Real.exp (-2 * ev k * (t - s))) := by ring
      _ ≤ M₀ ^ 2 * g s ω ^ 2 * (C₀ * (t - s) ^ (-δ₁)) :=
          mul_le_mul_of_nonneg_left htr_s.2 (mul_nonneg (sq_nonneg M₀) (sq_nonneg _))
      _ = (C₀ * M₀ ^ 2) * ((t - s) ^ (-δ₁) * g s ω ^ 2) := by ring
  have hint_rhs : IntegrableOn (fun s ↦ (C₀ * M₀ ^ 2) * ((t - s) ^ (-δ₁) * g s ω ^ 2))
      (Ioo 0 t) volume := by
    have hdom_g : IntegrableOn (fun s ↦ (C₀ * M₀ ^ 2) * ((t - s) ^ (-δ₁) * M_Φ ω ^ 2))
        (Ioo 0 t) volume :=
      (hker_int_t.mul_const (M_Φ ω ^ 2)).const_mul (C₀ * M₀ ^ 2)
    refine hdom_g.mono'
      ((Measurable.aestronglyMeasurable measurable_const).mul
        (((measurable_const.sub measurable_id).pow_const (-δ₁)).aestronglyMeasurable.mul
          hg_sq_meas))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC₀.le (sq_nonneg M₀))
      (mul_nonneg (Real.rpow_nonneg hts _) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hg_nn s ω) (hω_bd s ⟨hs.1, hs.2.trans ht.2⟩) 2)
      (Real.rpow_nonneg hts _)) (mul_nonneg hC₀.le (sq_nonneg M₀))
  have hint_lhs : IntegrableOn (fun s ↦ (t - s) ^ (-2 * η) *
      ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
          (Φ s.toNNReal ω (e₀ j))‖ ^ 2)
      (Ioo 0 t) volume := by
    have hsm_tsum : AEStronglyMeasurable (fun s ↦ ∑' j : ℕ, ‖Real.exp (-(0 : ℝ) * (t - s)) •
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
          (Φ s.toNNReal ω (e₀ j))‖ ^ 2)
        (volume.restrict (Ioo 0 t)) := by
      let S_sum : ℕ → ℝ → ℝ := fun N s ↦ ∑ j ∈ Finset.range N, ‖Real.exp (-(0 : ℝ) * (t - s)) •
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
          (Φ s.toNNReal ω (e₀ j))‖ ^ 2
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := S_sum) (fun N ↦ ?_) ?_
      · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
        have hΦj : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)]
            (fun p : Iic T.toNNReal × Ω ↦ Φ p.1.1 p.2 (e₀ j)) :=
          hΦ_prog j T.toNNReal le_rfl
        have hs_sub : @Measurable ℝ (Iic T.toNNReal) _ Subtype.instMeasurableSpace
            (fun s : ℝ ↦ ⟨min T.toNNReal s.toNNReal, min_le_left _ _⟩) :=
          (measurable_const.min continuous_real_toNNReal.measurable).subtype_mk
        have hs_map : @Measurable ℝ (Iic T.toNNReal × Ω) _
            (Subtype.instMeasurableSpace.prod (ℱ T.toNNReal))
            (fun s : ℝ ↦ (⟨min T.toNNReal s.toNNReal, min_le_left _ _⟩, ω)) :=
          hs_sub.prodMk (@measurable_const Ω ℝ (ℱ T.toNNReal) _ ω)
        have hΦs_sm : AEStronglyMeasurable (fun s : ℝ ↦ Φ s.toNNReal ω (e₀ j))
            (volume.restrict (Ioo 0 t)) := by
          refine (hΦj.comp_measurable hs_map).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsT : s.toNNReal ≤ T.toNNReal :=
            Real.toNNReal_le_toNNReal (hs.2.le.trans ht.2.le)
          simp [min_eq_right hsT]
        have hsg_sm : AEStronglyMeasurable (fun s : ℝ ↦
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ j)))
            (volume.restrict (Ioo 0 t)) :=
          (continuous_spectralSemigroupOp_joint b ev
            (isSpectralEmbedding_iff.mp hemb).1.nonneg_at).comp_aestronglyMeasurable
            ((measurable_const.sub measurable_id).aestronglyMeasurable.prodMk hΦs_sm)
        have hexp_sm : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-(0 : ℝ) * (t - s)))
            (volume.restrict (Ioo 0 t)) :=
          (Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub measurable_id))).aestronglyMeasurable
        exact (hexp_sm.smul hsg_sm).norm.pow 2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
        have hsymm_s : IsSymmetricOnBasis b e₀ (Φ s.toNNReal ω) :=
          hΦ_symm s.toNNReal ω (hs_nn.symm ▸ hs.1) (hs_nn.symm ▸ hsT.2.le)
        exact (tsum_norm_sq_damped_spectralSemigroupOp_le b
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (isSpectralEmbedding_iff.mp hemb).2.2.2.2
          (isSymmetricOnBasis_iff.mp hsymm_s) (lam := 0) hts.le
          (by simpa using (htr hts).1)).1.hasSum.tendsto_sum_nat
    refine hint_rhs.mono'
      (((measurable_const.sub measurable_id).pow_const (-2 * η)).aestronglyMeasurable.mul hsm_tsum)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      (tsum_nonneg fun _ ↦ sq_nonneg _))]
    exact hpt_trace s hs
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hpt_trace
  rw [integral_const_mul] at hmono
  have hlhs_nn : 0 ≤ ∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
      ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
        b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
          (Φ s.toNNReal ω (e₀ j))‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hrhs_nn : 0 ≤ ∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
  have hpow_m := Real.rpow_le_rpow hlhs_nn hmono (by linarith : 0 ≤ p / 2)
  rw [Real.mul_rpow (mul_nonneg hC₀.le (sq_nonneg M₀)) hrhs_nn] at hpow_m
  have hjen_congr : (∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * (g s ω ^ 2) ^ (p / 2)) =
      ∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    congr 1; rw [← Real.rpow_natCast (g s ω) 2, ← Real.rpow_mul (hg_nn s ω)]
    simp only [Nat.cast_ofNat]; congr 1; ring
  rw [hjen_congr] at hjen
  have hS_nn : 0 ≤ ∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg (hg_nn s ω) _)
  have hCM_nn : 0 ≤ (C₀ * M₀ ^ 2) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
  exact hpow_m.trans <| (mul_le_mul_of_nonneg_left hjen hCM_nn).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hker_val hS_nn) hCM_nn).trans_eq
      (mul_assoc _ _ _).symm

/-- Exponentially weighted space-time $L^p$ estimate for a singular mild stochastic convolution
`Z` driven by `Φ` with pointwise norm dominated by `g ≤ M_Φ`. -/
theorem weighted_bdg_trace_rpow_integral_le {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {p η T L C_bdg r C₀ K_L : ℝ} (hp : 2 < p)
    (hT : 0 < T) (hL : 0 ≤ L) (hC_bdg : 0 < C_bdg)
    (hC₀ : 0 < C₀) (h2ηr : 2 * η + r < 1)
    (htr : ∀ {u : ℝ}, 0 < u →
      Summable (fun k : ℕ ↦ Real.exp (-2 * ev k * u)) ∧
      u ^ (-2 * η) * (∑' k : ℕ, Real.exp (-2 * ev k * u)) ≤ C₀ * u ^ (-(2 * η + r)))
    (hKer : ∀ s ∈ Ioo (0 : ℝ) T,
      ∫ t in Ioo s T, (t - s) ^ (-(2 * η + r)) * Real.exp (-p * L * (t - s)) ≤ K_L)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {Φ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Z : ℝ≥0 → Ω → H} {g : ℝ → Ω → ℝ} {M_Φ : Ω → ℝ}
    (hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ s ω))
    (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ g s ω) (volume.restrict (Ioo 0 T)))
    (hg_meas : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1 q.2)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hM_int : Integrable (fun ω ↦ M_Φ ω ^ p) P)
    (hg_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) T, g s ω ≤ M_Φ ω)
    (hΦ_bd : ∀ s ∈ Ioo (0 : ℝ) T, ∀ ω, ‖Φ s.toNNReal ω‖ ≤ g s ω)
    (hZ_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hZ_bdg : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
            (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
      ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
        ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
          ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
            b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
              (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P) :
    let δ₁ := 2 * η + r
    let C_Z := C_bdg * (C₀ * M₀ ^ 2) ^ (p / 2) * (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1)
    Integrable (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * g q.1 q.2) ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) ∧
    ∫ ω, (∫ t in Ioo 0 T, (Real.exp (-L * t) * ‖Z t.toNNReal ω‖) ^ p) ∂P ≤
      C_Z * K_L * ∫ ω, (∫ s in Ioo 0 T, (Real.exp (-L * s) * g s ω) ^ p) ∂P := by
  intro δ₁ C_Z
  have hp0 : 0 < p := zero_lt_two.trans hp
  have h1δ : 0 < 1 - δ₁ := sub_pos.mpr h2ηr
  have hCZ_nn : 0 ≤ C_Z := by
    dsimp [C_Z]
    exact mul_nonneg (mul_nonneg hC_bdg.le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)
  have hg_unw_prod_int : Integrable (fun q : ℝ × Ω ↦ g q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1 q.2 ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) :=
      (hg_meas.aemeasurable.pow_const p).aestronglyMeasurable
    have hdom : Integrable (fun q : ℝ × Ω ↦ (1 : ℝ) * M_Φ q.2 ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) :=
      (integrable_const (1 : ℝ)).mul_prod hM_int
    refine hdom.mono' hsm ?_
    have hIoo_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hbd_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P),
        ∀ s ∈ Ioo (0 : ℝ) T, g s q.2 ≤ M_Φ q.2 :=
      Measure.quasiMeasurePreserving_snd.ae hg_bd
    filter_upwards [hIoo_ae, hbd_ae] with q hq1 hqbd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn q.1 q.2) _), one_mul]
    exact Real.rpow_le_rpow (hg_nn q.1 q.2) (hqbd q.1 hq1) hp0.le
  have hg_prod_int : Integrable (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * g q.1 q.2) ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * g q.1 q.2) ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) := by
      have hexp_m : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Real.exp (-L * q.1))
          ((volume.restrict (Ioo 0 T)).prod P) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable
      exact ((hexp_m.mul hg_meas).aemeasurable.pow_const p).aestronglyMeasurable
    refine hg_unw_prod_int.mono' hsm ?_
    have hIoo_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hIoo_ae] with q hq1
    have hgnn := hg_nn q.1 q.2
    have hexp1 : Real.exp (-L * q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hq1.1])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) hgnn) _)]
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) hgnn)
      (mul_le_of_le_one_left hgnn hexp1) hp0.le
  refine ⟨hg_prod_int, ?_⟩
  have hZ_exp_prod_int : Integrable
      (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * ‖Z q.1.toNNReal q.2‖) ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) := by
    have hsm : AEStronglyMeasurable
        (fun q : ℝ × Ω ↦ (Real.exp (-L * q.1) * ‖Z q.1.toNNReal q.2‖) ^ p)
        ((volume.restrict (Ioo 0 T)).prod P) := by
      have hZ_norm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖Z q.1.toNNReal q.2‖)
          ((volume.restrict (Ioo 0 T)).prod P) := by
        have h1 := (hZ_prod_int.aestronglyMeasurable.aemeasurable.pow_const
          (1 / p)).aestronglyMeasurable
        refine h1.congr (Eventually.of_forall fun q ↦ ?_)
        dsimp only
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hexp_m : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Real.exp (-L * q.1))
          ((volume.restrict (Ioo 0 T)).prod P) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable
      exact ((hexp_m.mul hZ_norm).aemeasurable.pow_const p).aestronglyMeasurable
    refine hZ_prod_int.mono' hsm ?_
    have hIoo_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 T)).prod P), q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hIoo_ae] with q hq1
    have hexp1 : Real.exp (-L * q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hq1.1])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) _)]
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hexp1) hp0.le
  have hLHS_swap :
      ∫ ω, (∫ t in Ioo 0 T, (Real.exp (-L * t) * ‖Z t.toNNReal ω‖) ^ p) ∂P =
        ∫ t in Ioo 0 T, Real.exp (-p * L * t) * ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P := by
    rw [← integral_prod_symm _ hZ_exp_prod_int, integral_prod _ hZ_exp_prod_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul]
    congr 2; ring
  have hLHS_int : IntegrableOn
      (fun t ↦ Real.exp (-p * L * t) * ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P) (Ioo 0 T) volume := by
    refine IntegrableOn.congr_fun hZ_exp_prod_int.integral_prod_left (fun t _ ↦ ?_)
      measurableSet_Ioo
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul]
    congr 2; ring
  rw [hLHS_swap]
  let G : ℝ → ℝ := fun s ↦ ∫ ω, (Real.exp (-L * s) * g s ω) ^ p ∂P
  have hG_int : IntegrableOn G (Ioo 0 T) volume := hg_prod_int.integral_prod_left
  have hG_nn : ∀ s, 0 ≤ G s := fun s ↦
    integral_nonneg fun ω ↦ Real.rpow_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nn s ω)) _
  have hG_ae_bd : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), G s ≤ ∫ ω, M_Φ ω ^ p ∂P := by
    filter_upwards [hg_prod_int.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with s hs_int hs
    refine integral_mono_ae hs_int hM_int ?_
    filter_upwards [hg_bd] with ω hbd
    have hgnn := hg_nn s ω
    have hexp1 : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_nonneg _) hgnn)
      ((mul_le_of_le_one_left hgnn hexp1).trans (hbd s hs)) hp0.le
  have hslice_le : ∀ t ∈ Ioo (0 : ℝ) T,
      Real.exp (-p * L * t) * ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P ≤
        C_Z * ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hker_int_t : IntegrableOn (fun s ↦ (t - s) ^ (-δ₁)) (Ioo 0 t) volume := by
      have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (by linarith : -1 < -δ₁)).comp_sub_left t).symm
      rw [sub_self, sub_zero] at h1
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h1).mono_set
        Ioo_subset_Ioc_self
    have hprod_t_int : Integrable (fun q : ℝ × Ω ↦ (t - q.1) ^ (-δ₁) * (g q.1 q.2) ^ p)
        ((volume.restrict (Ioo 0 t)).prod P) := by
      have hsm_k : AEStronglyMeasurable (fun q : ℝ × Ω ↦ (t - q.1) ^ (-δ₁))
          ((volume.restrict (Ioo 0 t)).prod P) :=
        ((measurable_const.sub measurable_fst).pow_const (-δ₁)).aestronglyMeasurable
      have hg_m_t : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g q.1 q.2)
          ((volume.restrict (Ioo 0 t)).prod P) :=
        hg_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono
          (Ioo_subset_Ioo_right ht.2.le) le_rfl) le_rfl)
      have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ (t - q.1) ^ (-δ₁) * (g q.1 q.2) ^ p)
          ((volume.restrict (Ioo 0 t)).prod P) :=
        hsm_k.mul ((hg_m_t.aemeasurable.pow_const p).aestronglyMeasurable)
      have hdom : Integrable (fun q : ℝ × Ω ↦ (t - q.1) ^ (-δ₁) * M_Φ q.2 ^ p)
          ((volume.restrict (Ioo 0 t)).prod P) := hker_int_t.mul_prod hM_int
      refine hdom.mono' hsm ?_
      have hIoo_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 t)).prod P), q.1 ∈ Ioo 0 t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have hbd_ae : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 t)).prod P),
          ∀ s ∈ Ioo (0 : ℝ) T, g s q.2 ≤ M_Φ q.2 :=
        Measure.quasiMeasurePreserving_snd.ae hg_bd
      filter_upwards [hIoo_ae, hbd_ae] with q hq1 hqbd
      have hts : 0 ≤ t - q.1 := sub_nonneg.mpr hq1.2.le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hts _)
        (Real.rpow_nonneg (hg_nn q.1 q.2) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hg_nn q.1 q.2) (hqbd q.1 ⟨hq1.1, hq1.2.trans ht.2⟩) hp0.le)
        (Real.rpow_nonneg hts _)
    have hω_bd_ae := weighted_bdg_trace_omega_le hemb hp hC₀ h2ηr htr
      hΦ_prog hΦ_symm hg_nn hg_s_meas hg_bd hΦ_bd ht hprod_t_int
    have hrhs_int_ω : Integrable (fun ω ↦
        (C₀ * M₀ ^ 2) ^ (p / 2) * (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1) *
          ∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p) P :=
      hprod_t_int.integral_prod_right.const_mul _
    have hlhs_int_ω := (hZ_bdg t ⟨ht0, ht.2.le⟩).1
    have hbdg_t := (hZ_bdg t ⟨ht0, ht.2.le⟩).2
    have hprod_t_exp_int : Integrable (fun q : ℝ × Ω ↦
        Real.exp (-p * L * t) * ((t - q.1) ^ (-δ₁) * (g q.1 q.2) ^ p))
        ((volume.restrict (Ioo 0 t)).prod P) :=
      hprod_t_int.const_mul _
    have hswap_t :
        (∫ ω, (∫ s in Ioo 0 t, Real.exp (-p * L * t) * ((t - s) ^ (-δ₁) * g s ω ^ p)) ∂P) =
          ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s := by
      rw [← integral_prod_symm _ hprod_t_exp_int, integral_prod _ hprod_t_exp_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [G]
      rw [← integral_const_mul (Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁))]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.mul_rpow (Real.exp_nonneg _) (hg_nn s ω), ← Real.exp_mul]
      have hexp : Real.exp (-p * L * t) = Real.exp (-p * L * (t - s)) * Real.exp (-L * s * p) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    calc Real.exp (-p * L * t) * ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P
        ≤ Real.exp (-p * L * t) * (C_bdg *
            ∫ ω, (∫ s in Ioo 0 t, (t - s) ^ (-2 * η) *
              ∑' j, ‖Real.exp (-(0 : ℝ) * (t - s)) •
                b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
                  (Φ s.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P) :=
          mul_le_mul_of_nonneg_left hbdg_t (Real.exp_nonneg _)
      _ ≤ Real.exp (-p * L * t) * (C_bdg *
            ∫ ω, (C₀ * M₀ ^ 2) ^ (p / 2) * (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1) *
              (∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p) ∂P) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (integral_mono_ae hlhs_int_ω hrhs_int_ω hω_bd_ae) hC_bdg.le) (Real.exp_nonneg _)
      _ = C_Z * ∫ ω, (∫ s in Ioo 0 t,
            Real.exp (-p * L * t) * ((t - s) ^ (-δ₁) * g s ω ^ p)) ∂P := by
          have hC_eq : Real.exp (-p * L * t) * (C_bdg *
              ∫ ω, (C₀ * M₀ ^ 2) ^ (p / 2) * (T ^ (1 - δ₁) / (1 - δ₁)) ^ (p / 2 - 1) *
                (∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p) ∂P) =
              C_Z * ∫ ω, Real.exp (-p * L * t) *
                (∫ s in Ioo 0 t, (t - s) ^ (-δ₁) * g s ω ^ p) ∂P := by
            rw [integral_const_mul ((C₀ * M₀ ^ 2) ^ (p / 2) * _),
              integral_const_mul (Real.exp (-p * L * t))]
            dsimp [C_Z]; ring
          rw [hC_eq]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          exact (integral_const_mul _ _).symm
      _ = C_Z * ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s := by
          rw [hswap_t]
  let F : ℝ × ℝ → ℝ := fun q ↦
    if q.2 < q.1 then Real.exp (-p * L * (q.1 - q.2)) * (q.1 - q.2) ^ (-δ₁) * G q.2 else 0
  let μT := volume.restrict (Ioo (0 : ℝ) T)
  have hF_int : Integrable F (μT.prod μT) := by
    have hsm_F : AEStronglyMeasurable F (μT.prod μT) := by
      have hG_m2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ G q.2) (μT.prod μT) :=
        hG_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hker_m2 : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ Real.exp (-p * L * (q.1 - q.2)) * (q.1 - q.2) ^ (-δ₁)) (μT.prod μT) :=
        ((Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd))).mul
          ((measurable_fst.sub measurable_snd).pow_const (-δ₁))).aestronglyMeasurable
      exact ((hker_m2.mul hG_m2).indicator (measurableSet_lt measurable_snd measurable_fst)).congr
        (Eventually.of_forall fun q ↦ by simp [F, Set.indicator_apply])
    have h_ker_int : Integrable (fun q : ℝ × ℝ ↦ if q.2 < q.1 then (q.1 - q.2) ^ (-δ₁) else 0)
        (μT.prod μT) := by
      have hsm_k : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ if q.2 < q.1 then (q.1 - q.2) ^ (-δ₁) else 0) (μT.prod μT) :=
        (((measurable_fst.sub measurable_snd).pow_const (-δ₁)).aestronglyMeasurable.indicator
          (measurableSet_lt measurable_snd measurable_fst)).congr
          (Eventually.of_forall fun q ↦ by simp [Set.indicator_apply])
      refine ⟨hsm_k, ?_⟩
      change ∫⁻ q : ℝ × ℝ, ‖if q.2 < q.1 then (q.1 - q.2) ^ (-δ₁) else 0‖ₑ ∂(μT.prod μT) < ⊤
      have hlin : ∫⁻ q : ℝ × ℝ, ‖if q.2 < q.1 then (q.1 - q.2) ^ (-δ₁) else 0‖ₑ ∂(μT.prod μT) ≤
          ENNReal.ofReal (T * (T ^ (1 - δ₁) / (1 - δ₁))) := by
        have hm_e : Measurable (fun q : ℝ × ℝ ↦ ‖if q.2 < q.1 then (q.1 - q.2) ^ (-δ₁) else 0‖ₑ) :=
          (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
            ((measurable_fst.sub measurable_snd).pow_const (-δ₁)) measurable_const).eNorm
        rw [lintegral_prod _ hm_e.aemeasurable]
        dsimp only
        have hslice : ∀ t ∈ Ioo (0 : ℝ) T,
            ∫⁻ s, ‖if s < t then (t - s) ^ (-δ₁) else 0‖ₑ ∂μT ≤
              ENNReal.ofReal (T ^ (1 - δ₁) / (1 - δ₁)) := fun t ht ↦ by
          have hker_t : IntegrableOn (fun s ↦ (t - s) ^ (-δ₁)) (Ioo 0 t) volume := by
            have h1 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
              (by linarith : -1 < -δ₁)).comp_sub_left t).symm
            rw [sub_self, sub_zero] at h1
            exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp h1).mono_set
              Ioo_subset_Ioc_self
          calc ∫⁻ s, ‖if s < t then (t - s) ^ (-δ₁) else 0‖ₑ ∂μT
              ≤ ∫⁻ s, (Ioo 0 t).indicator (fun s ↦ ENNReal.ofReal ((t - s) ^ (-δ₁))) s ∂μT := by
                refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
                by_cases hst : s < t
                · have hs_mem : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
                  have hnn := Real.rpow_nonneg (sub_nonneg.mpr hst.le) (-δ₁)
                  simp [hst, hs_mem, Real.eNorm_of_nonneg hnn]
                · simp [hst]
            _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-δ₁)) := by
                rw [lintegral_indicator measurableSet_Ioo]
                dsimp only [μT]
                rw [Measure.restrict_restrict measurableSet_Ioo,
                  Set.inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2.le)]
            _ = ENNReal.ofReal (∫ s in Ioo 0 t, (t - s) ^ (-δ₁)) :=
                (ofReal_integral_eq_lintegral_ofReal hker_t
                  ((ae_restrict_mem measurableSet_Ioo).mono
                    fun s hs ↦ Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)).symm
            _ = ENNReal.ofReal (t ^ (1 - δ₁) / (1 - δ₁)) := by
                rw [setIntegral_Ioo_sub_rpow h2ηr ht.1.le]
            _ ≤ ENNReal.ofReal (T ^ (1 - δ₁) / (1 - δ₁)) :=
                ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
                  (Real.rpow_le_rpow ht.1.le ht.2.le h1δ.le) h1δ.le)
        calc ∫⁻ t, ∫⁻ s, ‖if s < t then (t - s) ^ (-δ₁) else 0‖ₑ ∂μT ∂μT
            ≤ ∫⁻ _ in Ioo (0 : ℝ) T, ENNReal.ofReal (T ^ (1 - δ₁) / (1 - δ₁)) :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hslice t ht
          _ = ENNReal.ofReal (T ^ (1 - δ₁) / (1 - δ₁)) * μT univ := lintegral_const _
          _ = ENNReal.ofReal (T ^ (1 - δ₁) / (1 - δ₁)) * ENNReal.ofReal T := by
              simp [μT, Real.volume_Ioo, sub_zero]
          _ = ENNReal.ofReal (T * (T ^ (1 - δ₁) / (1 - δ₁))) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
    refine (h_ker_int.const_mul (∫ ω, M_Φ ω ^ p ∂P)).mono' hsm_F ?_
    have hIoo1 : ∀ᵐ q : ℝ × ℝ ∂(μT.prod μT), q.1 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hIoo2 : ∀ᵐ q : ℝ × ℝ ∂(μT.prod μT), q.2 ∈ Ioo 0 T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    have hG_2 : ∀ᵐ q : ℝ × ℝ ∂(μT.prod μT), G q.2 ≤ ∫ ω, M_Φ ω ^ p ∂P :=
      Measure.quasiMeasurePreserving_snd.ae hG_ae_bd
    filter_upwards [hIoo1, hIoo2, hG_2] with q _ _ hG2
    dsimp only [F]
    split_ifs with hq
    · have hexp1 : Real.exp (-p * L * (q.1 - q.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp0.le) hL) (sub_nonneg.mpr hq.le))
      have hker_nn : 0 ≤ (q.1 - q.2) ^ (-δ₁) := Real.rpow_nonneg (sub_nonneg.mpr hq.le) _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hker_nn) (hG_nn q.2))]
      calc Real.exp (-p * L * (q.1 - q.2)) * (q.1 - q.2) ^ (-δ₁) * G q.2
          ≤ 1 * (q.1 - q.2) ^ (-δ₁) * (∫ ω, M_Φ ω ^ p ∂P) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp1 hker_nn) hG2 (hG_nn q.2)
              (mul_nonneg zero_le_one hker_nn)
        _ = (∫ ω, M_Φ ω ^ p ∂P) * (q.1 - q.2) ^ (-δ₁) := by ring
    · simp [norm_zero]
  have hF_row : ∀ t ∈ Ioo (0 : ℝ) T, (∫ s, F (t, s) ∂μT) =
      ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s := fun t ht ↦ by
    have hinter : Ioo (0 : ℝ) T ∩ Ioo 0 t = Ioo 0 t :=
      Set.inter_eq_right.mpr (Ioo_subset_Ioo_right ht.2.le)
    simp only [μT]
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    by_cases hst : s < t
    · simp [F, hst, Set.indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1, hst⟩)]
    · simp [F, hst]
  have hF_col : ∀ s ∈ Ioo (0 : ℝ) T, (∫ t, F (t, s) ∂μT) =
      G s * ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)) := fun s hs ↦ by
    rw [← integral_const_mul]
    have hinter : Ioo (0 : ℝ) T ∩ Ioo s T = Ioo s T :=
      Set.inter_eq_right.mpr (Ioo_subset_Ioo_left hs.1.le)
    simp only [μT]
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    by_cases hst : s < t
    · rw [Set.indicator_of_mem (show t ∈ Ioo s T from ⟨hst, ht.2⟩)]
      simp only [F, hst, ↓reduceIte]; ring
    · rw [Set.indicator_of_notMem (show t ∉ Ioo s T from fun h ↦ hst h.1)]
      simp [F, hst]
  have hRHS_eq :
      (∫ t in Ioo 0 T, C_Z * ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s) =
        C_Z * ∫ q : ℝ × ℝ, F q ∂(μT.prod μT) := by
    rw [integral_const_mul, integral_prod _ hF_int]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hF_row t ht).symm
  have hRHS_int_t : IntegrableOn
      (fun t ↦ C_Z * ∫ s in Ioo 0 t, Real.exp (-p * L * (t - s)) * (t - s) ^ (-δ₁) * G s)
      (Ioo 0 T) volume :=
    IntegrableOn.congr_fun (hF_int.integral_prod_left.const_mul C_Z)
      (fun t ht ↦ by rw [hF_row t ht]) measurableSet_Ioo
  have hswap_F : ∫ q : ℝ × ℝ, F q ∂(μT.prod μT) =
      ∫ s in Ioo 0 T, G s * ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)) := by
    rw [integral_prod_symm _ hF_int]
    exact setIntegral_congr_fun measurableSet_Ioo hF_col
  have hF_bd : ∫ q : ℝ × ℝ, F q ∂(μT.prod μT) ≤ K_L * ∫ s in Ioo 0 T, G s := by
    rw [hswap_F, ← integral_const_mul]
    have hdom_G : IntegrableOn (fun s ↦ K_L * G s) (Ioo 0 T) volume := hG_int.const_mul K_L
    have hlhs_G : IntegrableOn
        (fun s ↦ G s * ∫ t in Ioo s T, (t - s) ^ (-δ₁) * Real.exp (-p * L * (t - s)))
        (Ioo 0 T) volume :=
      IntegrableOn.congr_fun hF_int.integral_prod_right hF_col measurableSet_Ioo
    refine setIntegral_mono_on hlhs_G hdom_G measurableSet_Ioo fun s hs ↦ ?_
    exact (mul_le_mul_of_nonneg_left (hKer s hs) (hG_nn s)).trans_eq (mul_comm _ _)
  have houter := setIntegral_mono_on hLHS_int hRHS_int_t measurableSet_Ioo hslice_le
  rw [hRHS_eq] at houter
  calc ∫ t in Ioo 0 T, Real.exp (-p * L * t) * ∫ ω, ‖Z t.toNNReal ω‖ ^ p ∂P
      ≤ C_Z * ∫ q : ℝ × ℝ, F q ∂(μT.prod μT) := houter
    _ ≤ C_Z * (K_L * ∫ s in Ioo 0 T, G s) := mul_le_mul_of_nonneg_left hF_bd hCZ_nn
    _ = C_Z * K_L * ∫ ω, (∫ s in Ioo 0 T, (Real.exp (-L * s) * g s ω) ^ p) ∂P := by
        have hG_swap : ∫ s in Ioo 0 T, G s =
            ∫ ω, (∫ s in Ioo 0 T, (Real.exp (-L * s) * g s ω) ^ p) ∂P :=
          (integral_prod _ hg_prod_int).symm.trans (integral_prod_symm _ hg_prod_int)
        rw [hG_swap, ← mul_assoc C_Z K_L]

end StoppingTimeAndTraceBounds

/-! ### 3. Non-Degenerate Infinite-Dimensional Witness -/

/-- Non-degenerate $\ell^2(\mathbb{N}, \mathbb{R})$ witness for `WeightedMildEstimate` verifying
strictly positive exponentially weighted factorization energy alongside exact stopping-time
persistence `boundedHitStop = T` on bounded paths. -/
private theorem witness_weightedMildEstimate_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      0 < (Real.exp (-1) *
        ‖factorizationOp b ev (fun _ ↦ sq_nonneg _) 1 0 (fun _ ↦ b 0) 1‖) ^ 2 ∧
      boundedHitStop (1 : ℝ≥0) 2 (fun _ (_ : Unit) ↦ b 0) (fun _ ↦ continuous_const) () = 1 := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, _⟩ := isSpectralEmbedding_dirichlet_l2
  let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
  have hev : ∀ k, 0 ≤ ev k := fun _ ↦ sq_nonneg _
  refine ⟨H, inst1, inst2, inst3, instN, b, ?_, ?_⟩
  · have hpos_norm : 0 < ‖factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1‖ := by
      have hint : IntegrableOn (fun s ↦ Real.exp (-(0 : ℝ) * (1 - s)) •
          b.spectralSemigroupOp ev hev (1 - s) (b 0)) (Ioo 0 1) volume := by
        have hc : Continuous (fun s : ℝ ↦ Real.exp (-(0 : ℝ) * (1 - s)) •
            b.spectralSemigroupOp ev hev (1 - s) (b 0)) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).smul
            ((continuous_spectralSemigroupOp_joint b ev hev).comp
              ((continuous_const.sub continuous_id).prodMk continuous_const))
        exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hinn : ⟪factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1, b 0⟫_ℝ =
          ∫ s in Ioo (0 : ℝ) 1, Real.exp (-ev 0 * (1 - s)) := by
        rw [factorizationOp_one_eq, real_inner_comm]
        change (innerSL ℝ (b 0)) (∫ s in Ioo (0 : ℝ) 1, Real.exp (-(0 : ℝ) * (1 - s)) •
          b.spectralSemigroupOp ev hev (1 - s) (b 0)) = _
        rw [← (innerSL ℝ (b 0)).integral_comp_comm hint]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, innerSL_apply_apply]
        rw [← b.repr_apply_apply, b.repr_spectralSemigroupOp ev hev (1 - s) (b 0) 0,
          b.repr_self, lp.single_apply, Pi.single_eq_same, mul_one,
          max_eq_left (sub_nonneg.mpr hs.2.le)]
      have hpos_int : 0 < ∫ s in Ioo (0 : ℝ) 1, Real.exp (-ev 0 * (1 - s)) := by
        have hc_e : Continuous (fun s : ℝ ↦ Real.exp (-ev 0 * (1 - s))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        have hint_e : IntegrableOn (fun s : ℝ ↦ Real.exp (-ev 0 * (1 - s))) (Ioo 0 1) volume :=
          hc_e.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-ev 0)) (Ioo 0 1) volume :=
          integrableOn_const (by simp)
        have hlow : 0 < ∫ _ in Ioo (0 : ℝ) 1, Real.exp (-ev 0) := by
          simp [Real.exp_pos]
        refine hlow.trans_le (setIntegral_mono_on hconst_int hint_e measurableSet_Ioo
          fun s hs ↦ Real.exp_le_exp.mpr ?_)
        nlinarith [hev 0, hs.1, hs.2]
      have hpos_inner : 0 < ⟪factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1, b 0⟫_ℝ :=
        hinn.symm ▸ hpos_int
      have hle := abs_real_inner_le_norm (factorizationOp b ev hev 1 0 (fun _ ↦ b 0) 1) (b 0)
      rw [b.orthonormal.1 0, mul_one] at hle
      exact hpos_inner.trans_le ((le_abs_self _).trans hle)
    positivity
  · exact boundedHitStop_eq_of_forall_lt 1 2 (fun _ (_ : Unit) ↦ b 0)
      (fun _ ↦ continuous_const) fun _ _ ↦ by rw [b.orthonormal.1 0]; norm_num

end PaperLib.ProbabilityTheory

end
