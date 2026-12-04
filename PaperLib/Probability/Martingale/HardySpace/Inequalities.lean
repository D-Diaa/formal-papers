module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import PaperLib.Probability.Martingale.HardySpace.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.SteinDualDoob
import PaperLib.Probability.Martingale.Transform.Basic
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Martingale Hardy Space Inequalities

Fundamental norm inequalities relating the discrete-time martingale Hardy quasinorms from
`PaperLib.Probability.Martingale.HardySpace.Basic`, building on the Burkholder-Davis-Gundy,
Stein dual Doob, convex composition, and Doob $L^2$ maximal inequalities:

1. Predictable, Garsia, and jump bounds ($0 < p \le \infty$): $H_p^S \le \mathcal{Q}_p$,
   $H_p^* \le \mathcal{P}_p$, $H_p^S, H_p^* \le \mathcal{G}_p$, $\mathcal{BD}_p \le H_p^S$,
   $\mathcal{BD}_p \le 2 H_p^*$, and predictable-jump domination of $\mathcal{P}_p$.
2. Conditional vs. optional quadratic variation: $\|S\|_2 = \|s\|_2$,
   $\|S\|_p \le (2/p)^{1/2} \|s\|_p$ ($0 < p \le 2$), and $\|s\|_p \le (p/2)^{1/2} \|S\|_p$
   ($2 \le p < \infty$).
3. Maximal vs. variation and Doob $L^p$: Lenglart's bound $\|M^*\|_p \le (1 + 8/(2-p))^{1/p}
   \|s(M)\|_p$ ($0 < p < 2$), discrete upper BDG ($1 \le p < \infty$), and Doob $L^p$ ($1 < p$).
4. Regular filtrations and examples: $R$-regularity comparisons ($H_p^S, \mathcal{Q}_p,
   \mathcal{P}_p, H_p^*$ vs. $H_p^s$) and finite examples on `Bool` illustrating sharpness.

## Main declarations

* Predictable/Garsia/jump: `eMartingaleHardySNorm_le_eMartingaleHardyQNorm`,
  `eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm`,
  `eMartingaleHardySNorm_le_eMartingaleGarsiaNorm`,
  `eMartingaleHardyMaxNorm_le_eMartingaleGarsiaNorm`,
  `eMartingaleJumpNorm_le_eMartingaleHardySNorm`,
  `eMartingaleJumpNorm_le_two_mul_eMartingaleHardyMaxNorm`,
  `eMartingaleHardyPNorm_le_add_predictableJump`, `eMartingaleHardyPNorm_le_add_const_jump`.
* Variation equivalences: `eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm`,
  `eMartingaleHardySNorm_le_eMartingaleHardysNorm_of_le_two`,
  `eMartingaleHardysNorm_le_eMartingaleHardySNorm_of_two_le`.
* Maximal, BDG, Doob: `Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_lt_two`,
  `Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm`,
  `Martingale.eMartingaleHardyMaxNorm_le_add_eMartingaleHardySNorm`,
  `Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_le_two`,
  `Martingale.eMartingaleHardyMaxNorm_le_mul_iSup_eLpNorm`.
* Regularity & examples: `StronglyAdapted.eMartingaleHardySNorm_le_of_isRegular`,
  `StronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular`,
  `StronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular`,
  `Martingale.eMartingaleHardyMaxNorm_le_of_isRegular`,
  `exists_nontrivial_martingale_hardySpace_inequalities`, `exists_biasedCoin_not_two_regular`.
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Extended pull-out identity and scalar auxiliary inequalities -/

section Helpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma lintegral_mul_extCondExp_of_measurable {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure[m0] Ω} [IsFiniteMeasure μ] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable[m] g) :
    ∫⁻ ω, X ω * g ω ∂μ = ∫⁻ ω, extCondExp m μ X ω * g ω ∂μ := by
  have hcond_m : AEMeasurable (extCondExp m μ X) μ :=
    ((measurable_extCondExp m μ X).mono hm le_rfl).aemeasurable
  have hsf : ∀ s : @SimpleFunc Ω m ℝ≥0∞,
      ∫⁻ ω, X ω * s ω ∂μ = ∫⁻ ω, extCondExp m μ X ω * s ω ∂μ := fun s ↦ by
    have hsum_fn : ∀ (F : Ω → ℝ≥0∞), AEMeasurable F μ →
        ∫⁻ ω, F ω * s ω ∂μ = ∑ y ∈ s.range, y * ∫⁻ ω in s ⁻¹' {y}, F ω ∂μ := fun F hF ↦ by
      have hdecomp : ∀ ω, F ω * s ω =
          ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun ω' ↦ F ω' * y) ω := fun ω ↦ by
        rw [Finset.sum_eq_single_of_mem (s ω) (SimpleFunc.mem_range_self s ω)]
        · simp [Set.indicator_of_mem]
        · intro y _ hy; simp [Set.indicator_of_notMem, Ne.symm hy]
      simp_rw [hdecomp]
      rw [lintegral_finsetSum' _ fun y _ ↦
        (hF.mul_const y).indicator (hm _ (@SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m s {y}))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [lintegral_indicator (hm _ (@SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m s {y}))]
      simpa only [mul_comm (F _)] using
        lintegral_const_mul'' (μ := μ.restrict (s ⁻¹' {y})) y hF.restrict
    rw [hsum_fn X hX, hsum_fn (extCondExp m μ X) hcond_m]
    exact Finset.sum_congr rfl fun y _ ↦ congrArg (y * ·)
      (setLIntegral_extCondExp hm hX (@SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m s {y})).symm
  let s : ℕ → @SimpleFunc Ω m ℝ≥0∞ := @SimpleFunc.eapprox Ω m g
  have hs_meas : ∀ n, Measurable[m0] (fun ω ↦ s n ω) := fun n ↦
    (@SimpleFunc.measurable Ω ℝ≥0∞ m _ (s n)).mono hm le_rfl
  have hs_sup := @SimpleFunc.iSup_eapprox_apply Ω m g hg
  have hs_mono := @SimpleFunc.monotone_eapprox Ω m g
  have hmono_int : ∀ (F : Ω → ℝ≥0∞) (hF : AEMeasurable F μ),
      ∫⁻ ω, F ω * g ω ∂μ = ⨆ n, ∫⁻ ω, F ω * s n ω ∂μ := fun F hF ↦
    (lintegral_congr fun ω ↦ by rw [← hs_sup ω, ENNReal.mul_iSup]).trans (by
      simpa only [iSup_apply] using lintegral_iSup' (f := fun n ω ↦ F ω * s n ω)
        (fun n ↦ hF.mul (hs_meas n).aemeasurable)
        (.of_forall fun ω _ _ hmn ↦ mul_le_mul_right (hs_mono hmn ω) _))
  rw [hmono_int X hX, hmono_int (extCondExp m μ X) hcond_m]
  exact iSup_congr fun n ↦ hsf (s n)

private lemma sub_mul_rpow_le_div_sub {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : (b - a) * b ^ (r - 1) ≤ (b ^ r - a ^ r) / r := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun x ↦ r * x ^ (r - 1)) hlt
    (fun x hx ↦
      (Real.continuousAt_rpow_const x r (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne'))
  have hba : 0 < b - a := sub_pos.mpr hlt; rw [eq_div_iff hba.ne'] at hslope
  have hpow : b ^ (r - 1) ≤ c ^ (r - 1) :=
    Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (sub_nonpos.mpr hr1)
  rw [← hslope]
  calc (b - a) * b ^ (r - 1) ≤ c ^ (r - 1) * (b - a) := by
        rw [mul_comm (b - a)]; exact mul_le_mul_of_nonneg_right hpow hba.le
    _ = r * c ^ (r - 1) * (b - a) / r := by field_simp [hr0.ne']

private lemma lintegral_min_sq_le_of_lt_two {p v : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hv : 0 ≤ v) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (4 * p * t ^ (p - 3)) *
        min (ENNReal.ofReal v ^ 2) (ENNReal.ofReal t ^ 2) ≤
      ENNReal.ofReal (8 / (2 - p) * v ^ p) := by
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  rcases eq_or_lt_of_le hv with rfl | hv_pos; · simp [Real.zero_rpow hp0.ne']
  let g : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (4 * p * t ^ (p - 3)) * min (ENNReal.ofReal v ^ 2) (ENNReal.ofReal t ^ 2)
  change ∫⁻ t in Ioi (0 : ℝ), g t ≤ _
  rw [(Ioc_union_Ioi_eq_Ioi hv_pos.le).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h1 : ∫⁻ t in Ioc (0 : ℝ) v, g t = ENNReal.ofReal (4 * v ^ p) := by
    rw [show ∫⁻ t in Ioc (0 : ℝ) v, g t = ∫⁻ t in Ioc (0 : ℝ) v,
          ENNReal.ofReal (4 * p * t ^ (p - 1)) from
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          dsimp only [g]; have ht0 : 0 < t := ht.1
          rw [min_eq_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal ht.2) 2),
            ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; have hpow : t ^ (p - 3) * t ^ 2 = t ^ (p - 1) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; norm_num; ring
          linear_combination 4 * p * hpow,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _).1
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hv_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)), show p - 1 + 1 = p by ring,
      Real.zero_rpow hp0.ne', sub_zero]
    congr 1; field_simp [hp0.ne']
  have h2 : ∫⁻ t in Ioi v, g t = ENNReal.ofReal (4 * p / (2 - p) * v ^ p) := by
    rw [show ∫⁻ t in Ioi v, g t = ∫⁻ t in Ioi v,
          ENNReal.ofReal (4 * p * v ^ 2 * t ^ (p - 3)) from
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          dsimp only [g]; have ht0 : 0 < t := hv_pos.trans (mem_Ioi.mp ht)
          rw [min_eq_left (pow_le_pow_left₀ (zero_le : 0 ≤ ENNReal.ofReal v)
            (ENNReal.ofReal_le_ofReal (mem_Ioi.mp ht).le) 2), ← ENNReal.ofReal_pow hv,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hv_pos).const_mul _)
        (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (hv_pos.trans ht).le _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 3 < -1) hv_pos]
    congr 1; have hpow : v ^ 2 * v ^ (p - 3 + 1) = v ^ p := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv_pos]; congr 1; norm_num; ring
    rw [show 4 * p * v ^ 2 * (-v ^ (p - 3 + 1) / (p - 3 + 1)) =
      4 * p / (2 - p) * (v ^ 2 * v ^ (p - 3 + 1)) by
        rw [show p - 3 + 1 = -(2 - p) by ring]; field_simp [h2p.ne'], hpow]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp [h2p.ne']; ring

private lemma sum_indicator_le_min {N : ℕ} (c : ℕ → ℝ≥0∞) (y : ℝ≥0∞) :
    (∑ k ∈ Finset.range N, if ∑ j ∈ Finset.range (k + 1), c j ≤ y then c k else 0) ≤
      min (∑ k ∈ Finset.range N, c k) y := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; split_ifs with hle
    · rw [min_eq_left hle]; gcongr with k _; split_ifs <;> simp
    · have hy_lt : y < (∑ j ∈ Finset.range m, c j) + c m := by
        simpa only [Finset.sum_range_succ] using lt_of_not_ge hle
      rw [min_eq_right hy_lt.le, add_zero]; exact ih.trans (min_le_right _ _)

private lemma lintegral_iSup_rpow_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ≥0∞} {U : Ω → ℝ≥0∞} (hu_meas : ∀ n, Measurable (u n))
    (hu_mono : ∀ ω, Monotone (fun n ↦ u n ω)) (hU : ∀ ω, U ω = ⨆ n, u n ω)
    {p : ℝ} (hp0 : 0 < p) : ∫⁻ ω, U ω ^ p ∂μ = ⨆ N : ℕ, ∫⁻ ω, u N ω ^ p ∂μ := by
  rw [show (fun ω ↦ U ω ^ p) = fun ω ↦ ⨆ N : ℕ, u N ω ^ p from funext fun ω ↦ by
    rw [hU ω, ENNReal.iSup_rpow_of_nonneg hp0.le]]
  exact lintegral_iSup (fun N ↦ (hu_meas N).pow_const p)
    fun _ _ hmn ω ↦ ENNReal.rpow_le_rpow (hu_mono ω hmn) hp0.le

private lemma martingale_sub_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) :
    Martingale (fun n ω ↦ M n ω - M 0 ω) ℱ μ :=
  hM.sub ⟨fun n ↦ (hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)), fun s _ _ ↦
    (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩

private lemma stronglyMeasurable_partialSups_fn {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {g : ℕ → Ω → ℝ} (hg : ∀ n, StronglyMeasurable[ℱ n] (g n)) (N : ℕ) :
    StronglyMeasurable[ℱ N] (partialSups g N) := by
  let _ : MeasurableSpace Ω := ℱ N; rw [partialSups_apply]
  exact Finset.sup'_induction _ _ (fun _ h1 _ h2 ↦ h1.sup h2)
    fun k hk ↦ (hg k).mono (ℱ.mono (Finset.mem_Iic.mp hk))

private lemma finset_sum_iSup_of_monotone {N : ℕ} (a : ℕ → ℕ → ℝ≥0∞)
    (ha : ∀ k < N, Monotone (a k)) :
    ∑ k ∈ Finset.range N, ⨆ M, a k M = ⨆ M, ∑ k ∈ Finset.range N, a k M := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih fun k hk ↦ ha k (hk.trans (Nat.lt_succ_self m))]
    simp_rw [Finset.sum_range_succ]
    refine le_antisymm ?_ (iSup_le fun M ↦ add_le_add
      (le_iSup (fun j ↦ ∑ k ∈ Finset.range m, a k j) M) (le_iSup (a m) M))
    rw [ENNReal.iSup_add]; refine iSup_le fun M₁ ↦ ?_; rw [ENNReal.add_iSup]
    refine iSup_le fun M₂ ↦ le_iSup_of_le (max M₁ M₂) (add_le_add ?_
      (ha m (Nat.lt_succ_self m) (le_max_right _ _)))
    exact Finset.sum_le_sum fun k hk ↦ ha k ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self m))
      (le_max_left _ _)

private lemma memLp_partialSups_abs_of_qv {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M)
    (hM0 : M 0 =ᵐ[μ] 0) (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hqv_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ) :
    MemLp (partialSups (fun k ω ↦ |M k ω|) N) (ENNReal.ofReal p) μ := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hM'_sm : StronglyMeasurable (partialSups (fun k ω' ↦ |M k ω'|) N) :=
    (stronglyMeasurable_partialSups_fn
      (fun k ↦ continuous_abs.comp_stronglyMeasurable (hM k)) N).mono (ℱ.le N)
  have hV_Lp : MemLp (fun ω ↦ Real.sqrt (quadraticVariation M N ω)) (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff (Real.continuous_sqrt.comp_stronglyMeasurable
      ((hM.quadraticVariation N).mono (ℱ.le N))).aestronglyMeasurable
      hp_ne0 ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    exact hqv_int.congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (quadraticVariation_nonneg M N ω), one_div_mul_eq_div])
  refine (hV_Lp.const_mul (N : ℝ)).mono' hM'_sm.aestronglyMeasurable (hM0.mono fun ω hω0 ↦ ?_)
  simp only [Pi.zero_apply] at hω0
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans
    (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)), Pi.partialSups_apply]
  refine partialSups_le _ _ _ fun n hn ↦ ?_
  have hs := Finset.sum_range_sub (fun k ↦ M k ω) n; rw [hω0, sub_zero] at hs; rw [← hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ Real.sqrt (quadraticVariation M N ω)) fun k hk ↦ ?_).trans
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.sqrt_nonneg _)))
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.norm_eq_abs, quadraticVariation_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖M (j + 1) ω - M j ω‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hn)))

end Helpers

/-! ### 2. Predictable, Garsia, and jump norm comparisons ($0 < p \le \infty$) -/

section PredictableGarsiaJump

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-- For every adapted process and every $0 < p \le \infty$, $\|S(f)\|_p \le \|f\|_{\mathcal{Q}_p}$.
-/
theorem eMartingaleHardySNorm_le_eMartingaleHardyQNorm (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleHardySNorm f p μ ≤ eMartingaleHardyQNorm f ℱ μ p := by
  rw [eMartingaleHardyQNorm_def]; refine le_iInf₂ fun ϱ hϱ ↦ ?_; rw [eMartingaleHardySNorm_def]
  exact eLpNorm_mono_eNorm_ae hf.aestronglyMeasurable_martingaleQuadVar
    (hϱ.martingaleQuadVar_ae_le.mono fun _ hω ↦ by rwa [eNorm_eq_self, eNorm_eq_self])

/-- For every adapted process with $f_0 = 0$ a.e. and every $0 < p \le \infty$,
$\|f^*\|_p \le \|f\|_{\mathcal{P}_p}$. -/
theorem eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm (hf : StronglyAdapted ℱ f)
    (h0 : f 0 =ᵐ[μ] 0) (p : ℝ≥0∞) :
    eMartingaleHardyMaxNorm f p μ ≤ eMartingaleHardyPNorm f ℱ μ p := by
  rw [eMartingaleHardyPNorm_def]; refine le_iInf₂ fun ϱ hϱ ↦ ?_; rw [eMartingaleHardyMaxNorm_def]
  exact eLpNorm_mono_eNorm_ae hf.aestronglyMeasurable_martingaleMaximal
    ((hϱ.martingaleMaximal_ae_le h0).mono fun _ hω ↦ by rwa [eNorm_eq_self, eNorm_eq_self])

/-- For every adapted process and every $0 < p \le \infty$, $\|S(f)\|_p \le \|f\|_{\mathcal{G}_p}$.
-/
theorem eMartingaleHardySNorm_le_eMartingaleGarsiaNorm (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleHardySNorm f p μ ≤ eMartingaleGarsiaNorm f p μ := by
  rw [eMartingaleHardySNorm_def, eMartingaleGarsiaNorm_def]
  exact eLpNorm_mono_eNorm hf.aestronglyMeasurable_martingaleQuadVar fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]; exact martingaleQuadVar_le_martingaleTotalVar f ω

/-- For every adapted process with $f_0 = 0$ a.e. and every $0 < p \le \infty$,
$\|f^*\|_p \le \|f\|_{\mathcal{G}_p}$. -/
theorem eMartingaleHardyMaxNorm_le_eMartingaleGarsiaNorm (hf : StronglyAdapted ℱ f)
    (h0 : f 0 =ᵐ[μ] 0) (p : ℝ≥0∞) :
    eMartingaleHardyMaxNorm f p μ ≤ eMartingaleGarsiaNorm f p μ := by
  rw [eMartingaleHardyMaxNorm_def, eMartingaleGarsiaNorm_def]
  refine eLpNorm_mono_eNorm_ae hf.aestronglyMeasurable_martingaleMaximal (h0.mono fun ω hω0 ↦ ?_)
  simp only [Pi.zero_apply] at hω0; rw [eNorm_eq_self, eNorm_eq_self]; refine iSup_le fun n ↦ ?_
  have hs := sum_range_martingaleDiff f n ω; rw [hω0, sub_zero] at hs; rw [← hs]
  refine (eNorm_sum_le _ _).trans ?_; rw [martingaleTotalVar_def, ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun m ↦ ∑ k ∈ Finset.range m, ‖MeasureTheory.martingaleDiff f k ω‖ₑ) (n + 1)

/-- For every adapted process and every $0 < p \le \infty$, $\|d^*(f)\|_p \le \|S(f)\|_p$. -/
theorem eMartingaleJumpNorm_le_eMartingaleHardySNorm (hf : StronglyAdapted ℱ f) (p : ℝ≥0∞) :
    eMartingaleJumpNorm f p μ ≤ eMartingaleHardySNorm f p μ := by
  rw [eMartingaleJumpNorm_def, eMartingaleHardySNorm_def]
  exact eLpNorm_mono_eNorm hf.aestronglyMeasurable_martingaleMaxJump fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]; exact martingaleMaxJump_le_martingaleQuadVar f ω

/-- For every adapted process and every $0 < p \le \infty$, $\|d^*(f)\|_p \le 2 \|f^*\|_p$. -/
theorem eMartingaleJumpNorm_le_two_mul_eMartingaleHardyMaxNorm (hf : StronglyAdapted ℱ f)
    (p : ℝ≥0∞) : eMartingaleJumpNorm f p μ ≤ 2 * eMartingaleHardyMaxNorm f p μ := by
  rw [eMartingaleJumpNorm_def, eMartingaleHardyMaxNorm_def,
    ← eLpNorm_const_mul_ennreal (c := (2 : ℝ≥0∞)) hf.aestronglyMeasurable_martingaleMaximal]
  exact eLpNorm_mono_eNorm hf.aestronglyMeasurable_martingaleMaxJump fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]; exact martingaleMaxJump_le_two_mul_martingaleMaximal f ω

/-- If the jumps $|d_{n+1} f|$ are dominated a.e. by a predictable control sequence $\gamma_n$, then
$\|f\|_{\mathcal{P}_p} \le \mathrm{LpAddConst}(p)\,(\|f^*\|_p + \|\gamma_\infty\|_p)$. -/
theorem eMartingaleHardyPNorm_le_add_predictableJump (hf : StronglyAdapted ℱ f)
    {γ : ℕ → Ω → ℝ≥0∞} (hγ : IsPredictableControl ℱ γ)
    (hjump : ∀ n : ℕ, (fun ω ↦ ‖MeasureTheory.martingaleDiff f (n + 1) ω‖ₑ) ≤ᵐ[μ] γ n)
    (p : ℝ≥0∞) :
    eMartingaleHardyPNorm f ℱ μ p ≤ ENNReal.LpAddConst p *
      (eMartingaleHardyMaxNorm f p μ + eLpNorm (predictableControlLim γ) p μ) := by
  let ϱ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ martingaleMaximalUpTo f n ω + γ n ω
  have hϱ_pred : IsPredictableControl ℱ ϱ :=
    ⟨fun n ↦ (hf.measurable_martingaleMaximalUpTo n).add (hγ.1 n),
      fun ω _ _ hmn ↦ add_le_add (monotone_martingaleMaximalUpTo f ω hmn) (hγ.2 ω hmn)⟩
  have hϱ_ctrl : IsPredMaxControl f ℱ μ ϱ := ⟨hϱ_pred, fun n ↦
    (hjump n).mono fun ω hω ↦ by
      have htri : ‖f (n + 1) ω‖ₑ ≤ ‖f n ω‖ₑ + ‖f (n + 1) ω - f n ω‖ₑ := by
        simpa only [add_sub_cancel] using eNorm_add_le (f n ω) (f (n + 1) ω - f n ω)
      exact htri.trans (add_le_add (le_iSup₂ (f := fun i _ ↦ ‖f i ω‖ₑ) n le_rfl) hω)⟩
  have hlim_le : ∀ ω, predictableControlLim ϱ ω ≤
      martingaleMaximal f ω + predictableControlLim γ ω := fun ω ↦
    iSup_le fun n ↦ add_le_add (martingaleMaximalUpTo_le_martingaleMaximal f n ω)
      (le_iSup (fun k ↦ γ k ω) n)
  rw [eMartingaleHardyPNorm_def]; refine (iInf₂_le ϱ hϱ_ctrl).trans ?_
  refine (eLpNorm_mono_eNorm (g := fun ω ↦ martingaleMaximal f ω + predictableControlLim γ ω)
    hϱ_pred.aestronglyMeasurable_lim fun ω ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]; exact hlim_le ω).trans ?_
  change eLpNorm (martingaleMaximal f + predictableControlLim γ) p μ ≤ _
  simpa only [eMartingaleHardyMaxNorm_def] using
    eLpNorm_add_le' (f := martingaleMaximal f) (g := predictableControlLim γ) p

/-- Specialization of `eMartingaleHardyPNorm_le_add_predictableJump` to a constant jump bound
`‖d_{n+1} f‖ₑ ≤ C` a.e. -/
theorem eMartingaleHardyPNorm_le_add_const_jump (hf : StronglyAdapted ℱ f) (C : ℝ≥0∞)
    (hjump : ∀ n : ℕ, (fun ω ↦ ‖MeasureTheory.martingaleDiff f (n + 1) ω‖ₑ) ≤ᵐ[μ] fun _ ↦ C)
    (p : ℝ≥0∞) :
    eMartingaleHardyPNorm f ℱ μ p ≤ ENNReal.LpAddConst p *
      (eMartingaleHardyMaxNorm f p μ + eLpNorm (fun _ : Ω ↦ C) p μ) := by
  have h := eMartingaleHardyPNorm_le_add_predictableJump hf
    (γ := fun _ _ ↦ C) ⟨fun _ ↦ measurable_const, fun _ _ _ _ ↦ le_rfl⟩ hjump p
  simpa only [show predictableControlLim (fun (_ : ℕ) (_ : Ω) ↦ C) = fun _ ↦ C from
    funext fun _ ↦ by simp [predictableControlLim_def]] using h

end PredictableGarsiaJump

/-! ### 3. Conditional vs. optional quadratic variation ($H_p^S$ vs. $H_p^s$, Weisz Thm 2.11) -/

section CondQuadVarVsQuadVar

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-- Finite-horizon $L^2$ identity: $\int_\Omega S_N(f)^2\, d\mu = \int_\Omega s_N(f)^2\, d\mu$. -/
theorem lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) (N : ℕ) :
    ∫⁻ ω, martingaleQuadVarUpTo f N ω ^ (2 : ℝ) ∂μ =
      ∫⁻ ω, martingaleCondQuadVarUpTo f ℱ μ N ω ^ (2 : ℝ) ∂μ := by
  have hL : ∀ ω, martingaleQuadVarUpTo f N ω ^ (2 : ℝ) =
      ∑ k ∈ Finset.range N, ‖f (k + 1) ω - f k ω‖ₑ ^ 2 := fun ω ↦ by
    rw [martingaleQuadVarUpTo_sq, quadraticVariation_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hR : ∀ ω, martingaleCondQuadVarUpTo f ℱ μ N ω ^ (2 : ℝ) =
      ∑ k ∈ Finset.range N,
        extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω := fun ω ↦
    martingaleCondQuadVarUpTo_sq f ℱ μ N ω
  have hX_meas : ∀ k, Measurable (fun ω ↦ ‖f (k + 1) ω - f k ω‖ₑ ^ 2) := fun k ↦
    ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).measurable.eNorm).pow_const 2
  simp_rw [hL, hR]
  rw [lintegral_finsetSum' _ fun k _ ↦ (hX_meas k).aemeasurable,
    lintegral_finsetSum' _ fun k _ ↦
      ((measurable_extCondExp (ℱ k) μ _).mono (ℱ.le k) le_rfl).aemeasurable]
  exact Finset.sum_congr rfl fun k _ ↦
    (lintegral_extCondExp (ℱ.le k) (hX_meas k).aemeasurable).symm

/-- Exact $L^2$ norm identity: $\|S(f)\|_2 = \|s(f)\|_2$. -/
theorem eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) :
    eMartingaleHardySNorm f 2 μ = eMartingaleHardysNorm f ℱ μ 2 := by
  rw [eMartingaleHardySNorm_def, eMartingaleHardysNorm_def]
  have h2 : (2 : ℝ≥0∞) ≠ 0 ∧ (2 : ℝ≥0∞) ≠ ∞ := ⟨by norm_num, by norm_num⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2.1 h2.2 hf.aestronglyMeasurable_martingaleQuadVar,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h2.1 h2.2
      (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ)]
  congr 1; simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  rw [lintegral_iSup_rpow_eq (fun N ↦ (hf.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
      (monotone_martingaleQuadVarUpTo f) (martingaleQuadVar_def f) two_pos,
    lintegral_iSup_rpow_eq (fun N ↦ (measurable_martingaleCondQuadVarUpTo f ℱ μ N).mono
      (ℱ.le N) le_rfl) (monotone_martingaleCondQuadVarUpTo f ℱ μ)
      (martingaleCondQuadVar_def f ℱ μ) two_pos]
  exact iSup_congr (lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo hf)

/-- **Weisz Theorem 2.11(i)** ($0 < p \le 2$): for every adapted process `f`,
$\|S(f)\|_p \le (2 / p)^{1/2}\, \|s(f)\|_p$. -/
theorem eMartingaleHardySNorm_le_eMartingaleHardysNorm_of_le_two [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardySNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 / p) ^ (1 / 2 : ℝ) * eMartingaleHardysNorm f ℱ μ (ENNReal.ofReal p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hp_lt
  · simp [eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm hf]
  rw [eMartingaleHardySNorm_def, eMartingaleHardysNorm_def]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable_martingaleQuadVar, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ),
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  set r : ℝ := p / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hL_sup := lintegral_iSup_rpow_eq (μ := μ)
    (fun N ↦ (hf.measurable_martingaleQuadVarUpTo N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleQuadVarUpTo f) (martingaleQuadVar_def f) hp0
  have hfin_bound : ∀ N : ℕ, ∫⁻ ω, martingaleQuadVarUpTo f N ω ^ p ∂μ ≤
      ENNReal.ofReal (2 / p) ^ r * ∫⁻ ω, martingaleCondQuadVar f ℱ μ ω ^ p ∂μ := fun N ↦ by
    let X : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ‖f (k + 1) ω - f k ω‖ₑ ^ 2
    let A : Ω → ℝ≥0∞ := fun ω ↦ martingaleQuadVarUpTo f N ω ^ (2 : ℝ)
    let B : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ martingaleCondQuadVarUpTo f ℱ μ n ω ^ (2 : ℝ)
    have hX_meas : ∀ k, Measurable (X k) := fun k ↦
      ((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).measurable.eNorm).pow_const 2
    have hA_eq : ∀ ω, A ω = ∑ k ∈ Finset.range N, X k ω := fun ω ↦ by
      dsimp only [A, X]; rw [martingaleQuadVarUpTo_sq, quadraticVariation_def,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have hA_meas : Measurable A := by
      have : A = fun ω ↦ ∑ k ∈ Finset.range N, X k ω := funext hA_eq
      rw [this]; exact Finset.measurable_sum _ fun k _ ↦ hX_meas k
    have hB_meas0 : ∀ n, Measurable (B n) := fun n ↦
      ((measurable_martingaleCondQuadVarUpTo f ℱ μ n).mono (ℱ.le n) le_rfl).pow_const 2
    have hB_mono : ∀ ω, Monotone (fun n ↦ B n ω) := fun ω _ _ hmn ↦
      ENNReal.rpow_le_rpow (monotone_martingaleCondQuadVarUpTo f ℱ μ ω hmn) (by norm_num)
    have hB_le : ∫⁻ ω, B N ω ^ r ∂μ ≤ ∫⁻ ω, martingaleCondQuadVar f ℱ μ ω ^ p ∂μ :=
      lintegral_mono fun ω ↦ by
        dsimp only [B]; rw [← ENNReal.rpow_mul, show (2 : ℝ) * r = p by dsimp only [r]; ring]
        exact ENNReal.rpow_le_rpow (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f ℱ μ N ω)
          hp0.le
    rcases eq_top_or_lt_top (∫⁻ ω, martingaleCondQuadVar f ℱ μ ω ^ p ∂μ) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
        ENNReal.ofReal_ne_top).ne']; exact le_top
    have hBN_lt : ∫⁻ ω, B N ω ^ r ∂μ < ⊤ := hB_le.trans_lt hlt
    have hBN_ae : ∀ᵐ ω ∂μ, B N ω < ⊤ :=
      (ae_lt_top ((hB_meas0 N).pow_const r) hBN_lt.ne).mono fun ω hω ↦ by
        by_contra! htop_ω; rw [top_le_iff] at htop_ω
        rw [htop_ω, ENNReal.top_rpow_of_pos hr0] at hω; exact lt_irrefl ⊤ hω
    have hA_r : ∀ ω, martingaleQuadVarUpTo f N ω ^ p = A ω ^ r := fun ω ↦ by
      dsimp only [A]; rw [← ENNReal.rpow_mul, show (2 : ℝ) * r = p by dsimp only [r]; ring]
    have heps : ∀ ε : ℝ≥0, 0 < ε → ∫⁻ ω, A ω ^ r ∂μ ≤ ENNReal.ofReal (2 / p) ^ r *
        (∫⁻ ω, B N ω ^ r ∂μ + (ε : ℝ≥0∞) ^ r * μ univ) := fun ε hε ↦ by
      let W : Ω → ℝ≥0∞ := fun ω ↦ ((B N ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹
      have hW_int : ∫⁻ ω, A ω * W ω ∂μ ≤
          ENNReal.ofReal (2 / p) * ∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ := by
        have hstep_pull : ∫⁻ ω, A ω * W ω ∂μ ≤ ∑ k ∈ Finset.range N, ∫⁻ ω,
            extCondExp (ℱ k) μ (X k) ω * ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹ ∂μ := by
          rw [show (fun ω ↦ A ω * W ω) = fun ω ↦ ∑ k ∈ Finset.range N, X k ω * W ω from
              funext fun ω ↦ by rw [hA_eq ω, Finset.sum_mul],
            lintegral_finsetSum' (Finset.range N) (f := fun k ω ↦ X k ω * W ω) fun k _ ↦
              ((hX_meas k).mul (((hB_meas0 N).add measurable_const).pow_const _).inv).aemeasurable]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hgk : Measurable[ℱ k] (fun ω ↦ ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹) :=
            (((measurable_martingaleCondQuadVarUpTo_add_one f ℱ μ k).pow_const 2).add
              measurable_const).pow_const _ |>.inv
          rw [← lintegral_mul_extCondExp_of_measurable (ℱ.le k) (hX_meas k).aemeasurable hgk]
          exact lintegral_mono fun ω ↦ mul_le_mul_right (ENNReal.inv_le_inv.mpr
            (ENNReal.rpow_le_rpow (add_le_add (hB_mono ω (Finset.mem_range.mp hk)) le_rfl)
              h1mr.le)) (X k ω)
        refine hstep_pull.trans ?_
        have hsum_meas : ∀ k, Measurable (fun ω ↦ extCondExp (ℱ k) μ (X k) ω *
            ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹) := fun k ↦
          ((measurable_extCondExp (ℱ k) μ (X k)).mono (ℱ.le k) le_rfl).mul
            ((((hB_meas0 (k + 1)).add measurable_const).pow_const _).inv)
        rw [← lintegral_finsetSum' (Finset.range N) (f := fun k ω ↦ extCondExp (ℱ k) μ (X k) ω *
            ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹) fun k _ ↦ (hsum_meas k).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (hBN_ae.mono fun ω hωN ↦ ?_)
        have hB_lt : ∀ k ≤ N, B k ω < ⊤ := fun k hk ↦ (hB_mono ω hk).trans_lt hωN
        have hb_pos : ∀ k ≤ N, 0 < (B k ω + (ε : ℝ≥0∞)).toReal := fun k hk ↦
          ENNReal.toReal_pos ((ENNReal.coe_pos.mpr hε).trans_le le_add_self).ne'
            (ENNReal.add_ne_top.mpr ⟨(hB_lt k hk).ne, ENNReal.coe_ne_top⟩)
        have hterm_le : ∀ k ∈ Finset.range N, extCondExp (ℱ k) μ (X k) ω *
              ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹ ≤ ENNReal.ofReal (r⁻¹ *
                ((B (k + 1) ω + (ε : ℝ≥0∞)).toReal ^ r - (B k ω + (ε : ℝ≥0∞)).toReal ^ r)) :=
          fun k hk ↦ by
          have hk0 : k ≤ N := Nat.le_of_lt (Finset.mem_range.mp hk)
          have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
          have hk1_lt : (B (k + 1) ω + (ε : ℝ≥0∞)) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨(hB_lt (k + 1) hkN).ne, ENNReal.coe_ne_top⟩
          have hc_eq : extCondExp (ℱ k) μ (X k) ω =
              ENNReal.ofReal ((B (k + 1) ω + (ε : ℝ≥0∞)).toReal - (B k ω + (ε : ℝ≥0∞)).toReal) := by
            have hdiff : B (k + 1) ω = B k ω + extCondExp (ℱ k) μ (X k) ω := by
              dsimp only [B, X]; rw [martingaleCondQuadVarUpTo_sq, martingaleCondQuadVarUpTo_sq,
                Finset.sum_range_succ]
            have hctop : extCondExp (ℱ k) μ (X k) ω ≠ ⊤ :=
              ne_top_of_le_ne_top (hB_lt (k + 1) hkN).ne (hdiff ▸ le_add_self)
            rw [ENNReal.toReal_add (hB_lt (k + 1) hkN).ne ENNReal.coe_ne_top,
              ENNReal.toReal_add (hB_lt k hk0).ne ENNReal.coe_ne_top, hdiff,
              ENNReal.toReal_add (hB_lt k hk0).ne hctop]
            ring_nf; exact (ENNReal.ofReal_toReal hctop).symm
          have hinv_eq : ((B (k + 1) ω + (ε : ℝ≥0∞)) ^ (1 - r))⁻¹ =
              ENNReal.ofReal ((B (k + 1) ω + (ε : ℝ≥0∞)).toReal ^ (r - 1)) := by
            rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg (hb_pos (k + 1) hkN).le,
              ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (hb_pos (k + 1) hkN) _),
              ← ENNReal.ofReal_rpow_of_nonneg (hb_pos (k + 1) hkN).le h1mr.le,
              ENNReal.ofReal_toReal hk1_lt]
          have hle_real : (B k ω + (ε : ℝ≥0∞)).toReal ≤ (B (k + 1) ω + (ε : ℝ≥0∞)).toReal :=
            ENNReal.toReal_mono hk1_lt (add_le_add (hB_mono ω (Nat.le_succ k)) le_rfl)
          rw [hc_eq, hinv_eq, ← ENNReal.ofReal_mul (sub_nonneg.mpr hle_real)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hmv := sub_mul_rpow_le_div_sub hr0 hr1.le (hb_pos k hk0) hle_real
          rwa [div_eq_inv_mul] at hmv
        refine (Finset.sum_le_sum hterm_le).trans ?_
        have hsum_nn : ∀ k ∈ Finset.range N, 0 ≤ r⁻¹ * ((B (k + 1) ω + (ε : ℝ≥0∞)).toReal ^ r -
            (B k ω + (ε : ℝ≥0∞)).toReal ^ r) := fun k hk ↦
          mul_nonneg (inv_nonneg.mpr hr0.le) (sub_nonneg.mpr (Real.rpow_le_rpow
            (hb_pos k (Nat.le_of_lt (Finset.mem_range.mp hk))).le
            (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨(hB_lt (k + 1) (Finset.mem_range.mp hk)).ne, ENNReal.coe_ne_top⟩)
              (add_le_add (hB_mono ω (Nat.le_succ k)) le_rfl)) hr0.le))
        rw [← ENNReal.ofReal_sum_of_nonneg hsum_nn, ← Finset.mul_sum,
          Finset.sum_range_sub (fun k ↦ (B k ω + (ε : ℝ≥0∞)).toReal ^ r) N]
        have hNtop : (B N ω + (ε : ℝ≥0∞)) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨hωN.ne, ENNReal.coe_ne_top⟩
        conv_rhs => rw [show (2 / p : ℝ) = r⁻¹ by dsimp only [r]; ring,
          ← ENNReal.ofReal_toReal hNtop, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.rpow_nonneg (hb_pos 0 (Nat.zero_le N)).le r))
          (inv_nonneg.mpr hr0.le))
      have hholder : ∫⁻ ω, A ω ^ r ∂μ ≤ (∫⁻ ω, A ω * W ω ∂μ) ^ r *
          (∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ) ^ (1 - r) := by
        have hconj : (1 / r).HolderConjugate (1 / (1 - r)) := Real.holderConjugate_iff.mpr
          ⟨one_lt_one_div hr0 hr1, by field_simp; ring⟩
        have hmul_eq : ∫⁻ ω, A ω ^ r ∂μ =
            ∫⁻ ω, (A ω * W ω) ^ r * ((B N ω + (ε : ℝ≥0∞)) ^ r) ^ (1 - r) ∂μ := by
          refine lintegral_congr_ae (hBN_ae.mono fun ω hωN ↦ ?_)
          have hnz : (B N ω + ↑ε) ≠ 0 := ((ENNReal.coe_pos.mpr hε).trans_le le_add_self).ne'
          have hntop : (B N ω + ↑ε) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hωN.ne, ENNReal.coe_ne_top⟩
          dsimp only [W]; rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, mul_assoc]
          nth_rw 1 [← mul_one (A ω ^ r)]; congr 1
          rw [← ENNReal.rpow_neg, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul (B N ω + ↑ε) r (1 - r),
            ← ENNReal.rpow_add _ _ hnz hntop, show -(1 - r) * r + r * (1 - r) = 0 by ring,
            ENNReal.rpow_zero]
        rw [hmul_eq]
        have hm1 : AEMeasurable (fun ω ↦ (A ω * W ω) ^ r) μ :=
          (hA_meas.mul (((hB_meas0 N).add measurable_const).pow_const (1 - r)).inv).pow_const
            r |>.aemeasurable
        have hm2 : AEMeasurable (fun ω ↦ ((B N ω + (ε : ℝ≥0∞)) ^ r) ^ (1 - r)) μ :=
          (((hB_meas0 N).add measurable_const).pow_const r).pow_const (1 - r) |>.aemeasurable
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hm1 hm2
        simp only [one_div_div, div_one] at hh
        refine hh.trans (le_of_eq ?_); congr 1
        · congr 1; exact lintegral_congr fun ω ↦ by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        · congr 1; exact lintegral_congr fun ω ↦ by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel h1mr.ne', ENNReal.rpow_one]
      have hBeps : ∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ ≤
          ∫⁻ ω, B N ω ^ r ∂μ + (ε : ℝ≥0∞) ^ r * μ univ :=
        (lintegral_mono fun ω ↦ ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1.le).trans
          (by rw [lintegral_add_right _ measurable_const, lintegral_const])
      have hBeps_lt : ∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ ≠ ⊤ :=
        (hBeps.trans_lt (ENNReal.add_lt_top.mpr ⟨hBN_lt, ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hr0.le ENNReal.coe_ne_top) (measure_lt_top μ univ)⟩)).ne
      have hcomb : ∫⁻ ω, A ω ^ r ∂μ ≤ ENNReal.ofReal (2 / p) ^ r *
          ∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ := by
        refine hholder.trans ((show (∫⁻ ω, A ω * W ω ∂μ) ^ r *
            (∫⁻ ω, (B N ω + ↑ε) ^ r ∂μ) ^ (1 - r) ≤
            (ENNReal.ofReal (2 / p) * ∫⁻ ω, (B N ω + ↑ε) ^ r ∂μ) ^ r *
              (∫⁻ ω, (B N ω + ↑ε) ^ r ∂μ) ^ (1 - r) by gcongr).trans (le_of_eq ?_))
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, mul_assoc]
        rcases eq_or_ne (∫⁻ ω, (B N ω + (ε : ℝ≥0∞)) ^ r ∂μ) 0 with h0 | hnz
        · simp [h0, ENNReal.zero_rpow_of_pos hr0]
        · rw [← ENNReal.rpow_add _ _ hnz hBeps_lt, add_sub_cancel, ENNReal.rpow_one]
      exact hcomb.trans (by gcongr)
    have hlim : ∫⁻ ω, A ω ^ r ∂μ ≤ ENNReal.ofReal (2 / p) ^ r * ∫⁻ ω, B N ω ^ r ∂μ := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ0 _ ↦ ?_
      set K : ℝ≥0∞ := ENNReal.ofReal (2 / p) ^ r * μ univ + 1
      have hK_top : K ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
        (measure_lt_top μ univ), by simp⟩).ne
      have hK_real : 0 < K.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le le_add_self).ne' hK_top
      have hδ_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ0
      set ε_real : ℝ := ((δ : ℝ) / (2 * K.toReal)) ^ (1 / r)
      have hε_pos : 0 < ε_real := Real.rpow_pos_of_pos (by positivity) _
      let ε : ℝ≥0 := ⟨ε_real, hε_pos.le⟩
      refine (heps ε hε_pos).trans ?_
      rw [mul_add, mul_left_comm (ENNReal.ofReal (2 / p) ^ r) ((ε : ℝ≥0∞) ^ r) (μ univ)]
      have htail : (ε : ℝ≥0∞) ^ r * (ENNReal.ofReal (2 / p) ^ r * μ univ) ≤ (δ : ℝ≥0∞) := by
        have hεr : (ε : ℝ≥0∞) ^ r = ENNReal.ofReal ((δ : ℝ) / (2 * K.toReal)) := by
          rw [show (ε : ℝ≥0∞) = ENNReal.ofReal ε_real from ENNReal.ofReal_coe_nnreal.symm,
            ENNReal.ofReal_rpow_of_nonneg hε_pos.le hr0.le]
          dsimp only [ε_real]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
        rw [hεr]
        refine (show _ ≤ ENNReal.ofReal ((δ : ℝ) / (2 * K.toReal)) * K by
          gcongr; exact le_self_add).trans ?_
        nth_rw 2 [← ENNReal.ofReal_toReal hK_top]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_; field_simp [hK_real.ne']; linarith
      gcongr
    rw [show (fun ω ↦ martingaleQuadVarUpTo f N ω ^ p) = fun ω ↦ A ω ^ r from funext hA_r]
    exact hlim.trans (by gcongr)
  rw [hL_sup]
  refine (ENNReal.rpow_le_rpow (iSup_le hfin_bound) (one_div_nonneg.mpr hp0.le)).trans
    (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    show r * (1 / p) = 1 / 2 by dsimp only [r]; field_simp [hp0.ne']]

/-- **Weisz Theorem 2.11(ii)** ($2 \le p < \infty$): for every adapted process `f`,
$\|s(f)\|_p \le (p / 2)^{1/2}\, \|S(f)\|_p$. -/
theorem eMartingaleHardysNorm_le_eMartingaleHardySNorm_of_two_le [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) {p : ℝ} (hp2 : 2 ≤ p) :
    eMartingaleHardysNorm f ℱ μ (ENNReal.ofReal p) ≤
      ENNReal.ofReal (p / 2) ^ (1 / 2 : ℝ) * eMartingaleHardySNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rw [eMartingaleHardysNorm_def, eMartingaleHardySNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp_ne0 ENNReal.ofReal_ne_top (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable_martingaleQuadVar, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  set q : ℝ := p / 2
  have hq1 : 1 ≤ q := by dsimp only [q]; linarith
  have hq0 : 0 < q := by linarith
  have hR_sup := lintegral_iSup_rpow_eq (μ := μ)
    (fun N ↦ (measurable_martingaleCondQuadVarUpTo f ℱ μ N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleCondQuadVarUpTo f ℱ μ) (martingaleCondQuadVar_def f ℱ μ) hp0
  have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleCondQuadVarUpTo f ℱ μ N ω ^ p ∂μ ≤
      ENNReal.ofReal q ^ q * ∫⁻ ω, martingaleQuadVar f ω ^ p ∂μ := fun N ↦ by
    let X : ℕ → ℕ → Ω → ℝ := fun M k ω ↦ (min (‖f (k + 1) ω - f k ω‖ₑ ^ 2) (M : ℝ≥0∞)).toReal
    have hX_meas : ∀ M k, Measurable (X M k) := fun M k ↦ ENNReal.measurable_toReal.comp
      ((((((hf (k + 1)).mono (ℱ.le (k + 1))).sub ((hf k).mono (ℱ.le k))).measurable.eNorm).pow_const
        2).min measurable_const)
    have hX_nn : ∀ M k ω, 0 ≤ X M k ω := fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hX_bdd : ∀ M k ω, X M k ω ≤ M := fun M k ω ↦
      (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_right _ _)).trans_eq (by simp)
    have hX_int : ∀ M k, Integrable (X M k) μ := fun M k ↦
      (MemLp.of_bound (hX_meas M k).aestronglyMeasurable (M : ℝ) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hX_nn M k ω)]; exact hX_bdd M k ω)).integrable one_le_two
    have hM_le : ∀ M : ℕ, ∫⁻ ω, (∑ k ∈ Finset.range N,
          ENNReal.ofReal (μ[X M k | ℱ k] ω)) ^ q ∂μ ≤
        ENNReal.ofReal q ^ q * ∫⁻ ω, martingaleQuadVar f ω ^ p ∂μ := fun M ↦ by
      have hsum_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, X M k ω) ^ q) μ :=
        (MemLp.of_bound ((Finset.measurable_sum _ fun k _ ↦ hX_meas M k).pow_const
          q).aestronglyMeasurable (((N : ℝ) * M) ^ q) (.of_forall fun ω ↦ by
          have hnn : 0 ≤ ∑ k ∈ Finset.range N, X M k ω := Finset.sum_nonneg fun _ _ ↦ hX_nn M _ ω
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q)]
          exact Real.rpow_le_rpow hnn ((Finset.sum_le_sum fun k _ ↦ hX_bdd M k ω).trans_eq
            (by simp)) hq0.le)).integrable one_le_two
      have hstein := integral_sum_condExp_rpow_le (ℱ := ℱ) (X := X M) hq1 N
        (fun k _ ↦ (hX_meas M k).aestronglyMeasurable) (fun _ _ ↦ .of_forall (hX_nn M _)) hsum_int
      have hce_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ μ[X M k | ℱ k] ω := fun k ↦
        condExp_nonneg (.of_forall (hX_nn M k))
      have hL_eq : ∫⁻ ω, (∑ k ∈ Finset.range N, ENNReal.ofReal (μ[X M k | ℱ k] ω)) ^ q ∂μ =
          ENNReal.ofReal (∫ ω, (∑ k ∈ Finset.range N, μ[X M k | ℱ k] ω) ^ q ∂μ) := by
        have hae : (fun ω ↦ (∑ k ∈ Finset.range N, ENNReal.ofReal (μ[X M k | ℱ k] ω)) ^ q) =ᵐ[μ]
            fun ω ↦ ENNReal.ofReal ((∑ k ∈ Finset.range N, μ[X M k | ℱ k] ω) ^ q) :=
          ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hce_nn k).mono
            fun ω hω ↦ by dsimp only; rw [← ENNReal.ofReal_sum_of_nonneg hω,
              ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg hω) hq0.le]
        rw [lintegral_congr_ae hae]; refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · have hLp : ∀ k < N, MemLp (μ[X M k | ℱ k]) (ENNReal.ofReal q) μ := fun k _ ↦
            (MemLp.of_bound (hX_meas M k).aestronglyMeasurable (M : ℝ) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (hX_nn M k ω)]; exact hX_bdd M k ω)).condExp
              (by simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq1)
          have hsum_Lp := memLp_finsetSum (Finset.range N) fun k hk ↦
            hLp k (Finset.mem_range.mp hk)
          have h1 := (integrable_norm_rpow_iff hsum_Lp.aestronglyMeasurable
            (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).mpr hsum_Lp
          rw [ENNReal.toReal_ofReal hq0.le] at h1
          exact h1.congr (((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr
            fun k _ ↦ hce_nn k).mono fun ω hω ↦ by
            simp only [Real.norm_of_nonneg (Finset.sum_nonneg hω)])
        · exact ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦
            hce_nn k).mono fun ω hω ↦ Real.rpow_nonneg (Finset.sum_nonneg hω) q
      rw [hL_eq]; refine (ENNReal.ofReal_le_ofReal hstein).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hq0.le hq0.le,
        ofReal_integral_eq_lintegral_ofReal hsum_int
          (.of_forall fun ω ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hX_nn M _ ω) q)]
      gcongr with ω
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hX_nn M _ ω) hq0.le,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hX_nn M _ ω]
      have hS_eq : (∑ k ∈ Finset.range N, ENNReal.ofReal (X M k ω)) ≤
          martingaleQuadVarUpTo f N ω ^ (2 : ℝ) := by
        rw [martingaleQuadVarUpTo_sq, quadraticVariation_def,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp only [X]
        rw [ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))]
        exact (min_le_left _ _).trans_eq (by
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← ENNReal.ofReal_pow (norm_nonneg _)])
      exact (ENNReal.rpow_le_rpow hS_eq hq0.le).trans (by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * q = p by dsimp only [q]; ring]
        exact ENNReal.rpow_le_rpow (martingaleQuadVarUpTo_le_martingaleQuadVar f N ω) hp0.le)
    have hsup_M : ∫⁻ ω, martingaleCondQuadVarUpTo f ℱ μ N ω ^ p ∂μ ≤
        ⨆ M : ℕ, ∫⁻ ω, (∑ k ∈ Finset.range N, ENNReal.ofReal (μ[X M k | ℱ k] ω)) ^ q ∂μ := by
      have hm_ae : ∀ k, ∀ᵐ ω ∂μ, Monotone (fun M ↦ ENNReal.ofReal (μ[X M k | ℱ k] ω)) := fun k ↦
        (ae_all_iff.mpr fun M ↦ (condExp_mono (hX_int M k) (hX_int (M + 1) k)
          (.of_forall fun ω ↦ ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top
            (M + 1)) (min_le_right _ _)) (min_le_min_left _
            (by exact_mod_cast Nat.le_succ M)))).mono fun _ h ↦ ENNReal.ofReal_le_ofReal h).mono
          fun _ hω ↦ monotone_nat_of_le_succ hω
      have hsup_eq : (fun ω ↦ martingaleCondQuadVarUpTo f ℱ μ N ω ^ p) =ᵐ[μ]
          fun ω ↦ ⨆ M : ℕ, (∑ k ∈ Finset.range N, ENNReal.ofReal (μ[X M k | ℱ k] ω)) ^ q :=
        ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦ hm_ae k).mono
          fun ω hω ↦ by
            dsimp only; rw [show p = 2 * q by dsimp only [q]; ring, ENNReal.rpow_mul,
              martingaleCondQuadVarUpTo_sq, ← ENNReal.iSup_rpow_of_nonneg hq0.le]
            congr 1; simp_rw [extCondExp_def]
            change ∑ k ∈ Finset.range N, ⨆ M, ENNReal.ofReal (μ[X M k | ℱ k] ω) =
              ⨆ i, ∑ k ∈ Finset.range N, ENNReal.ofReal (μ[X i k | ℱ k] ω)
            exact finset_sum_iSup_of_monotone (N := N) _ fun k hk ↦ hω k (Finset.mem_range.mpr hk)
      rw [lintegral_congr_ae hsup_eq, lintegral_iSup_ae]
      · exact fun M ↦ ((Finset.measurable_sum _ fun k _ ↦ (ENNReal.measurable_ofReal.comp
          (stronglyMeasurable_condExp (m := ℱ k) (μ := μ)).measurable).mono
          (ℱ.le k) le_rfl).pow_const q)
      · exact fun M ↦ ((ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr fun k _ ↦
          (hm_ae k).mono fun _ hω ↦ hω (Nat.le_succ M)).mono fun _ hω ↦
            ENNReal.rpow_le_rpow (Finset.sum_le_sum hω) hq0.le
    exact hsup_M.trans (iSup_le hM_le)
  rw [hR_sup]
  refine (ENNReal.rpow_le_rpow (iSup_le hN_le) (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    show q * (1 / p) = 1 / 2 by dsimp only [q]; field_simp [hp0.ne']]

end CondQuadVarVsQuadVar

/-! ### 4. Maximal vs. variation and Doob $L^p$ inequalities -/

section MaximalAndBDG

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- **Weisz Theorem 2.12(i) / Lenglart predictable-stopping bound** ($0 < p < 2$):
for every discrete-time martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|M^*\|_p \le (1 + 8 / (2 - p))^{1/p}\, \|s(M)\|_p$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_lt_two
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p) *
        eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  rcases eq_top_or_lt_top (eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p)) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top).ne']; exact le_top
  rw [eMartingaleHardyMaxNorm_def, eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp_ne0 ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ), ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hM'_mg : Martingale M' ℱ μ := martingale_sub_zero hM
  have hs_lt : ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
    rwa [eMartingaleHardysNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top (aestronglyMeasurable_martingaleCondQuadVar M ℱ μ),
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at h1
  have hM'_max : martingaleMaximal M =ᵐ[μ] martingaleMaximal M' :=
    hM0.mono fun ω hω0 ↦ iSup_congr fun n ↦ by
      have h0 : M 0 ω = 0 := hω0; simp only [M', h0, sub_zero]
  have hM'_s : martingaleCondQuadVar M' ℱ μ =ᵐ[μ] martingaleCondQuadVar M ℱ μ := by
    have hcond : ∀ k, extCondExp (ℱ k) μ (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ₑ ^ 2) =ᵐ[μ]
        extCondExp (ℱ k) μ (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ₑ ^ 2) := fun k ↦
      extCondExp_congr_ae (ℱ k)
        ((((hM'_mg.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM'_mg.stronglyAdapted k).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
        ((((hM.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM.stronglyAdapted k).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
        (.of_forall fun ω' ↦ by simp [M', sub_sub_sub_cancel_right])
    filter_upwards [ae_all_iff.mpr hcond] with ω hω
    simp only [martingaleCondQuadVar_def, martingaleCondQuadVarUpTo_def]
    congr 1 with n; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hω k
  have hL_sup : ∫⁻ ω, martingaleMaximal M ω ^ p ∂μ =
      ⨆ N : ℕ, ∫⁻ ω, martingaleMaximalUpTo M' N ω ^ p ∂μ := by
    rw [lintegral_congr_ae (hM'_max.mono fun _ h ↦ congrArg (· ^ p) h)]
    exact lintegral_iSup_rpow_eq
      (fun N ↦ (hM'_mg.stronglyAdapted.measurable_martingaleMaximalUpTo N).mono (ℱ.le N) le_rfl)
      (monotone_martingaleMaximalUpTo M') (martingaleMaximal_eq_iSup_upTo M') hp0
  have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleMaximalUpTo M' N ω ^ p ∂μ ≤
      ENNReal.ofReal (1 + 8 / (2 - p)) * ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ := fun N ↦ by
    let U : Ω → ℝ := partialSups (fun k ω ↦ |M' k ω|) N
    let V : Ω → ℝ≥0∞ := martingaleCondQuadVarUpTo M' ℱ μ N
    have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦
      (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M' k ω'|) (Nat.zero_le N) ω)
    have hU_meas : Measurable U := ((stronglyMeasurable_partialSups_fn
      (fun k ↦ continuous_abs.comp_stronglyMeasurable (hM'_mg.stronglyAdapted k)) N).mono
      (ℱ.le N)).measurable
    have hV_meas : Measurable V :=
      (measurable_martingaleCondQuadVarUpTo M' ℱ μ N).mono (ℱ.le N) le_rfl
    have hV_le_int : ∫⁻ ω, V ω ^ p ∂μ ≤ ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ :=
      (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
        (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar M' ℱ μ N ω) hp0.le).trans_eq
        (lintegral_congr_ae (hM'_s.mono fun _ h ↦ congrArg (· ^ p) h))
    have hV_ae : ∀ᵐ ω ∂μ, V ω < ⊤ :=
      (ae_lt_top (hV_meas.pow_const p) (hV_le_int.trans_lt hs_lt).ne).mono fun ω hω ↦ by
        by_contra! htop_ω; rw [top_le_iff] at htop_ω
        rw [htop_ω, ENNReal.top_rpow_of_pos hp0] at hω; exact lt_irrefl ⊤ hω
    let Vr : Ω → ℝ := fun ω ↦ (V ω).toReal
    have hVr_meas : Measurable Vr := ENNReal.measurable_toReal.comp hV_meas
    have hVr_nn : ∀ ω, 0 ≤ Vr ω := fun _ ↦ ENNReal.toReal_nonneg
    have htail : ∀ x : ℝ, 0 < x → μ {ω | x < U ω} ≤ μ {ω | x < Vr ω} +
        ENNReal.ofReal (4 / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ :=
      fun x hx ↦ by
      let A : ℕ → Set Ω :=
        fun k ↦ {ω | martingaleCondQuadVarUpTo M' ℱ μ (k + 1) ω ≤ ENNReal.ofReal x}
      let H : ℕ → Ω → ℝ := fun n ω ↦ match n with
        | 0 => 0
        | k + 1 => if k < N then (A k).indicator 1 ω else 0
      have hH_sm : ∀ k, StronglyMeasurable[ℱ k] (H (k + 1)) := fun k ↦ by
        dsimp only [H]; split_ifs
        · exact stronglyMeasurable_const.indicator
            (measurableSet_le (measurable_martingaleCondQuadVarUpTo_add_one M' ℱ μ k)
              measurable_const)
        · exact stronglyMeasurable_const
      have hH_bdd : ∀ k, ∀ᵐ ω ∂μ, |H (k + 1) ω| ≤ 1 := fun k ↦ .of_forall fun ω ↦ by
        dsimp only [H]; split_ifs <;> [by_cases h : ω ∈ A k <;> simp [h]; simp]
      let Y := MeasureTheory.martingaleTransform H M'
      have hY_mg : Martingale Y ℱ μ :=
        hM'_mg.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm hH_bdd
      have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ martingaleTransform_zero H M' ω
      have hsY_le : martingaleCondQuadVarUpTo Y ℱ μ N ^ (2 : ℝ) ≤ᵐ[μ]
          fun ω ↦ min (V ω ^ 2) (ENNReal.ofReal x ^ 2) := by
        have hstep : ∀ k ∈ Finset.range N,
            extCondExp (ℱ k) μ (fun ω' ↦ ‖Y (k + 1) ω' - Y k ω'‖ₑ ^ 2) =ᵐ[μ]
              (A k).indicator (extCondExp (ℱ k) μ
                (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ₑ ^ 2)) := fun k hk ↦ by
          have hkN : k < N := Finset.mem_range.mp hk
          have hinc_Y : (fun ω' ↦ ‖Y (k + 1) ω' - Y k ω'‖ₑ ^ 2) =
              (A k).indicator (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ₑ ^ 2) := by
            ext ω'; rw [martingaleTransform_sub_prev]; dsimp only [H]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hkN h]
            by_cases hω' : ω' ∈ A k <;> simp [hω', smul_eq_mul]
          rw [hinc_Y]; exact extCondExp_indicator_ae_eq (ℱ k)
            ((((hM'_mg.stronglyAdapted (k + 1)).mono (ℱ.le (k + 1))).sub
              ((hM'_mg.stronglyAdapted k).mono (ℱ.le k))).eNorm.pow_const 2).aemeasurable
            (measurableSet_le (measurable_martingaleCondQuadVarUpTo_add_one M' ℱ μ k)
              measurable_const)
        filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range N))).mpr hstep]
          with ω hω
        rw [Pi.pow_apply, martingaleCondQuadVarUpTo_sq, Finset.sum_congr rfl hω]
        let c : ℕ → ℝ≥0∞ := fun k ↦
          extCondExp (ℱ k) μ (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ₑ ^ 2) ω
        have hV2 : V ω ^ 2 = ∑ k ∈ Finset.range N, c k := by
          dsimp only [V, c]
          rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, martingaleCondQuadVarUpTo_sq]
        have hind_eq : ∀ k, (A k).indicator (extCondExp (ℱ k) μ
              (fun ω' ↦ ‖M' (k + 1) ω' - M' k ω'‖ₑ ^ 2)) ω =
            if ∑ j ∈ Finset.range (k + 1), c j ≤ ENNReal.ofReal x ^ 2 then c k else 0 :=
          fun k ↦ by
          have hiff : ω ∈ A k ↔ ∑ j ∈ Finset.range (k + 1), c j ≤ ENNReal.ofReal x ^ 2 := by
            dsimp only [A, mem_ofPred_eq, c]
            rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num),
              martingaleCondQuadVarUpTo_sq, ← ENNReal.rpow_natCast (ENNReal.ofReal x) 2,
              Nat.cast_ofNat]
          by_cases hmem : ω ∈ A k
          · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hmem) h]
          · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hmem]
        rw [Finset.sum_congr rfl fun k _ ↦ hind_eq k, hV2]
        exact sum_indicator_le_min c (ENNReal.ofReal x ^ 2)
      have hqvY_int : Integrable (quadraticVariation Y N) μ := by
        have hS2 : ∫⁻ ω, martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal (x ^ 2) * μ univ := by
          rw [lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo hY_mg.stronglyAdapted N]
          exact (lintegral_mono_ae hsY_le).trans ((lintegral_mono fun _ ↦ min_le_right _ _).trans_eq
            (by rw [lintegral_const, ← ENNReal.ofReal_pow hx.le]))
        refine ⟨((hY_mg.stronglyAdapted.quadraticVariation N).mono
          (ℱ.le N)).aestronglyMeasurable, ?_⟩
        simp only [hasFiniteIntegral_iff_eNorm,
          Real.eNorm_eq_ofReal (quadraticVariation_nonneg Y N _)]
        rw [show (fun ω ↦ ENNReal.ofReal (quadraticVariation Y N ω)) =
            fun ω ↦ martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) from funext fun ω ↦
            (martingaleQuadVarUpTo_sq Y N ω).symm]
        exact hS2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))
      have hY_L2 : ∀ n, MemLp (Y n) 2 μ := fun n ↦ by
        have hqv_le : ∀ ω, quadraticVariation Y n ω ≤ quadraticVariation Y N ω := fun ω ↦ by
          rw [quadraticVariation_def, quadraticVariation_def]
          rcases le_or_gt n N with hnN | hNn
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN)
              fun _ _ _ ↦ sq_nonneg _
          · rw [Finset.sum_subset (Finset.range_mono hNn.le) fun k _ hkn ↦ ?_]
            have hkn' : ¬ k < N := fun hlt ↦ hkn (Finset.mem_range.mpr hlt); simp [Y, H, hkn']
        have hqv_n : Integrable (fun ω ↦ quadraticVariation Y n ω ^ ((2 : ℝ) / 2)) μ :=
          hqvY_int.mono' (((hY_mg.stronglyAdapted.quadraticVariation n).mono
            (ℱ.le n)).measurable.pow_const _).aestronglyMeasurable (.of_forall fun ω ↦ by
            rw [div_self two_ne_zero, Real.rpow_one,
              Real.norm_of_nonneg (quadraticVariation_nonneg Y n ω)]; exact hqv_le ω)
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        refine (memLp_partialSups_abs_of_qv hY_mg.stronglyAdapted (.of_forall hY0) n two_pos
          hqv_n).mono' ((hY_mg.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        simpa [Real.norm_eq_abs] using le_partialSups_of_le (fun k ω' ↦ |Y k ω'|) (le_refl n) ω
      have hmarkov : ENNReal.ofReal (x ^ 2) * μ {ω | x < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
          4 * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
        let Ystar : Ω → ℝ := partialSups (fun k ω' ↦ |Y k ω'|) N
        have hYstar_sm : StronglyMeasurable Ystar := (stronglyMeasurable_partialSups_fn (fun k ↦
          continuous_abs.comp_stronglyMeasurable (hY_mg.stronglyAdapted k)) N).mono (ℱ.le N)
        have hYstar_sq_int : Integrable (fun ω ↦ Ystar ω ^ 2) μ :=
          ((hY_mg.memLp_partialSups_norm one_le_two (hY_L2 N)).ae_eq (.of_forall fun ω ↦ by
            simp only [Ystar, Pi.partialSups_apply, Real.norm_eq_abs])).integrable_sq
        have hmk : ENNReal.ofReal (x ^ 2) * μ {ω | x < Ystar ω} ≤
            ∫⁻ ω, ENNReal.ofReal (Ystar ω ^ 2) ∂μ := by
          rw [← setLIntegral_const]
          exact (setLIntegral_mono' (measurableSet_lt measurable_const hYstar_sm.measurable)
            fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le (le_of_lt hω) 2)).trans
              (setLIntegral_le_lintegral _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hYstar_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
          at hmk
        have hdoob4 : ∫ ω, Ystar ω ^ 2 ∂μ ≤ 4 * ∫ ω, quadraticVariation Y N ω ∂μ := by
          have hdoob := hY_mg.integral_rpow_partialSups_norm_le one_lt_two
            ((show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num).symm ▸ hY_L2 N)
          have hpyth := hY_mg.integral_norm_sq_eq_add_quadraticVariation hY_L2 N
          simp only [hY0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            integral_zero, zero_add] at hpyth
          rw [show (fun ω ↦ Ystar ω ^ 2) = fun ω ↦ partialSups (fun k ω' ↦ ‖Y k ω'‖) N ω ^ (2 : ℝ)
              by ext ω; simp only [Ystar, Pi.partialSups_apply, Real.norm_eq_abs,
                ← Real.rpow_natCast, Nat.cast_ofNat],
            ← hpyth, show (fun ω ↦ ‖Y N ω‖ ^ 2) = fun ω ↦ ‖Y N ω‖ ^ (2 : ℝ) by
              ext ω; simp only [← Real.rpow_natCast, Nat.cast_ofNat]]
          simpa [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num] using hdoob
        refine hmk.trans ((ENNReal.ofReal_le_ofReal hdoob4).trans ?_)
        rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hqvY_int
            (.of_forall fun ω ↦ quadraticVariation_nonneg Y N ω),
          show (fun ω ↦ ENNReal.ofReal (quadraticVariation Y N ω)) =
            fun ω ↦ martingaleQuadVarUpTo Y N ω ^ (2 : ℝ) from funext fun ω ↦
              (martingaleQuadVarUpTo_sq Y N ω).symm,
          lintegral_martingaleQuadVarUpTo_sq_eq_condQuadVarUpTo hY_mg.stronglyAdapted N,
          show ENNReal.ofReal 4 = 4 by norm_num]
        exact mul_le_mul_right (lintegral_mono_ae hsY_le) _
      have hsub : {ω | x < U ω} ⊆
          {ω | ENNReal.ofReal x < V ω} ∪ {ω | x < partialSups (fun k ω' ↦ |Y k ω'|) N ω} := by
        intro ω hω; by_cases hV : ENNReal.ofReal x < V ω
        · exact Or.inl hV
        · right; have hVle : V ω ≤ ENNReal.ofReal x := not_lt.mp hV
          have hY_eq : ∀ k ≤ N, Y k ω = M' k ω := fun k hk ↦ by
            have hk_all : ∀ j < k, H (j + 1) ω = 1 := fun j hj ↦ by
              dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hj.trans_le hk) h]
              have hjV : ω ∈ A j := (monotone_martingaleCondQuadVarUpTo M' ℱ μ ω
                ((Nat.succ_le_of_lt hj).trans hk)).trans hVle
              simp [hjV]
            change MeasureTheory.martingaleTransform H M' k ω = M' k ω
            rw [MeasureTheory.martingaleTransform_def, Finset.sum_congr rfl fun j hj ↦ by
              rw [hk_all j (Finset.mem_range.mp hj), one_smul],
              Finset.sum_range_sub (fun j ↦ M' j ω) k]
            simp [M']
          have hsup_eq : partialSups (fun k ω' ↦ |Y k ω'|) N ω = U ω := by
            simp only [U, Pi.partialSups_apply, partialSups_apply, Finset.sup'_apply]
            exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦
              congrArg (|·|) (hY_eq k (Finset.mem_Iic.mp hk))
          rwa [mem_ofPred_eq, hsup_eq]
      have hV_set : μ {ω | ENNReal.ofReal x < V ω} = μ {ω | x < Vr ω} := measure_congr
        (hV_ae.mono fun ω hω ↦ by
          simpa [Vr] using ENNReal.ofReal_lt_iff_lt_toReal hx.le hω.ne)
      have hcheb : μ {ω | x < partialSups (fun k ω' ↦ |Y k ω'|) N ω} ≤
          ENNReal.ofReal (4 / x ^ 2) * ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
        have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (x ^ 2)⁻¹)
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg x)),
          inv_mul_cancel₀ (sq_pos_of_pos hx).ne', ENNReal.ofReal_one, one_mul, ← mul_assoc,
          mul_comm (ENNReal.ofReal (x ^ 2)⁻¹) 4, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv] at hmul
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hV_set]; gcongr))
    have hcake :=
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hU_nn) hU_meas.aemeasurable hp0
    have hVcake :=
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall hVr_nn) hVr_meas.aemeasurable hp0
    have htonelli : ENNReal.ofReal p * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (4 / x ^ 2) *
          (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)) ≤
        ENNReal.ofReal (8 / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_eq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal p * (ENNReal.ofReal (4 / x ^ 2) *
            (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)))) =
          ∫⁻ x in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (4 * p * x ^ (p - 3)) *
            min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := mem_Ioi.mp hx
        have hpow : p * ((4 / x ^ 2) * x ^ (p - 1)) = 4 * p * x ^ (p - 3) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, mul_assoc,
            ← Real.rpow_add hx0]; ring_nf
        rw [show ENNReal.ofReal p * (ENNReal.ofReal (4 / x ^ 2) *
              (∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1))) =
            ENNReal.ofReal (4 * p * x ^ (p - 3)) *
              ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ by
          rw [mul_assoc (ENNReal.ofReal (4 / x ^ 2)), mul_comm (∫⁻ _, _ ∂μ),
            ← mul_assoc (ENNReal.ofReal (4 / x ^ 2)), ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc (ENNReal.ofReal p), ← ENNReal.ofReal_mul hp0.le, hpow],
          ← lintegral_const_mul'' _ ((hV_meas.pow_const 2).min measurable_const).aemeasurable]
      rw [hint_eq, lintegral_lintegral_swap ((((measurable_id.pow_const _).const_mul
          _).ennreal_ofReal.comp measurable_fst).mul (((hV_meas.pow_const 2).comp
          measurable_snd).min ((measurable_id.ennreal_ofReal.pow_const 2).comp
          measurable_fst))).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hV_ae.mono fun ω hω ↦ ?_)
      refine (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ by
        simp only [Vr, ENNReal.ofReal_toReal hω.ne])).le.trans
        ((lintegral_min_sq_le_of_lt_two hp0 hp2 (hVr_nn ω)).trans_eq (by
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (hVr_nn ω) hp0.le,
            ENNReal.ofReal_toReal hω.ne]))
    have hV_eq_lint : ∫⁻ ω, ENNReal.ofReal (Vr ω ^ p) ∂μ = ∫⁻ ω, V ω ^ p ∂μ := lintegral_congr_ae
      (hV_ae.mono fun ω hω ↦ by
        dsimp only [Vr]; rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
          ENNReal.ofReal_toReal hω.ne])
    have hm1 : AEMeasurable (fun x : ℝ ↦ μ {ω | x < Vr ω} * ENNReal.ofReal (x ^ (p - 1)))
        (volume.restrict (Ioi 0)) :=
      ((Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans_lt h).mul
        (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
    rw [show ∫⁻ ω, martingaleMaximalUpTo M' N ω ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (U ω ^ p) ∂μ from
        lintegral_congr fun ω ↦ by
          rw [martingaleMaximalUpTo_eq_ofReal_partialSups,
            ← ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp0.le],
      hcake]
    calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < U ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            (μ {ω | t < Vr ω} * ENNReal.ofReal (t ^ (p - 1)) + (ENNReal.ofReal (4 / t ^ 2) *
              ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal t ^ 2) ∂μ) * ENNReal.ofReal (t ^ (p - 1))) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_) _
          have := htail x (mem_Ioi.mp hx); rw [← add_mul]; gcongr
      _ = ENNReal.ofReal p *
              (∫⁻ x in Ioi (0 : ℝ), μ {ω | x < Vr ω} * ENNReal.ofReal (x ^ (p - 1))) +
            ENNReal.ofReal p * (∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (4 / x ^ 2) *
              ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1))) := by
          have := lintegral_add_left' hm1 (fun x ↦ (ENNReal.ofReal (4 / x ^ 2) *
            ∫⁻ ω, min (V ω ^ 2) (ENNReal.ofReal x ^ 2) ∂μ) * ENNReal.ofReal (x ^ (p - 1)))
          simpa only [mul_add] using congrArg (ENNReal.ofReal p * ·) this
      _ ≤ ∫⁻ ω, V ω ^ p ∂μ + ENNReal.ofReal (8 / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ :=
          add_le_add (by rw [← hV_eq_lint, hVcake]) htonelli
      _ = ENNReal.ofReal (1 + 8 / (2 - p)) * ∫⁻ ω, V ω ^ p ∂μ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal (1 + 8 / (2 - p)) * ∫⁻ ω, martingaleCondQuadVar M ℱ μ ω ^ p ∂μ :=
          mul_le_mul_right hV_le_int _
  rw [hL_sup]
  refine (ENNReal.rpow_le_rpow (iSup_le hN_le) (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)]

/-- **Discrete-time upper Burkholder–Davis–Gundy / Davis inequality** ($1 \le p < \infty$):
for every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|M^*\|_p \le C_p^{1/p}\, \|S(M)\|_p$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (discreteBdgConst p) ^ (1 / p) *
        eMartingaleHardySNorm M (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_top_or_lt_top (eMartingaleHardySNorm M (ENNReal.ofReal p) μ) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr
      (discreteBdgConst_pos p)) ENNReal.ofReal_ne_top).ne']; exact le_top
  rw [eMartingaleHardyMaxNorm_def, eMartingaleHardySNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp_ne0 ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  have hS_lt : ∫⁻ ω, martingaleQuadVar M ω ^ p ∂μ < ⊤ := by
    have h1 := ENNReal.rpow_lt_top_of_nonneg hp0.le hlt.ne
    rwa [eMartingaleHardySNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
      ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at h1
  have hL_sup := lintegral_iSup_rpow_eq (μ := μ)
    (fun N ↦ (hM.stronglyAdapted.measurable_martingaleMaximalUpTo N).mono (ℱ.le N) le_rfl)
    (monotone_martingaleMaximalUpTo M) (martingaleMaximal_eq_iSup_upTo M) hp0
  have hqv_pt : ∀ N ω, ENNReal.ofReal (quadraticVariation M N ω ^ (p / 2)) ≤
      martingaleQuadVar M ω ^ p := fun N ω ↦ by
    rw [show p / 2 = (1 / 2 : ℝ) * p by ring, Real.rpow_mul (quadraticVariation_nonneg M N ω),
      ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M N ω) (1 / 2))
        hp0.le, ← Real.sqrt_eq_rpow, ← martingaleQuadVarUpTo_def]
    exact ENNReal.rpow_le_rpow (martingaleQuadVarUpTo_le_martingaleQuadVar M N ω) hp0.le
  have hN_le : ∀ N : ℕ, ∫⁻ ω, martingaleMaximalUpTo M N ω ^ p ∂μ ≤
      ENNReal.ofReal (discreteBdgConst p) * ∫⁻ ω, martingaleQuadVar M ω ^ p ∂μ := fun N ↦ by
    have hqv_int : Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
      refine ⟨(((hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)).measurable.pow_const
        (p / 2)).aestronglyMeasurable, ?_⟩
      simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal
        (Real.rpow_nonneg (quadraticVariation_nonneg M N _) _)]
      exact (lintegral_mono (hqv_pt N)).trans_lt hS_lt
    have hbdg := hM.integral_partialSups_abs_rpow_le_quadraticVariation hM0 hp N hqv_int
    have hU_nn : ∀ ω, 0 ≤ partialSups (fun k ω' ↦ |M k ω'|) N ω := fun ω ↦
      (abs_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ |M k ω'|) (Nat.zero_le N) ω)
    have hM'_sup : Integrable (fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p) μ := by
      have hU_Lp := memLp_partialSups_abs_of_qv hM.stronglyAdapted hM0 N hp0 hqv_int
      have h1 :=
        (integrable_norm_rpow_iff hU_Lp.aestronglyMeasurable hp_ne0 ENNReal.ofReal_ne_top).mpr hU_Lp
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hU_nn ω)])
    have hL_eq : ∫⁻ ω, martingaleMaximalUpTo M N ω ^ p ∂μ =
        ENNReal.ofReal (∫ ω, partialSups (fun k ω' ↦ |M k ω'|) N ω ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hM'_sup
        (.of_forall fun ω ↦ Real.rpow_nonneg (hU_nn ω) p)]
      exact lintegral_congr fun ω ↦ by
        rw [martingaleMaximalUpTo_eq_ofReal_partialSups,
          ENNReal.ofReal_rpow_of_nonneg (hU_nn ω) hp0.le]
    rw [hL_eq]; refine (ENNReal.ofReal_le_ofReal hbdg).trans ?_
    rw [ENNReal.ofReal_mul (discreteBdgConst_pos p).le, ofReal_integral_eq_lintegral_ofReal hqv_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _)]
    exact mul_le_mul_right (lintegral_mono (hqv_pt N)) _
  rw [hL_sup]
  refine (ENNReal.rpow_le_rpow (iSup_le hN_le) (one_div_nonneg.mpr hp0.le)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)]

/-- General initial-value upper Burkholder–Davis–Gundy bound in Hardy quasinorms
($1 \le p < \infty$):
$\|M^*\|_p \le \mathrm{LpAddConst}(p)\,(\|M_0\|_p + C_p^{1/p}\,\|S(M)\|_p)$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_add_eMartingaleHardySNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 ≤ p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.LpAddConst (ENNReal.ofReal p) * (eLpNorm (M 0) (ENNReal.ofReal p) μ +
        ENNReal.ofReal (discreteBdgConst p) ^ (1 / p) *
          eMartingaleHardySNorm M (ENNReal.ofReal p) μ) := by
  let M' : ℕ → Ω → ℝ := fun n ω ↦ M n ω - M 0 ω
  have hM'_S : martingaleQuadVar M' = martingaleQuadVar M := funext fun ω ↦ by
    simp [martingaleQuadVar_def, martingaleQuadVarUpTo_def, quadraticVariation_def, M',
      sub_sub_sub_cancel_right]
  have hM'_bdg := (martingale_sub_zero hM).eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm
    (.of_forall fun ω ↦ by simp) hp
  rw [eMartingaleHardyMaxNorm_def]
  refine (eLpNorm_mono_eNorm (g := fun ω ↦ ‖M 0 ω‖ₑ + martingaleMaximal M' ω)
    hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal fun ω ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]
      exact iSup_le fun n ↦ ((show ‖M n ω‖ₑ ≤ ‖M 0 ω‖ₑ + ‖M' n ω‖ₑ by
        simpa only [M', add_sub_cancel] using eNorm_add_le (M 0 ω) (M' n ω))).trans
        (by gcongr; exact le_martingaleMaximal M' n ω)).trans ?_
  have hadd := eLpNorm_add_le' (f := fun ω ↦ ‖M 0 ω‖ₑ) (g := martingaleMaximal M')
    (ENNReal.ofReal p) (μ := μ)
  rw [show eLpNorm (fun ω ↦ ‖M 0 ω‖ₑ) (ENNReal.ofReal p) μ = eLpNorm (M 0) (ENNReal.ofReal p) μ
    from eLpNorm_congr_eNorm_ae
      ((hM.stronglyMeasurable 0).mono (ℱ.le 0)).measurable.eNorm.aestronglyMeasurable
      ((hM.stronglyMeasurable 0).mono (ℱ.le 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ eNorm_eq_self _)] at hadd
  refine hadd.trans ?_
  rw [eMartingaleHardyMaxNorm_def, eMartingaleHardySNorm_def, hM'_S] at hM'_bdg
  rw [eMartingaleHardySNorm_def]; gcongr

/-- For $0 < p \le 2$ and every martingale `M` with `M 0 =ᵐ[μ] 0`,
$\|M^*\|_p \le C_p^*\, \|s(M)\|_p$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_le_two
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p) else 2) *
        eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) := by
  rcases eq_or_lt_of_le hp2 with rfl | hlt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 2)]
    have hbdg := hM.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm hM0 one_le_two
    have h4 : ENNReal.ofReal (discreteBdgConst 2) ^ (1 / (2 : ℝ)) = 2 := by
      rw [discreteBdgConst_two, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ENNReal.ofReal_pow
        zero_le_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]; norm_num
    rw [h4, show ENNReal.ofReal 2 = 2 by norm_num,
      eMartingaleHardySNorm_two_eq_eMartingaleHardysNorm hM.stronglyAdapted] at hbdg
    simpa only [show ENNReal.ofReal 2 = 2 by norm_num] using hbdg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact hM.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_lt_two hM0 hp0 hlt

/-- **Doob's discrete $L^p$ maximal inequality** in Hardy quasinorm form ($1 < p < \infty$):
$\|M^*\|_p \le \frac{p}{p - 1} \sup_{n \in \mathbb{N}} \|M_n\|_p$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_mul_iSup_eLpNorm [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * ⨆ n : ℕ, eLpNorm (M n) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  rcases eq_top_or_lt_top (⨆ n : ℕ, eLpNorm (M n) (ENNReal.ofReal p) μ) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (div_pos hp0 (sub_pos.mpr hp))).ne']
    exact le_top
  have hsup_eq : eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ =
      ⨆ N : ℕ, eLpNorm (martingaleMaximalUpTo M N) (ENNReal.ofReal p) μ := by
    rw [eMartingaleHardyMaxNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0
        ENNReal.ofReal_ne_top hM.stronglyAdapted.aestronglyMeasurable_martingaleMaximal,
      ENNReal.toReal_ofReal hp0.le]
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        ((hM.stronglyAdapted.measurable_martingaleMaximalUpTo _).mono
          (ℱ.le _) le_rfl).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, eNorm_eq_self]
    rw [lintegral_iSup_rpow_eq (fun N ↦ (hM.stronglyAdapted.measurable_martingaleMaximalUpTo N).mono
        (ℱ.le N) le_rfl) (monotone_martingaleMaximalUpTo M) (martingaleMaximal_eq_iSup_upTo M) hp0,
      ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.mpr hp0.le)]
  rw [hsup_eq]; refine iSup_le fun N ↦ ?_
  have hdoob := hM.eLpNorm_partialSups_norm_le
    (by simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp)
    ENNReal.ofReal_ne_top ((le_iSup (fun k ↦ eLpNorm (M k) (ENNReal.ofReal p) μ) N).trans_lt hlt)
  have hN_eq : eLpNorm (martingaleMaximalUpTo M N) (ENNReal.ofReal p) μ =
      eLpNorm (partialSups (fun k ω ↦ ‖M k ω‖) N) (ENNReal.ofReal p) μ :=
    eLpNorm_congr_eNorm_ae ((hM.stronglyAdapted.measurable_martingaleMaximalUpTo N).mono
        (ℱ.le N) le_rfl).aestronglyMeasurable
      ((stronglyMeasurable_partialSups_fn (fun k ↦ (hM.stronglyAdapted k).norm) N).mono
        (ℱ.le N)).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [eNorm_eq_self, martingaleMaximalUpTo_eq_ofReal_partialSups, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg ((norm_nonneg _).trans
            (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω))]
        simp_rw [Real.norm_eq_abs])
  rw [← hN_eq, show (ENNReal.ofReal p / (ENNReal.ofReal p - 1)) = ENNReal.ofReal (p / (p - 1)) by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
      ENNReal.ofReal_div_of_pos (sub_pos.mpr hp)]] at hdoob
  exact hdoob.trans (mul_le_mul_right (le_iSup (fun k ↦ eLpNorm (M k) (ENNReal.ofReal p) μ) N) _)

end MaximalAndBDG

/-! ### 5. Regular-filtration norm equivalences (Weisz Thm 2.19) -/

section RegularEquivalence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ} {R : ℝ}

/-- On an $R$-regular filtration, $S_n(f) \le \sqrt{R}\, s_n(f)$ $\mu$-a.e. for every adapted
process `f`. -/
theorem StronglyAdapted.martingaleQuadVarUpTo_ae_le_condQuadVarUpTo_of_isRegular
    [IsFiniteMeasure μ] (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) (n : ℕ) :
    martingaleQuadVarUpTo f n ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal R ^ (1 / 2 : ℝ) * martingaleCondQuadVarUpTo f ℱ μ n ω := by
  have hstep : ∀ k ∈ Finset.range n, (fun ω ↦ ‖f (k + 1) ω - f k ω‖ₑ ^ 2) ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal R *
        extCondExp (ℱ k) μ (fun ω' ↦ ‖f (k + 1) ω' - f k ω'‖ₑ ^ 2) ω := fun k _ ↦ by
    let _ : MeasurableSpace Ω := ℱ (k + 1)
    exact hReg.ae_le_extCondExp
      (((hf (k + 1)).sub ((hf k).mono (ℱ.mono (Nat.le_succ k)))).measurable.eNorm.pow_const 2)
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr hstep] with ω hω
  rw [martingaleQuadVarUpTo_eq_sum_enorm_sq, Finset.sum_range_succ', martingaleDiff_zero,
    Pi.zero_apply, eNorm_zero, zero_pow two_ne_zero, add_zero, martingaleCondQuadVarUpTo_def]
  exact (ENNReal.rpow_le_rpow (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ hω k hk)
    (by norm_num)).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num))

/-- On an $R$-regular filtration, $S(f) \le \sqrt{R}\, s(f)$ $\mu$-a.e. for every adapted
process `f`. -/
theorem StronglyAdapted.martingaleQuadVar_ae_le_condQuadVar_of_isRegular [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) :
    martingaleQuadVar f ≤ᵐ[μ]
      fun ω ↦ ENNReal.ofReal R ^ (1 / 2 : ℝ) * martingaleCondQuadVar f ℱ μ ω := by
  filter_upwards [ae_all_iff.mpr (hf.martingaleQuadVarUpTo_ae_le_condQuadVarUpTo_of_isRegular
    hReg)] with ω hω
  exact iSup_le fun n ↦ (hω n).trans (mul_le_mul_right
    (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f ℱ μ n ω) _)

/-- Under $R$-regularity, $\|S(f)\|_p \le \sqrt{R}\, \|s(f)\|_p$ for every adapted process `f` and
every $0 < p \le \infty$. -/
theorem StronglyAdapted.eMartingaleHardySNorm_le_of_isRegular [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) (p : ℝ≥0∞) :
    eMartingaleHardySNorm f p μ ≤
      ENNReal.ofReal R ^ (1 / 2 : ℝ) * eMartingaleHardysNorm f ℱ μ p := by
  rw [eMartingaleHardySNorm_def, eMartingaleHardysNorm_def,
    ← eLpNorm_const_mul_ennreal (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ)]
  exact eLpNorm_mono_eNorm_ae hf.aestronglyMeasurable_martingaleQuadVar
    ((hf.martingaleQuadVar_ae_le_condQuadVar_of_isRegular hReg).mono fun ω hω ↦ by
      rwa [eNorm_eq_self, eNorm_eq_self])

/-- Under $R$-regularity, $\|f\|_{\mathcal{Q}_p} \le \sqrt{R}\, \|s(f)\|_p$ for every adapted
process `f` and every $0 < p \le \infty$. -/
theorem StronglyAdapted.eMartingaleHardyQNorm_le_of_isRegular [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) (p : ℝ≥0∞) :
    eMartingaleHardyQNorm f ℱ μ p ≤
      ENNReal.ofReal R ^ (1 / 2 : ℝ) * eMartingaleHardysNorm f ℱ μ p := by
  let ϱ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal R ^ (1 / 2 : ℝ) * martingaleCondQuadVarUpTo f ℱ μ (n + 1) ω
  have hϱ_ctrl : IsPredQuadControl f ℱ μ ϱ :=
    ⟨⟨fun n ↦ measurable_const.mul (measurable_martingaleCondQuadVarUpTo_add_one f ℱ μ n),
        fun ω _ _ hmn ↦ mul_le_mul_right (monotone_martingaleCondQuadVarUpTo f ℱ μ ω
          (Nat.succ_le_succ hmn)) _⟩,
      fun n ↦ hf.martingaleQuadVarUpTo_ae_le_condQuadVarUpTo_of_isRegular hReg (n + 1)⟩
  rw [eMartingaleHardyQNorm_def, eMartingaleHardysNorm_def,
    ← eLpNorm_const_mul_ennreal (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ),
    ← show predictableControlLim ϱ =
        fun ω ↦ ENNReal.ofReal R ^ (1 / 2 : ℝ) * martingaleCondQuadVar f ℱ μ ω from
      funext fun ω ↦ by
        simp only [predictableControlLim_def, ϱ, ← ENNReal.mul_iSup, martingaleCondQuadVar_def]
        congr 1; exact le_antisymm
          (iSup_le fun n ↦ le_iSup (fun k ↦ martingaleCondQuadVarUpTo f ℱ μ k ω) (n + 1))
          (iSup_le fun n ↦ match n with
            | 0 => by simp
            | k + 1 => le_iSup (fun j ↦ martingaleCondQuadVarUpTo f ℱ μ (j + 1) ω) k)]
  exact iInf₂_le ϱ hϱ_ctrl

/-- Under $R$-regularity, $\|f\|_{\mathcal{P}_p} \le \mathrm{LpAddConst}(p)\,(\|f^*\|_p +
\sqrt{R}\,\|s(f)\|_p)$ for every adapted process `f` and every $0 < p \le \infty$. -/
theorem StronglyAdapted.eMartingaleHardyPNorm_le_of_isRegular [IsFiniteMeasure μ]
    (hf : StronglyAdapted ℱ f) (hReg : ℱ.IsRegular μ R) (p : ℝ≥0∞) :
    eMartingaleHardyPNorm f ℱ μ p ≤ ENNReal.LpAddConst p * (eMartingaleHardyMaxNorm f p μ +
      ENNReal.ofReal R ^ (1 / 2 : ℝ) * eMartingaleHardysNorm f ℱ μ p) := by
  let γ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal R ^ (1 / 2 : ℝ) * martingaleCondQuadVarUpTo f ℱ μ (n + 1) ω
  have hγ_pred : IsPredictableControl ℱ γ :=
    ⟨fun n ↦ measurable_const.mul (measurable_martingaleCondQuadVarUpTo_add_one f ℱ μ n),
      fun ω _ _ hmn ↦ mul_le_mul_right (monotone_martingaleCondQuadVarUpTo f ℱ μ ω
        (Nat.succ_le_succ hmn)) _⟩
  have hjump : ∀ n : ℕ, (fun ω ↦ ‖MeasureTheory.martingaleDiff f (n + 1) ω‖ₑ) ≤ᵐ[μ] γ n :=
    fun n ↦ (hf.martingaleQuadVarUpTo_ae_le_condQuadVarUpTo_of_isRegular hReg (n + 1)).mono
      fun ω hω ↦ le_trans (by
        dsimp only; rw [martingaleQuadVarUpTo_eq_sum_enorm_sq]
        conv_lhs => rw [← ENNReal.rpow_one ‖MeasureTheory.martingaleDiff f (n + 1) ω‖ₑ,
          show (1 : ℝ) = ((2 : ℕ) : ℝ) * (1 / 2) by norm_num, ENNReal.rpow_mul,
          ENNReal.rpow_natCast]
        exact ENNReal.rpow_le_rpow (Finset.single_le_sum
          (f := fun k ↦ ‖MeasureTheory.martingaleDiff f k ω‖ₑ ^ 2) (fun _ _ ↦ zero_le)
          (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))) (by norm_num)) hω
  refine (eMartingaleHardyPNorm_le_add_predictableJump hf hγ_pred hjump p).trans
    (mul_le_mul_right (add_le_add_right ?_ _) _)
  rw [eMartingaleHardysNorm_def,
    ← eLpNorm_const_mul_ennreal (aestronglyMeasurable_martingaleCondQuadVar f ℱ μ)]
  exact eLpNorm_mono_eNorm hγ_pred.aestronglyMeasurable_lim fun ω ↦ by
    rw [eNorm_eq_self, eNorm_eq_self]
    exact iSup_le fun n ↦ mul_le_mul_right
      (martingaleCondQuadVarUpTo_le_martingaleCondQuadVar f ℱ μ (n + 1) ω) _

/-- Under $R$-regularity, $\|M^*\|_p \lesssim_{R,p} \|s(M)\|_p$ for every martingale `M` with
$M_0 = 0$ a.e. and every finite real exponent $0 < p < \infty$. -/
theorem Martingale.eMartingaleHardyMaxNorm_le_of_isRegular [IsFiniteMeasure μ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) (hReg : ℱ.IsRegular μ R)
    {p : ℝ} (hp : 0 < p) :
    eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ≤
      (if p < 2 then ENNReal.ofReal (1 + 8 / (2 - p)) ^ (1 / p)
        else ENNReal.ofReal (discreteBdgConst p) ^ (1 / p) * ENNReal.ofReal R ^ (1 / 2 : ℝ)) *
        eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) := by
  split_ifs with hlt
  · exact hM.eMartingaleHardyMaxNorm_le_eMartingaleHardysNorm_of_lt_two hM0 hp hlt
  · have hp1 : 1 ≤ p := by linarith [not_lt.mp hlt]
    exact ((hM.eMartingaleHardyMaxNorm_le_eMartingaleHardySNorm hM0 hp1).trans
      (mul_le_mul_right (hM.stronglyAdapted.eMartingaleHardySNorm_le_of_isRegular hReg _)
        _)).trans_eq (mul_assoc _ _ _).symm

end RegularEquivalence

/-! ### 6. Non-vacuity and regularity-sharpness witnesses on `Bool` -/

section Witnesses

private lemma eLpNorm_eq_one_of_enorm_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ≥0∞} (hg_sm : AEStronglyMeasurable g μ)
    (hg1 : ∀ ω, g ω = 1) {p : ℝ} (hp0 : 0 < p) : eLpNorm g (ENNReal.ofReal p) μ = 1 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    ENNReal.ofReal_ne_top hg_sm, ENNReal.toReal_ofReal hp0.le]; simp [hg1, measure_univ]

/-- Non-vacuity witness on the fair-coin probability space over `Bool`: `fairCoinWalk` is a
zero-initial martingale on a `2`-regular filtration whose $H_p^S$, $H_p^s$, $H_p^*$,
$\mathcal{Q}_p$, and $\mathcal{P}_p$ quasinorms are all strictly positive and finite at both
$p = 1/2$ (sub-Banach regime) and $p = 3$ (super-quadratic regime). -/
theorem exists_nontrivial_martingale_hardySpace_inequalities :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧ ℱ.IsRegular μ 2 ∧
      ∀ p ∈ ({(1 / 2 : ℝ), (3 : ℝ)} : Set ℝ),
        0 < eMartingaleHardySNorm M (ENNReal.ofReal p) μ ∧
        0 < eMartingaleHardysNorm M ℱ μ (ENNReal.ofReal p) ∧
        0 < eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ ∧
        0 < eMartingaleHardyQNorm M ℱ μ (ENNReal.ofReal p) ∧
        0 < eMartingaleHardyPNorm M ℱ μ (ENNReal.ofReal p) ∧
        eMartingaleHardySNorm M (ENNReal.ofReal p) μ < ⊤ ∧
        eMartingaleHardyMaxNorm M (ENNReal.ofReal p) μ < ⊤ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hS_eq : ∀ b, martingaleQuadVar fairCoinWalk b = 1 := fun b ↦ le_antisymm (iSup_le fun n ↦ by
    rw [martingaleQuadVarUpTo_def, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr ?_); rw [quadraticVariation_def]
    cases n with
    | zero => simp
    | succ _ =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by
        cases b <;> simp [fairCoinWalk_succ]), zero_add]
      cases b <;> simp [fairCoinWalk_succ, fairCoinWalk_zero])
    (le_trans (by rw [martingaleQuadVarUpTo_def, quadraticVariation_def]; cases b <;>
      simp [fairCoinWalk_succ, fairCoinWalk_zero])
      (martingaleQuadVarUpTo_le_martingaleQuadVar _ 1 b))
  have hmax_eq : ∀ b, martingaleMaximal fairCoinWalk b = 1 := fun b ↦ le_antisymm
    (iSup_le fun k ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        cases k with
        | zero => simp [fairCoinWalk_zero]
        | succ _ => cases b <;> simp [fairCoinWalk_succ]))
    (le_trans (by cases b <;> simp [fairCoinWalk_succ]) (le_martingaleMaximal fairCoinWalk 1 b))
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, isRegular_fairCoinFiltration, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hS1 : eMartingaleHardySNorm fairCoinWalk (ENNReal.ofReal p) μ = 1 := by
    rw [eMartingaleHardySNorm_def]; exact eLpNorm_eq_one_of_enorm_eq_one
      martingale_fairCoinWalk.stronglyAdapted.aestronglyMeasurable_martingaleQuadVar hS_eq hp0
  have hmax1 : eMartingaleHardyMaxNorm fairCoinWalk (ENNReal.ofReal p) μ = 1 := by
    rw [eMartingaleHardyMaxNorm_def]; exact eLpNorm_eq_one_of_enorm_eq_one
      martingale_fairCoinWalk.stronglyAdapted.aestronglyMeasurable_martingaleMaximal hmax_eq hp0
  have hs_pos : 0 < eMartingaleHardysNorm fairCoinWalk fairCoinFiltration μ (ENNReal.ofReal p) := by
    by_contra! hle
    exact (zero_lt_one (α := ℝ≥0∞)).ne' (le_antisymm (hS1 ▸
      (martingale_fairCoinWalk.stronglyAdapted.eMartingaleHardySNorm_le_of_isRegular
        isRegular_fairCoinFiltration (ENNReal.ofReal p)).trans
        (by rw [le_antisymm hle zero_le, mul_zero])) zero_le)
  exact ⟨hS1 ▸ zero_lt_one, hs_pos, hmax1 ▸ zero_lt_one,
    (hS1 ▸ zero_lt_one).trans_le (eMartingaleHardySNorm_le_eMartingaleHardyQNorm
      martingale_fairCoinWalk.stronglyAdapted _),
    (hmax1 ▸ zero_lt_one).trans_le (eMartingaleHardyMaxNorm_le_eMartingaleHardyPNorm
      martingale_fairCoinWalk.stronglyAdapted (.of_forall fairCoinWalk_zero) _),
    hS1 ▸ ENNReal.one_lt_top, hmax1 ▸ ENNReal.one_lt_top⟩

/-- Sharpness witness for the regularity constant `R`: on `Bool` with biased Bernoulli measure
`p = 1/4`, `fairCoinFiltration` is `4`-regular (`IsRegular μ 4`) but strictly fails `2`-regularity
(`¬ IsRegular μ 2`). -/
theorem exists_biasedCoin_not_two_regular :
    ∃ (μ : Measure Bool), IsProbabilityMeasure μ ∧
      fairCoinFiltration.IsRegular μ 4 ∧ ¬ fairCoinFiltration.IsRegular μ 2 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩
  have hpos : ∀ b : Bool, 0 < μ {b} := fun b ↦ by
    cases b
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
        (by simp) rfl, ENNReal.coe_pos]
      exact NNReal.coe_pos.mp (by norm_num [unitInterval.coe_symm_eq])
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
        rfl (by simp), ENNReal.coe_pos]; exact NNReal.coe_pos.mp (by norm_num)
  refine ⟨μ, inferInstance, ⟨by norm_num, fun f hf hnn n ↦ ?_⟩, fun hReg2 ↦ ?_⟩
  · have hnn_all : ∀ k b, 0 ≤ f k b := fun k b ↦ by
      by_contra hb; exact (hpos b).ne' (le_antisymm
        ((ae_iff.mp (hnn k)) ▸ measure_mono (Set.singleton_subset_iff.mpr hb)) zero_le)
    cases n with
    | zero =>
      have hc : f 0 true = f 0 false := by
        have hset : MeasurableSet[fairCoinFiltration 0] {b | f 0 b = f 0 true} :=
          (hf.stronglyMeasurable 0).measurable (measurableSet_singleton (f 0 true))
        rw [fairCoinFiltration_zero] at hset
        rcases MeasurableSpace.measurableSet_bot_iff.mp hset with he | hu
        · exact False.elim ((Set.ext_iff.mp he true).mp rfl)
        · exact ((Set.ext_iff.mp hu false).mpr trivial).symm
      have hint : ∫ b, f 0 b ∂μ = ∫ b, f 1 b ∂μ := by
        rw [← setIntegral_univ (μ := μ), hf.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ,
          setIntegral_univ]
      simp only [μ, ProbabilityTheory.integral_bernoulliMeasure] at hint; norm_num at hint
      exact .of_forall fun b ↦ by
        cases b <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
          linarith [hnn_all 1 true, hnn_all 1 false]
    | succ k =>
      have hce := hf.condExp_ae_eq (Nat.le_succ (k + 1))
      have hsm : StronglyMeasurable[fairCoinFiltration (k + 1)] (f (k + 2)) := by
        rw [fairCoinFiltration_succ]; exact (hf.stronglyMeasurable (k + 2)).mono le_top
      rw [condExp_of_stronglyMeasurable (fairCoinFiltration.le (k + 1)) hsm (hf.integrable _)]
        at hce
      exact hce.mono fun b hb ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; linarith [hb, hnn_all (k + 1) b]
  · let f : ℕ → Bool → ℝ := fun n b ↦ match n with | 0 => 1 | _ + 1 => if b then 4 else 0
    have hf_mg : Martingale f fairCoinFiltration μ := by
      refine martingale_of_setIntegral_eq_succ (fun n ↦ by
        cases n with
        | zero => rw [fairCoinFiltration_zero]; exact stronglyMeasurable_const
        | succ _ => rw [fairCoinFiltration_succ]; exact measurable_from_top.stronglyMeasurable)
        (fun _ ↦ ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) fun i s hs ↦ ?_
      cases i with
      | zero =>
        rw [fairCoinFiltration_zero] at hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, f, integral_const, smul_eq_mul, measureReal_def,
            measure_univ, ENNReal.toReal_one, one_mul, μ]
          rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
      | succ _ => rfl
    exact (hpos true).ne' (le_antisymm ((ae_iff.mp (hReg2.2 f hf_mg (fun n ↦ .of_forall fun b ↦ by
      cases n <;> [norm_num [f]; by_cases hb : b <;> simp [f, hb]]) 0)) ▸
      measure_mono (Set.singleton_subset_iff.mpr (by simp [f]; norm_num))) zero_le)

end Witnesses

end MeasureTheory
