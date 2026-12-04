module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hardy–Littlewood Subharmonicity and Circular Integral Mean Estimates

This file establishes subharmonic mean-value inequalities, Hardy's monotonicity theorem,
short-segment radial maximal inequalities, and Hardy–Littlewood circular mean derivative bounds
for holomorphic functions on the open unit disc `Metric.ball (0 : ℂ) 1`, proved under the
standard Lean axioms.

## Main results

- `rpow_norm_le_circleAverage`: subharmonicity of $\|f\|^p$ ($0 < p < \infty$) via Jensen's
  formula and convexity of $t \mapsto e^{pt}$.
- `diskCircleMeanRpow_mono`: Hardy's monotonicity theorem $M_p^p(r_1, f) \le M_p^p(r_2, f)$ for
  $0 \le r_1 \le r_2 < 1$ and $0 < p < \infty$.
- `lintegral_iSup_radial_rpow_le`: radial maximal inequality over short radial segments
  $[r_1, r_2]$ bounded by $M_p^p((1 + r_2)/2, f)$.
- `norm_iteratedDeriv_le_of_sphere_bound`: Cauchy's estimate for `iteratedDeriv n f c`.
- `diskCircleMeanRpow_deriv_le`: Hardy–Littlewood circular mean derivative bound
  $M_p^p(r, f') \lesssim (1 - r)^{-p} M_p^p((1 + r)/2, f)$.

## References

- G. H. Hardy and J. E. Littlewood, *Some properties of fractional integrals. II*, Math. Z. **34**
  (1932), 403–439.
- K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, Graduate Texts in Mathematics
  **226**, Springer, New York, 2005.
- M. Pavlović, *Function Classes on the Unit Disc*, De Gruyter Studies in Mathematics **52**,
  De Gruyter, Berlin, 2014.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate Real

/-! ### 1. Subharmonicity of `‖f‖ ^ p` for Holomorphic Functions -/

private lemma convexOn_exp_mul (p : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (p * t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : p * (a * x + b * y) = a * (p * x) + b * (p * y) := by ring
  simpa only [smul_eq_mul, hlin] using convexOn_exp.2 (Set.mem_univ (p * x)) (Set.mem_univ (p * y))
    ha hb hab

private lemma countable_circleMap_zeros {f : ℂ → ℂ} {c : ℂ} {R R₁ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R₁)) (hR0 : 0 < R) (hRR₁ : R < R₁)
    (hfc : f c ≠ 0) :
    {θ : ℝ | f (circleMap c R θ) = 0}.Countable := by
  have han_ball : AnalyticOnNhd ℂ f (Metric.ball c R₁) := hf.analyticOnNhd isOpen_ball
  have hclo : Metric.closedBall c |R| ⊆ Metric.ball c R₁ := by
    rw [abs_of_pos hR0]
    exact Metric.closedBall_subset_ball hRR₁
  have han : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) := han_ball.mono hclo
  have hsupp_fin : (MeromorphicOn.divisor f (Metric.closedBall c |R|)).support.Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall c |R|)).finiteSupport (isCompact_closedBall c |R|)
  have hsub : {θ : ℝ | f (circleMap c R θ) = 0} ⊆
      circleMap c R ⁻¹' (MeromorphicOn.divisor f (Metric.closedBall c |R|)).support := by
    intro θ hθ
    have hmem : circleMap c R θ ∈ Metric.closedBall c |R| :=
      sphere_subset_closedBall (circleMap_mem_sphere' c R θ)
    rw [Set.mem_preimage, Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply han hmem]
    have hne_top : analyticOrderAt f (circleMap c R θ) ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro hzero
      have heq := han_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball c R₁).isPreconnected (hclo hmem) hzero
      exact hfc (heq (Metric.mem_ball_self (hR0.trans hRR₁)))
    have hne_zero : analyticOrderAt f (circleMap c R θ) ≠ 0 := by
      rw [ne_eq, (han (circleMap c R θ) hmem).analyticOrderAt_eq_zero]
      exact not_not.mpr hθ
    cases hord : analyticOrderAt f (circleMap c R θ) with
    | top => exact absurd hord hne_top
    | coe n =>
      intro hdiv0
      have hdiv0' : (n : ℤ) = 0 := by simpa [hord] using hdiv0
      have hn0 : n = 0 := by exact_mod_cast hdiv0'
      subst hn0
      exact hne_zero hord
  exact (hsupp_fin.countable.preimage_circleMap c hR0.ne').mono hsub

/-- **Subharmonic mean-value inequality**: for any function `f` holomorphic on `Metric.ball c R₁`,
`0 < R < R₁`, and `0 < p`, `‖f c‖ ^ p` is bounded above by the circular average of `‖f‖ ^ p` on
the circle of radius `R` centered at `c`. -/
theorem rpow_norm_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {R R₁ p : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R₁))
    (hR0 : 0 < R) (hRR₁ : R < R₁) (hp : 0 < p) :
    ‖f c‖ ^ p ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖f (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  by_cases hfc : f c = 0
  · rw [hfc, norm_zero, Real.zero_rpow hp.ne']
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  have hclo : Metric.closedBall c |R| ⊆ Metric.ball c R₁ := by
    rw [abs_of_pos hR0]
    exact Metric.closedBall_subset_ball hRR₁
  have han : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) :=
    (hf.analyticOnNhd isOpen_ball).mono hclo
  have hjensen := han.circleAverage_log_norm hfc
  have hsum_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |R|) u *
      Real.log (R * ‖c - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ Metric.closedBall c |R|
    · by_cases huc : u = c
      · subst huc
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hu,
          (han u hu).analyticOrderAt_eq_zero.mpr hfc]
        simp
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u)
          (Real.log_nonneg ?_)
        have hpos : 0 < ‖c - u‖ := norm_sub_pos_iff.mpr (Ne.symm huc)
        have hle : ‖c - u‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_eq_norm', abs_of_pos hR0] using hu
        rw [← div_eq_mul_inv, one_le_div hpos]
        exact hle
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  have hlog_le : Real.log ‖f c‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
    linarith
  have hinv_ne_top : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  let μ : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]
  let g : ℝ → ℝ := fun θ ↦ Real.log ‖f (circleMap c R θ)‖
  let φ : ℝ → ℝ := fun t ↦ Real.exp (p * t)
  have hci : CircleIntegrable (fun z ↦ Real.log ‖f z‖) c R :=
    (han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hg_int_ioc : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hci
  have hg_int : Integrable g μ := hg_int_ioc.smul_measure hinv_ne_top
  have hcont_rpow : Continuous (fun θ : ℝ ↦ ‖f (circleMap c R θ)‖ ^ p) := by
    have hcont_f : Continuous (fun θ : ℝ ↦ f (circleMap c R θ)) :=
      han.continuousOn.comp_continuous (continuous_circleMap c R) fun θ ↦
        sphere_subset_closedBall (circleMap_mem_sphere' c R θ)
    exact (continuous_norm.comp hcont_f).rpow_const fun _ ↦ Or.inr hp.le
  have hrpow_int_ioc : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap c R θ)‖ ^ p)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    hcont_rpow.integrableOn_Ioc
  have hae_eq : (φ ∘ g) =ᵐ[μ] fun θ : ℝ ↦ ‖f (circleMap c R θ)‖ ^ p := by
    have hnull : volume {θ : ℝ | f (circleMap c R θ) = 0} = 0 :=
      (countable_circleMap_zeros hf hR0 hRR₁ hfc).measure_zero volume
    have hae_μ : ∀ᵐ θ ∂μ, f (circleMap c R θ) ≠ 0 := by
      rw [ae_iff]
      simp only [μ, smul_apply, Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul, not_not]
      have hsub0 : {θ : ℝ | f (circleMap c R θ) = 0} ∩ Set.Ioc 0 (2 * Real.pi) ⊆
          {θ : ℝ | f (circleMap c R θ) = 0} := Set.inter_subset_left
      rw [measure_mono_null hsub0 hnull, mul_zero]
    filter_upwards [hae_μ] with θ hθ
    simp only [Function.comp_apply, φ, g]
    rw [mul_comm, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hθ)]
  have hφg_int : Integrable (φ ∘ g) μ :=
    (hrpow_int_ioc.smul_measure hinv_ne_top).congr hae_eq.symm
  have hjensen_exp : φ (∫ θ, g θ ∂μ) ≤ ∫ θ, φ (g θ) ∂μ :=
    (convexOn_exp_mul p).map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hg_int hφg_int
  have hint_g : ∫ θ, g θ ∂μ = Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, Real.circleAverage, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, g]
  have hint_φg : ∫ θ, φ (g θ) ∂μ = (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖f (c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
    change ∫ θ, (φ ∘ g) θ ∂μ = _
    rw [integral_congr_ae hae_eq]
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, circleMap]
  calc
    ‖f c‖ ^ p = φ (Real.log ‖f c‖) := by
      simp only [φ, Real.rpow_def_of_pos (norm_pos_iff.mpr hfc), mul_comm]
    _ ≤ φ (∫ θ, g θ ∂μ) := by
      rw [hint_g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le hp.le)
    _ ≤ ∫ θ, φ (g θ) ∂μ := hjensen_exp
    _ = _ := hint_φg

/-! ### 2. Monotonicity of Circular $L^p$ Means -/

private lemma norm_exp_sub_real_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 := by
  intro h
  have h2 := congr_arg norm (sub_eq_zero.mp h)
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hρ0] at h2
  linarith

private lemma one_sub_real_mul_exp_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h2 := congr_arg norm (sub_eq_zero.mp h).symm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I,
    mul_one, norm_one] at h2
  linarith

private lemma integral_poissonKernel_unit {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 = 2 * Real.pi := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (Metric.closedBall 0 1) :=
    fun _ _ ↦ InnerProductSpace.harmonicAt_const 1
  have hw : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0]
    exact hρ1
  have havg := hharm.circleAverage_poissonKernel_smul hw
  rw [Real.circleAverage, smul_eq_mul] at havg
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (poissonKernel 0 (ρ : ℂ) • fun _ : ℂ ↦ (1 : ℝ)) (circleMap 0 1 θ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [poissonKernel_def, circleMap]
  rw [hcongr] at havg
  exact (inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne').mp havg |>.trans (mul_one _)

private lemma exp_mobius_angle_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ψ : ℝ) :
    Complex.exp
      (((∫ t in (0 : ℝ)..ψ,
        (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
  let k : ℝ → ℝ := fun t ↦ (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let θ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (norm_exp_sub_real_ne_zero hρ0 hρ1 t))
    exact ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm.pow 2
  let G : ℝ → ℂ := fun s ↦
    Complex.exp (-((θ s : ℂ) * Complex.I)) *
      ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hθ : HasDerivAt θ (k s) s :=
      intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
        (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt
    have hθc : HasDerivAt (fun t : ℝ ↦ (θ t : ℂ)) (k s : ℂ) s := hθ.ofReal_comp
    have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((θ t : ℂ) * Complex.I)))
        (Complex.exp (-((θ s : ℂ) * Complex.I)) * (-((k s : ℂ) * Complex.I))) s :=
      ((hθc.mul_const Complex.I).neg).cexp
    have hexps : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
    have hnum : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ))
        (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := hexps.sub_const _
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (-((ρ : ℂ) * (Complex.exp ((s : ℂ) * Complex.I) * Complex.I))) s := by
      simpa using (hexps.const_mul (ρ : ℂ)).const_sub 1
    have hden_ne : 1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ≠ 0 :=
      one_sub_real_mul_exp_ne_zero hρ0 hρ1 s
    have hnum_ne : Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ) ≠ 0 :=
      norm_exp_sub_real_ne_zero hρ0 hρ1 s
    have hprod := hexp1.mul (hnum.div hden hden_ne)
    convert hprod using 1
    simp only [Pi.div_apply]
    have hnorm_sq : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (Complex.exp (-(s : ℂ) * Complex.I) - (ρ : ℂ)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      congr 1
      rw [map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_mul]
    have hnorm_sq' : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp ((s : ℂ) * Complex.I) =
        (Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
      rw [hnorm_sq, mul_assoc]
      congr 1
      rw [sub_mul, ← Complex.exp_add]
      have : -(s : ℂ) * Complex.I + (s : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
    have hne_sq : ((‖Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)‖ : ℂ) ^ 2) ≠ 0 := by
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnum_ne))
    have h1 : (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
        (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
        (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) /
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ^ 2 := by
      have hk_mul : (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
          (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
          (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) := by
        rw [← hnorm_sq', ← mul_assoc]
        congr 1
        simp only [k, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow]
        exact div_mul_cancel₀ _ hne_sq
      rw [eq_div_iff (pow_ne_zero 2 hden_ne)]
      calc
        (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) *
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) ^ 2
            = (k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) *
                (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) := by
              field_simp [hden_ne]
        _ = (1 - (ρ : ℂ) ^ 2) * Complex.exp ((s : ℂ) * Complex.I) := hk_mul
    have hrearr :
        Complex.exp (-((θ s : ℂ) * Complex.I)) * -((k s : ℂ) * Complex.I) *
          ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) =
        -(Complex.exp (-((θ s : ℂ) * Complex.I)) * Complex.I *
          ((k s : ℂ) * ((Complex.exp ((s : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))))) := by ring
    rw [hrearr, h1]
    field_simp [hden_ne]
    ring
  have hG_const : G ψ = G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hG_deriv s).differentiableAt)
      (fun s ↦ (hG_deriv s).deriv) ψ 0
  have hG0 : G 0 = 1 := by
    have h1ρ : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - ρ = 0 := by exact_mod_cast h
      linarith
    simp [G, θ, h1ρ]
  rw [hG0] at hG_const
  calc
    Complex.exp ((θ ψ : ℂ) * Complex.I)
        = Complex.exp ((θ ψ : ℂ) * Complex.I) * G ψ := by rw [hG_const, mul_one]
    _ = (Complex.exp ((θ ψ : ℂ) * Complex.I) * Complex.exp (-((θ ψ : ℂ) * Complex.I))) *
          ((Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
            (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) := by
          simp only [G, mul_assoc]
    _ = (Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)) /
          (1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma mobius_ball_maps_into_unit_ball {ρ r₂ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    ∃ R₁ > (1 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) R₁,
      1 + (ρ : ℂ) * z ≠ 0 ∧
      ‖(r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z))‖ < 1 := by
  let φ : ℂ → ℂ := fun z ↦ (r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z))
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 + (ρ : ℂ) * z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hnorm := norm_sub_norm_le (1 : ℂ) (-((ρ : ℂ) * z))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ0] at hnorm
    exact norm_pos_iff.mp (by nlinarith)
  have hnorm_lt : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ z‖ < 1 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hden := hden_ne z hz
    have hid : ‖1 + (ρ : ℂ) * z‖ ^ 2 - ‖z + (ρ : ℂ)‖ ^ 2 = (1 - ρ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have h := Complex.norm_one_sub_star_mul_sq_sub_norm_sub_sq (-(ρ : ℂ)) z
      simpa [Complex.norm_real, Real.norm_of_nonneg hρ0, sub_neg_eq_add, neg_mul] using h
    have hle1 : ‖(z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
      have hsq : ‖z + (ρ : ℂ)‖ ^ 2 ≤ ‖1 + (ρ : ℂ) * z‖ ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - ρ ^ 2 by nlinarith)
          (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
      nlinarith [norm_nonneg (z + (ρ : ℂ)), norm_nonneg (1 + (ρ : ℂ) * z)]
    rw [show φ z = (r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)) from rfl,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂0.le]
    nlinarith
  let U : Set ℂ := {z | 1 + (ρ : ℂ) * z ≠ 0 ∧ ‖φ z‖ < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | 1 + (ρ : ℂ) * z ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hcont : ContinuousOn φ {z : ℂ | 1 + (ρ : ℂ) * z ≠ 0} :=
      continuousOn_const.mul ((continuousOn_id.add continuousOn_const).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun _ hz ↦ hz)
    simpa [U, Set.inter_def] using hcont.norm.isOpen_inter_preimage h1 isOpen_Iio
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open
    fun z hz ↦ ⟨hden_ne z hz, hnorm_lt z hz⟩
  refine ⟨1 + ε, by linarith, fun z hz ↦ hsub ?_⟩
  rw [thickening_closedBall hε zero_le_one, add_comm]
  exact hz

private lemma rpow_norm_le_poisson_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {p r₁ r₂ : ℝ} (hp : 0 < p) (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < 1) (α : ℝ) :
    ‖f ((r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p ≤
      (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((1 - (r₁ / r₂) ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - ((r₁ / r₂ : ℝ) : ℂ)‖ ^ 2) *
          ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ p := by
  have hr₂0 : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  let ρ : ℝ := r₁ / r₂
  have hρ0 : 0 ≤ ρ := div_nonneg hr₁ hr₂0.le
  have hρ1 : ρ < 1 := (div_lt_one hr₂0).mpr h12
  obtain ⟨R₁, hR₁, hR₁_prop⟩ := mobius_ball_maps_into_unit_ball hρ0 hρ1 hr₂0 hr₂
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  let M : ℂ → ℂ := fun z ↦ u * ((r₂ : ℂ) * ((z + (ρ : ℂ)) / (1 + (ρ : ℂ) * z)))
  let g : ℂ → ℂ := fun z ↦ f (M z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R₁) := by
    have hM_diff : DifferentiableOn ℂ M (Metric.ball (0 : ℂ) R₁) :=
      (differentiableOn_const u).mul ((differentiableOn_const (r₂ : ℂ)).mul
        ((differentiableOn_id.add (differentiableOn_const _)).div
          ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
          fun z hz ↦ (hR₁_prop z hz).1))
    refine hf.comp hM_diff fun z hz ↦ ?_
    rw [mem_ball_zero_iff]
    dsimp only [M]
    rw [norm_mul, hu_norm, one_mul]
    exact (hR₁_prop z hz).2
  have hg0 : g 0 = f ((r₁ : ℂ) * u) := by
    simp only [g, M, zero_add, mul_zero, add_zero, div_one, ρ]
    congr 1
    have hr₂c : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂0.ne'
    rw [Complex.ofReal_div]
    field_simp [hr₂c]
  have hmean := rpow_norm_le_circleAverage hg_diff zero_lt_one hR₁ hp
  rw [hg0, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hmean
  let k : ℝ → ℝ := fun t ↦ (1 - ρ ^ 2) / ‖Complex.exp ((t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let θ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, k t
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (norm_exp_sub_real_ne_zero hρ0 hρ1 t))
    exact ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm.pow 2
  let H : ℝ → ℝ := fun t ↦ ‖g (Complex.exp ((t : ℂ) * Complex.I))‖ ^ p
  have hH_cont : Continuous H := by
    have hcirc : Continuous (fun t : ℝ ↦ g (Complex.exp ((t : ℂ) * Complex.I))) :=
      hg_diff.continuousOn.comp_continuous
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ by
          rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]
          exact hR₁
    exact (continuous_norm.comp hcirc).rpow_const fun _ ↦ Or.inr hp.le
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := θ) (f' := k) (g := H) (a := 0) (b := 2 * Real.pi)
    (fun s _ ↦ intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
      (hk_cont.stronglyMeasurableAtFilter _ _) hk_cont.continuousAt)
    hk_cont.continuousOn hH_cont
  rw [show θ 0 = 0 from intervalIntegral.integral_same,
    show θ (2 * Real.pi) = 2 * Real.pi from integral_poissonKernel_unit hρ0 hρ1] at hsub
  have hcomp : ∀ ψ : ℝ, H (θ ψ) =
      ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ p := by
    intro ψ
    simp only [H, g, M, u, θ]
    rw [exp_mobius_angle_eq hρ0 hρ1 ψ]
    have hden_ne : 1 - (ρ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ≠ 0 :=
      one_sub_real_mul_exp_ne_zero hρ0 hρ1 ψ
    have h1ρ : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
      have : 1 - ρ ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    let w : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
    have hden_ne' : 1 - (ρ : ℂ) * w ≠ 0 := hden_ne
    have hnum_eq : (w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ) =
        ((1 - (ρ : ℂ) ^ 2) * w) / (1 - (ρ : ℂ) * w) := by
      rw [div_add' _ _ _ hden_ne']
      congr 1; ring
    have hden_eq : 1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w)) =
        (1 - (ρ : ℂ) ^ 2) / (1 - (ρ : ℂ) * w) := by
      rw [mul_div_assoc', one_add_div hden_ne']
      congr 1; ring
    have halg : ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ)) /
        (1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w))) = w := by
      rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden_ne', mul_div_cancel_left₀ _ h1ρ]
    change ‖f (Complex.exp ((α : ℂ) * Complex.I) *
      ((r₂ : ℂ) * (((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w) + (ρ : ℂ)) /
        (1 + (ρ : ℂ) * ((w - (ρ : ℂ)) / (1 - (ρ : ℂ) * w))))))‖ ^ p = _
    rw [halg]
    dsimp only [w]
    congr 3
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  refine hmean.trans_eq ?_
  congr 1
  calc
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖g (0 + ((1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p
        = ∫ t in (0 : ℝ)..(2 * Real.pi), H t := by
          simp only [H, zero_add, Complex.ofReal_one, one_mul]
    _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi), k ψ * H (θ ψ) := by
          rw [← hsub]
          refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
          simp only [Function.comp_apply, mul_comm]
    _ = ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          k ψ * ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ p :=
          intervalIntegral.integral_congr fun ψ _ ↦ by rw [hcomp ψ]

/-- **Hardy's monotonicity theorem**: for any function `f` holomorphic on the open unit disc and
`0 < p < ∞`, the circular $L^p$ integral mean `Complex.diskCircleMeanRpow p r f` is nondecreasing
in `r ∈ [0, 1)`. -/
theorem diskCircleMeanRpow_mono {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {p r₁ r₂ : ℝ} (hp : 0 < p) (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.diskCircleMeanRpow p r₁ f ≤ Complex.diskCircleMeanRpow p r₂ f := by
  rcases h12.eq_or_lt with rfl | h12lt
  · exact le_rfl
  have hr₂0 : 0 < r₂ := lt_of_le_of_lt hr₁ h12lt
  let ρ : ℝ := r₁ / r₂
  have hρ0 : 0 ≤ ρ := div_nonneg hr₁ hr₂0.le
  have hρ1 : ρ < 1 := (div_lt_one hr₂0).mpr h12lt
  have hcont_r : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Continuous (fun θ : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := by
    intro r hr0 hr1
    have hc : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
      hf.continuousOn.comp_continuous
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)))
        fun θ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr1
    exact (continuous_norm.comp hc).rpow_const fun _ ↦ Or.inr hp.le
  have hmean_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Complex.diskCircleMeanRpow p r f = ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := by
    intro r hr0 hr1
    rw [Complex.diskCircleMeanRpow_def,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      ofReal_integral_eq_lintegral_ofReal (hcont_r r hr0 hr1).integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) p)]
  rw [hmean_eq r₁ hr₁ (h12lt.trans hr₂), hmean_eq r₂ hr₂0.le hr₂]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  let K : ℝ → ℝ := fun ψ ↦ (1 - ρ ^ 2) / ‖Complex.exp ((ψ : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2
  let F : ℝ → ℝ → ℝ := fun α ψ ↦
    K ψ * ‖f ((r₂ : ℂ) * Complex.exp (((α + ψ : ℝ) : ℂ) * Complex.I))‖ ^ p
  have hK_cont : Continuous K := by
    refine continuous_const.div ?_ fun t ↦ pow_ne_zero 2
      (norm_ne_zero_iff.mpr (norm_exp_sub_real_ne_zero hρ0 hρ1 t))
    exact ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).norm.pow 2
  have hF_cont : Continuous (fun q : ℝ × ℝ ↦ F q.1 q.2) :=
    (hK_cont.comp continuous_snd).mul
      ((hcont_r r₂ hr₂0.le hr₂).comp (continuous_fst.add continuous_snd))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hstep1 : ∫ α in (0 : ℝ)..(2 * Real.pi),
      ‖f ((r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p ≤
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F α ψ := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hcont_r r₁ hr₁ (h12lt.trans hr₂)).intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 _))
        |>.intervalIntegrable 0 (2 * Real.pi))
      fun α _ ↦ rpow_norm_le_poisson_integral hf hp hr₁ h12lt hr₂ α
  have hswap : ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), F α ψ =
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), F α ψ := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_integral_swap hF_int
  have hper : Function.Periodic
      (fun t : ℝ ↦ ‖f ((r₂ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p) (2 * Real.pi) := by
    intro t
    have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      simp [Complex.exp_two_pi_mul_I]
    simp only [hexp]
  have hinner : ∀ ψ : ℝ,
      ∫ α in (0 : ℝ)..(2 * Real.pi), F α ψ =
        K ψ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p := by
    intro ψ
    simp only [F, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_right
      (fun t ↦ ‖f ((r₂ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ ^ p) ψ]
    have hp_eq := hper.intervalIntegral_add_eq ψ 0
    rw [zero_add, add_comm (2 * Real.pi) ψ]
    simpa only [zero_add, add_zero] using hp_eq
  calc
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p
        ≤ (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
            (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), F α ψ :=
          mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), F α ψ) := by
          rw [intervalIntegral.integral_const_mul, hswap]
    _ = (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
          ((∫ ψ in (0 : ℝ)..(2 * Real.pi), K ψ) *
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              ‖f ((r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p)) := by
          congr 2
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun ψ _ ↦ hinner ψ
    _ = (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r₂ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ^ p := by
          rw [integral_poissonKernel_unit hρ0 hρ1, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-! ### 3. Area Mean-Value Inequality, Radial Maximal Bound, and Derivative Bound -/

private lemma measurable_indicator_of_continuousOn_isOpen {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s : Set α} {g : α → β} (hs : IsOpen s) (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  classical
  refine measurable_of_isOpen fun t ht ↦ ?_
  have hpre : s.indicator g ⁻¹' t = (s ∩ g ⁻¹' t) ∪ (sᶜ ∩ if (0 : β) ∈ t then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hs ht).measurableSet.union (hs.measurableSet.compl.inter ?_)
  split_ifs <;> simp

private lemma setLIntegral_add_right_eq {s : Set ℝ} (c : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in (fun y ↦ y + c) ⁻¹' s, g (x + c) = ∫⁻ y in s, g y :=
  (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight c) g s

private lemma setLIntegral_add_left_eq {s : Set ℂ} (c : ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ x in (fun y ↦ c + y) ⁻¹' s, g (c + x) = ∫⁻ y in s, g y :=
  (measurePreserving_add_left volume c).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft c) g s

private lemma setLIntegral_Ioc_add_right (a b c : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioc a b, g (x + c) = ∫⁻ y in Set.Ioc (a + c) (b + c), g y := by
  have hpre : (fun y : ℝ ↦ y + c) ⁻¹' Set.Ioc (a + c) (b + c) = Set.Ioc a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [← hpre, setLIntegral_add_right_eq]

private lemma lintegral_Ioo_neg_pi_pi_eq_Ioc_two_pi {g : ℝ → ℝ≥0∞}
    (hg : Function.Periodic g (2 * Real.pi)) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ = ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), g θ := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hsplit1 : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
  have hsplit2 : Set.Ioc 0 (2 * Real.pi) = Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  rw [hsplit1, hsplit2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
  congr 1
  calc
    ∫⁻ θ in Set.Ioc (-Real.pi) 0, g θ
        = ∫⁻ θ in Set.Ioc (-Real.pi) 0, g (θ + 2 * Real.pi) :=
          setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (hg θ).symm
    _ = ∫⁻ y in Set.Ioc (-Real.pi + 2 * Real.pi) (0 + 2 * Real.pi), g y :=
          setLIntegral_Ioc_add_right _ _ _ _
    _ = ∫⁻ y in Set.Ioc Real.pi (2 * Real.pi), g y := by
          rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add]

private lemma polarCoord_symm_eq_exp (s θ : ℝ) :
    Complex.polarCoord.symm (s, θ) = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma lintegral_ball_zero_polar {R : ℝ} (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, g z =
      ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hcont_pc : Continuous Complex.polarCoord.symm :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
  have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
      (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul
      ((hg.indicator measurableSet_ball).comp hcont_pc.measurable)
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
  have hsplit : ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal s • (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm (s, θ)) =
      ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs0 : 0 < s
    · by_cases hsR : s < R
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0),
          Set.indicator_of_mem (show s ∈ Set.Ioo 0 R from ⟨hs0, hsR⟩)]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        rw [polarCoord_symm_eq_exp, smul_eq_mul, Set.indicator_of_mem]
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hsR
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0),
          Set.indicator_of_notMem (show s ∉ Set.Ioo 0 R from fun h ↦ hsR h.2)]
        have hzero : ∀ θ : ℝ, (Metric.ball (0 : ℂ) R).indicator g
            (Complex.polarCoord.symm (s, θ)) = 0 := fun θ ↦ by
          rw [polarCoord_symm_eq_exp, Set.indicator_of_notMem]
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hsR
        simp_rw [hzero, smul_zero, lintegral_zero]
    · simp only [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs0),
        Set.indicator_of_notMem (show s ∉ Set.Ioo 0 R from fun h ↦ hs0 h.1)]
  rw [hsplit]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  congr 1
  refine lintegral_Ioo_neg_pi_pi_eq_Ioc_two_pi fun θ ↦ ?_
  have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  simp only [hexp]

private lemma setLIntegral_Ioo_id {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ s in Set.Ioo (0 : ℝ) a, ENNReal.ofReal s = ENNReal.ofReal (a ^ 2 / 2) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s) (Set.Ioo 0 a) volume :=
    continuous_id.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hs.1.le),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha, integral_id]
  congr 1; ring

private lemma area_mean_value_le {f : ℂ → ℂ} {c : ℂ} {τ R₁ p : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R₁))
    (hτ0 : 0 < τ) (hτR₁ : τ < R₁) (hp : 0 < p) :
    ENNReal.ofReal (‖f c‖ ^ p) ≤ ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
      ∫⁻ z in Metric.ball c τ, ENNReal.ofReal (‖f z‖ ^ p) := by
  have hcont : ContinuousOn (fun w : ℂ ↦ ENNReal.ofReal (‖f (c + w)‖ ^ p)) (Metric.ball 0 τ) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine (continuous_norm.comp_continuousOn ?_).rpow_const fun _ _ ↦ Or.inr hp.le
    refine hf.continuousOn.comp (continuousOn_const.add continuousOn_id) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.mp hz).trans hτR₁
  have hg_meas : Measurable (fun z : ℂ ↦ (Metric.ball (0 : ℂ) τ).indicator
      (fun w ↦ ENNReal.ofReal (‖f (c + w)‖ ^ p)) z) :=
    measurable_indicator_of_continuousOn_isOpen isOpen_ball hcont
  have hshift : ∫⁻ z in Metric.ball c τ, ENNReal.ofReal (‖f z‖ ^ p) =
      ∫⁻ w in Metric.ball (0 : ℂ) τ,
        (Metric.ball (0 : ℂ) τ).indicator (fun z ↦ ENNReal.ofReal (‖f (c + z)‖ ^ p)) w := by
    have hpre : (fun w : ℂ ↦ c + w) ⁻¹' Metric.ball c τ = Metric.ball (0 : ℂ) τ := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [← setLIntegral_add_left_eq c, hpre]
    exact setLIntegral_congr_fun measurableSet_ball fun w hw ↦
      (Set.indicator_of_mem hw (fun z ↦ ENNReal.ofReal (‖f (c + z)‖ ^ p))).symm
  rw [hshift, lintegral_ball_zero_polar _ hg_meas]
  have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) τ,
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖f c‖ ^ p) ≤
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (Metric.ball (0 : ℂ) τ).indicator (fun z ↦ ENNReal.ofReal (‖f (c + z)‖ ^ p))
            ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro s hs
    have havg := rpow_norm_le_circleAverage hf hs.1 (hs.2.trans hτR₁) hp
    have hcont_θ : Continuous (fun θ : ℝ ↦
        ‖f (c + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) := by
      have hc : Continuous (fun θ : ℝ ↦
          f (c + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hf.continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))))
          fun θ ↦ by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I,
              mul_one]
            exact hs.2.trans hτR₁
      exact (continuous_norm.comp hc).rpow_const fun _ ↦ Or.inr hp.le
    have hle_real : 2 * Real.pi * ‖f c‖ ^ p ≤
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖f (c + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
      have h1 := mul_le_mul_of_nonneg_left havg Real.two_pi_pos.le
      rwa [mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at h1
    rw [← ENNReal.ofReal_mul Real.two_pi_pos.le]
    refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [Set.indicator_of_mem]
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hs.2
  have hge : ENNReal.ofReal (Real.pi * τ ^ 2) * ENNReal.ofReal (‖f c‖ ^ p) ≤
      ∫⁻ s in Set.Ioo (0 : ℝ) τ, ENNReal.ofReal s *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          (Metric.ball (0 : ℂ) τ).indicator (fun z ↦ ENNReal.ofReal (‖f (c + z)‖ ^ p))
            ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    calc
      ENNReal.ofReal (Real.pi * τ ^ 2) * ENNReal.ofReal (‖f c‖ ^ p)
          = (ENNReal.ofReal (τ ^ 2 / 2) * ENNReal.ofReal (2 * Real.pi)) *
              ENNReal.ofReal (‖f c‖ ^ p) := by
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ = (∫⁻ s in Set.Ioo (0 : ℝ) τ, ENNReal.ofReal s) *
            (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖f c‖ ^ p)) := by
            rw [setLIntegral_Ioo_id hτ0.le, mul_assoc]
      _ = ∫⁻ s in Set.Ioo (0 : ℝ) τ,
            ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖f c‖ ^ p)) := by
            rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun s hs ↦
            mul_le_mul_right (hinner s hs) _
  have hpiτ : 0 < Real.pi * τ ^ 2 := by positivity
  calc
    ENNReal.ofReal (‖f c‖ ^ p)
        = ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            (ENNReal.ofReal (Real.pi * τ ^ 2) * ENNReal.ofReal (‖f c‖ ^ p)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpiτ.le),
            inv_mul_cancel₀ hpiτ.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right hge _

private lemma volume_angle_near_circle_le {r s δ : ℝ} (hr : 1 / 2 < r) (hs : 1 / 4 < s)
    (hδ : 0 < δ) (φ : ℝ) :
    volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
      ‖(s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < δ} ≤
      ENNReal.ofReal (2 * Real.pi * Real.sqrt 2 * δ) := by
  have hnorm_sq : ∀ θ : ℝ,
      ‖(s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (s - r) ^ 2 + 4 * s * r * Real.sin ((θ - φ) / 2) ^ 2 := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, add_zero]
    have hcos := Real.cos_sub θ φ
    have hhalf : Real.sin ((θ - φ) / 2) ^ 2 = (1 - Real.cos (θ - φ)) / 2 := by
      have h := Real.cos_two_mul ((θ - φ) / 2)
      rw [show 2 * ((θ - φ) / 2) = θ - φ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq ((θ - φ) / 2)
      linarith
    have hsc1 := Real.sin_sq_add_cos_sq φ
    have hsc2 := Real.sin_sq_add_cos_sq θ
    rw [hhalf, hcos]
    linear_combination s ^ 2 * hsc1 + r ^ 2 * hsc2
  have hsub : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
      ‖(s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < δ} ⊆
      {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
        |Real.sin ((θ - φ) / 2)| < Real.sqrt 2 * δ} := by
    intro θ ⟨hθ, hlt⟩
    refine ⟨hθ, ?_⟩
    have hsq : (s - r) ^ 2 + 4 * s * r * Real.sin ((θ - φ) / 2) ^ 2 < δ ^ 2 := by
      rw [← hnorm_sq θ]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have h4sr : (1 / 2 : ℝ) < 4 * s * r := by nlinarith
    have hsin_sq : Real.sin ((θ - φ) / 2) ^ 2 < 2 * δ ^ 2 := by
      have : (1 / 2 : ℝ) * Real.sin ((θ - φ) / 2) ^ 2 ≤
          4 * s * r * Real.sin ((θ - φ) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right h4sr.le (sq_nonneg _)
      nlinarith [sq_nonneg (s - r)]
    have hsqrt : |Real.sin ((θ - φ) / 2)| ^ 2 < (Real.sqrt 2 * δ) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      exact hsin_sq
    nlinarith [abs_nonneg (Real.sin ((θ - φ) / 2)), mul_nonneg (Real.sqrt_nonneg 2) hδ.le]
  refine (measure_mono hsub).trans ?_
  let ind : ℝ → ℝ≥0∞ := fun t ↦ Set.indicator {u : ℝ | |Real.sin (u / 2)| < Real.sqrt 2 * δ}
    (fun _ ↦ 1) t
  have hind_per : Function.Periodic ind (2 * Real.pi) := by
    intro t
    have hsin : |Real.sin ((t + 2 * Real.pi) / 2)| = |Real.sin (t / 2)| := by
      rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
    simp [ind, Set.indicator, hsin]
  have hmeas_shift : MeasurableSet {θ : ℝ | |Real.sin ((θ - φ) / 2)| < Real.sqrt 2 * δ} :=
    isOpen_lt (continuous_abs.comp (Real.continuous_sin.comp
      ((continuous_id.sub continuous_const).div_const 2))) continuous_const |>.measurableSet
  have hvol_eq : volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
      |Real.sin ((θ - φ) / 2)| < Real.sqrt 2 * δ} =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ind (θ - φ) := by
    change volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ∩
      {θ : ℝ | |Real.sin ((θ - φ) / 2)| < Real.sqrt 2 * δ}) = _
    rw [← lintegral_indicator_one (measurableSet_Ioc.inter hmeas_shift),
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun θ ↦ ?_
    by_cases h1 : θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) <;>
      by_cases h2 : |Real.sin ((θ - φ) / 2)| < Real.sqrt 2 * δ <;> simp [ind, h1, h2]
  rw [hvol_eq]
  have hshift_eq : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ind (θ - φ) =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ind θ := by
    have hstep1 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ind (θ - φ) =
        ∫⁻ t in Set.Ioc (-φ) (2 * Real.pi - φ), ind t := by
      have h := setLIntegral_Ioc_add_right 0 (2 * Real.pi) (-φ) ind
      simpa only [zero_add, sub_eq_add_neg] using h
    rw [hstep1]
    let k : ℤ := ⌊φ / (2 * Real.pi)⌋
    have hper_k : ∀ t : ℝ, ind (t + (k : ℝ) * (2 * Real.pi)) = ind t := fun t ↦ by
      simpa only [zsmul_eq_mul] using hind_per.int_mul k t
    let a : ℝ := (k : ℝ) * (2 * Real.pi) - φ
    have ha_le : a ≤ 0 := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (φ / (2 * Real.pi)))
      linarith
    have ha_gt : -(2 * Real.pi) < a := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
      linarith
    have heq_a : ∫⁻ t in Set.Ioc (-φ) (2 * Real.pi - φ), ind t =
        ∫⁻ t in Set.Ioc a (a + 2 * Real.pi), ind t := by
      calc
        ∫⁻ t in Set.Ioc (-φ) (2 * Real.pi - φ), ind t
            = ∫⁻ t in Set.Ioc (-φ) (2 * Real.pi - φ), ind (t + (k : ℝ) * (2 * Real.pi)) :=
              setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (hper_k t).symm
        _ = ∫⁻ y in Set.Ioc (-φ + (k : ℝ) * (2 * Real.pi))
              (2 * Real.pi - φ + (k : ℝ) * (2 * Real.pi)), ind y :=
              setLIntegral_Ioc_add_right _ _ _ _
        _ = ∫⁻ y in Set.Ioc a (a + 2 * Real.pi), ind y := by
              rw [show -φ + (k : ℝ) * (2 * Real.pi) = a by simp only [a]; ring,
                show 2 * Real.pi - φ + (k : ℝ) * (2 * Real.pi) = a + 2 * Real.pi by
                  simp only [a]; ring]
    rw [heq_a]
    have hsp1 : Set.Ioc a (a + 2 * Real.pi) = Set.Ioc a 0 ∪ Set.Ioc 0 (a + 2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc ha_le (by linarith)).symm
    have hsp2 : Set.Ioc 0 (2 * Real.pi) = Set.Ioc 0 (a + 2 * Real.pi) ∪
        Set.Ioc (a + 2 * Real.pi) (2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [hsp1, hsp2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
    congr 1
    calc
      ∫⁻ t in Set.Ioc a 0, ind t
          = ∫⁻ t in Set.Ioc a 0, ind (t + 2 * Real.pi) :=
            setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (hind_per t).symm
      _ = ∫⁻ y in Set.Ioc (a + 2 * Real.pi) (0 + 2 * Real.pi), ind y :=
            setLIntegral_Ioc_add_right _ _ _ _
      _ = ∫⁻ y in Set.Ioc (a + 2 * Real.pi) (2 * Real.pi), ind y := by rw [zero_add]
  rw [hshift_eq, ← lintegral_Ioo_neg_pi_pi_eq_Ioc_two_pi hind_per]
  have hsub2 : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ind θ ≤
      ∫⁻ θ in Set.Ioo (-(Real.pi * Real.sqrt 2 * δ)) (Real.pi * Real.sqrt 2 * δ), (1 : ℝ≥0∞) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hsin : |Real.sin (θ / 2)| < Real.sqrt 2 * δ
      · have hle_sin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
          have habs2 : |(2 : ℝ)| = 2 := by norm_num
          have hhalf : |θ / 2| ≤ Real.pi / 2 := by
            rw [abs_div, habs2]
            have : |θ| < Real.pi := abs_lt.mpr hθ
            linarith
          have hj := Real.mul_le_sin (abs_nonneg (θ / 2)) hhalf
          have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
            rcases le_total 0 (θ / 2) with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
                (by linarith [hθ.2]))]
            · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
                (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [hθ.1]))]
          rw [hsin_abs, abs_div, habs2] at hj
          calc |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) := by ring
            _ ≤ |Real.sin (θ / 2)| := hj
        have hθ_bd : |θ| < Real.pi * Real.sqrt 2 * δ := by
          have h2 := (div_lt_iff₀ Real.pi_pos).mp (lt_of_le_of_lt hle_sin hsin)
          linarith
        have hmem : θ ∈ Set.Ioo (-(Real.pi * Real.sqrt 2 * δ)) (Real.pi * Real.sqrt 2 * δ) :=
          abs_lt.mp hθ_bd
        simp [ind, hθ, hsin, hmem]
      · simp [ind, hθ, hsin]
    · simp [hθ]
  refine hsub2.trans_eq ?_
  rw [setLIntegral_one, Real.volume_Ioo]
  congr 1; ring

private lemma lintegral_ball_average_le {p : ℝ} (hp : 0 < p) :
    ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ {r τ : ℝ}, 0 ≤ r → r < 1 → (1 - r) / 8 ≤ τ → 2 * τ ≤ (1 - r) / 2 →
        ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
              ENNReal.ofReal (‖f z‖ ^ p)) ≤
          ENNReal.ofReal (512 * Real.pi) *
            Complex.diskCircleMeanRpow p ((1 + r) / 2) f := by
  intro f hf r τ hr0 hr1 hτ_lo hτ_hi
  have hτ0 : 0 < τ := by linarith
  let R : ℝ := (1 + r) / 2
  have hR0 : 0 < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  have hrR : r + 2 * τ ≤ R := by simp only [R]; linarith
  let g : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) R).indicator (fun z ↦ ENNReal.ofReal (‖f z‖ ^ p))
  have hg_meas : Measurable g := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ p)) (Metric.ball (0 : ℂ) R) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((continuous_norm.comp_continuousOn
          (hf.continuousOn.mono (Metric.ball_subset_ball hR1.le))).rpow_const
            fun _ _ ↦ Or.inr hp.le)
    exact measurable_indicator_of_continuousOn_isOpen isOpen_ball hcont
  let E : Set (ℝ × ℂ) := {q | ‖q.2 - (r : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I)‖ < 2 * τ}
  have hE_meas : MeasurableSet E :=
    isOpen_lt
      (continuous_norm.comp (continuous_snd.sub (continuous_const.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
          continuous_const)))))
      continuous_const |>.measurableSet
  have hsub_R : ∀ θ : ℝ,
      Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ) ⊆
        Metric.ball (0 : ℂ) R := by
    intro θ z hz
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri := norm_le_norm_sub_add z ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
      mul_one] at htri
    linarith
  have hswap : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
        ENNReal.ofReal (‖f z‖ ^ p) =
      ∫⁻ z in Metric.ball (0 : ℂ) R,
        g z * volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
          ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} := by
    let F : ℝ → ℂ → ℝ≥0∞ := fun θ z ↦ E.indicator (fun q ↦ g q.2) (θ, z)
    have hF_meas : Measurable (Function.uncurry F) :=
      (hg_meas.comp measurable_snd).indicator hE_meas
    have hlhs : ∀ θ : ℝ,
        ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
          ENNReal.ofReal (‖f z‖ ^ p) = ∫⁻ z in Metric.ball (0 : ℂ) R, F θ z := by
      intro θ
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ)
      · have hzR : z ∈ Metric.ball (0 : ℂ) R := hsub_R θ hz
        have hq : (θ, z) ∈ E := by simpa [E, Metric.mem_ball, dist_eq_norm] using hz
        simp [F, g, hz, hzR, hq]
      · have hq : (θ, z) ∉ E := by simpa [E, Metric.mem_ball, dist_eq_norm] using hz
        by_cases hzR : z ∈ Metric.ball (0 : ℂ) R <;> simp [F, hz, hzR, hq]
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
            ENNReal.ofReal (‖f z‖ ^ p)
          = ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ z in Metric.ball (0 : ℂ) R, F θ z :=
            setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ hlhs θ
      _ = ∫⁻ z in Metric.ball (0 : ℂ) R, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F θ z :=
            lintegral_lintegral_swap hF_meas.aemeasurable
      _ = _ := by
            refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
            have hEz : MeasurableSet {θ : ℝ | (θ, z) ∈ E} :=
              hE_meas.preimage (measurable_id.prodMk measurable_const)
            calc
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F θ z
                  = ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                      {θ | (θ, z) ∈ E}.indicator (fun _ ↦ g z) θ :=
                    setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
                      by_cases h : (θ, z) ∈ E <;> simp [F, h]
              _ = g z * volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
                    ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} := by
                    rw [lintegral_indicator hEz, setLIntegral_const, Measure.restrict_apply hEz,
                      Set.inter_comm]
                    rfl
  rw [hswap]
  by_cases hr_half : r ≤ 1 / 2
  · have hvol_le : ∀ z : ℂ,
        volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
          ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} ≤
          ENNReal.ofReal (2 * Real.pi) := fun z ↦
      (measure_mono (show {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
          ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} ⊆
          Set.Ioc (0 : ℝ) (2 * Real.pi) from fun _ h ↦ h.1)).trans_eq
        (by rw [Real.volume_Ioc, sub_zero])
    have hball_bd : ∫⁻ z in Metric.ball (0 : ℂ) R, g z ≤
        ENNReal.ofReal (Real.pi * R ^ 2) * Complex.diskCircleMeanRpow p R f := by
      rw [lintegral_ball_zero_polar g hg_meas]
      have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) R,
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
            ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f := by
        intro s hs
        have heq : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p s f := by
          rw [Complex.diskCircleMeanRpow_def, ← mul_assoc,
            ← ENNReal.ofReal_mul Real.two_pi_pos.le,
            mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          dsimp only [g]
          rw [Set.indicator_of_mem]
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hs.2
        rw [heq]
        exact mul_le_mul_right (diskCircleMeanRpow_mono hf hp hs.1.le hs.2.le hR1) _
      calc
        ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            ≤ ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s *
                (ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f) :=
              setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_mul_right (hinner s hs) _
        _ = (∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s) *
              (ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f) :=
              lintegral_mul_const _ ENNReal.measurable_ofReal
        _ = ENNReal.ofReal (Real.pi * R ^ 2) * Complex.diskCircleMeanRpow p R f := by
              rw [setLIntegral_Ioo_id hR0.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
    have hconst : (Real.pi * τ ^ 2)⁻¹ * (2 * Real.pi) * (Real.pi * R ^ 2) ≤ 512 * Real.pi := by
      have hR_le1 : R ^ 2 ≤ 1 := by nlinarith
      have hτ_sq : (1 / 256 : ℝ) ≤ τ ^ 2 := by nlinarith
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : (Real.pi * τ ^ 2)⁻¹ * (2 * Real.pi) * (Real.pi * R ^ 2) =
          2 * Real.pi * R ^ 2 / τ ^ 2 := by field_simp [hpi.ne', hτ0.ne']
      rw [h1, div_le_iff₀ (sq_pos_of_pos hτ0)]
      nlinarith
    calc
      ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          ∫⁻ z in Metric.ball (0 : ℂ) R,
            g z * volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
              ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ}
          ≤ ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
              ∫⁻ z in Metric.ball (0 : ℂ) R, g z * ENNReal.ofReal (2 * Real.pi) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_ball fun z _ ↦
              mul_le_mul_right (hvol_le z) _) _
      _ = ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ * ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ z in Metric.ball (0 : ℂ) R, g z := by
            rw [lintegral_mul_const _ hg_meas, mul_comm (∫⁻ z in Metric.ball (0 : ℂ) R, g z),
              mul_assoc]
      _ ≤ ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ * ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (Real.pi * R ^ 2) * Complex.diskCircleMeanRpow p R f) :=
            mul_le_mul_right hball_bd _
      _ = ENNReal.ofReal ((Real.pi * τ ^ 2)⁻¹ * (2 * Real.pi) * (Real.pi * R ^ 2)) *
            Complex.diskCircleMeanRpow p R f := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (512 * Real.pi) * Complex.diskCircleMeanRpow p R f :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _
  · push Not at hr_half
    have hlo_gt : (1 / 4 : ℝ) < r - 2 * τ := by linarith
    let A : Set ℂ := Metric.ball (0 : ℂ) R \ Metric.closedBall (0 : ℂ) (r - 2 * τ)
    let h_ann : ℂ → ℝ≥0∞ := A.indicator (fun z ↦ ENNReal.ofReal (‖f z‖ ^ p))
    have hh_meas : Measurable h_ann := by
      have hA_meas : MeasurableSet A := measurableSet_ball.diff isClosed_closedBall.measurableSet
      have heq : h_ann = A.indicator g := by
        ext z
        by_cases h : z ∈ A
        · simp [h_ann, g, h, h.1]
        · simp [h_ann, h]
      rw [heq]
      exact hg_meas.indicator hA_meas
    have hpt_bd : ∀ z ∈ Metric.ball (0 : ℂ) R,
        g z * volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
          ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} ≤
          h_ann z * ENNReal.ofReal (4 * Real.pi * Real.sqrt 2 * τ) := by
      intro z hzR
      by_cases hz_lo : ‖z‖ ≤ r - 2 * τ
      · have hempty : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
            ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ} = ∅ := by
          ext θ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro _
          have htri := norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z
          rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
            Complex.norm_exp_ofReal_mul_I, mul_one] at htri
          linarith
        rw [hempty, measure_empty, mul_zero]
        exact bot_le
      · push Not at hz_lo
        have hz_ann : z ∈ A :=
          ⟨hzR, by simpa [Metric.mem_closedBall, dist_zero_right] using hz_lo⟩
        have hg_eq : g z = h_ann z := by simp [g, h_ann, hzR, hz_ann]
        rw [hg_eq]
        refine mul_le_mul_right ?_ _
        have hs : 1 / 4 < ‖z‖ := hlo_gt.trans hz_lo
        have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
        have hbd := volume_angle_near_circle_le hr_half hs (by positivity : 0 < 2 * τ)
          (Complex.arg z)
        rw [← hz_eq] at hbd
        refine hbd.trans_eq ?_
        congr 1; ring
    have hann_int : ∫⁻ z in Metric.ball (0 : ℂ) R, h_ann z ≤
        ENNReal.ofReal (12 * Real.pi * τ) * Complex.diskCircleMeanRpow p R f := by
      rw [lintegral_ball_zero_polar h_ann hh_meas]
      have hsplit : ∫⁻ s in Set.Ioo (0 : ℝ) R, ENNReal.ofReal s *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            h_ann ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          ∫⁻ s in Set.Ioo (r - 2 * τ) R,
            ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s ∈ Set.Ioo (0 : ℝ) R
        · by_cases hs_lo : r - 2 * τ < s
          · have hs_mem : s ∈ Set.Ioo (r - 2 * τ) R := ⟨hs_lo, hs.2⟩
            simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hs_mem]
            have hs_le1 : ENNReal.ofReal s ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (hs.2.le.trans hR1.le)
            have hinner : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                h_ann ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
                ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p s f := by
              rw [Complex.diskCircleMeanRpow_def, ← mul_assoc,
                ← ENNReal.ofReal_mul Real.two_pi_pos.le,
                mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
              refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
              dsimp only [h_ann]
              rw [Set.indicator_of_mem]
              refine ⟨?_, ?_⟩
              · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hs.2
              · simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
                exact hs_lo
            rw [hinner]
            calc
              ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p s f)
                  ≤ 1 * (ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f) :=
                    mul_le_mul' hs_le1
                      (mul_le_mul_right (diskCircleMeanRpow_mono hf hp hs.1.le hs.2.le hR1) _)
              _ = ENNReal.ofReal (2 * Real.pi) * Complex.diskCircleMeanRpow p R f := one_mul _
          · simp only [Set.indicator_of_mem hs,
              Set.indicator_of_notMem (show s ∉ Set.Ioo (r - 2 * τ) R from fun h ↦ hs_lo h.1)]
            have hzero : ∀ θ : ℝ, h_ann ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
              intro θ
              dsimp only [h_ann]
              rw [Set.indicator_of_notMem]
              rintro ⟨_, h2⟩
              apply h2
              simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              linarith
            simp [hzero]
        · simp [hs]
      refine hsplit.trans ?_
      rw [setLIntegral_const, Real.volume_Ioo, mul_comm, ← mul_assoc,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith))]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hlen : R - (r - 2 * τ) ≤ 6 * τ := by simp only [R]; linarith
      nlinarith [Real.pi_pos]
    have hconst : (Real.pi * τ ^ 2)⁻¹ * (4 * Real.pi * Real.sqrt 2 * τ) *
        (12 * Real.pi * τ) ≤ 512 * Real.pi := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have h1 : (Real.pi * τ ^ 2)⁻¹ * (4 * Real.pi * Real.sqrt 2 * τ) *
          (12 * Real.pi * τ) = 48 * Real.sqrt 2 * Real.pi := by
        field_simp [hpi.ne', hτ0.ne']
        ring
      rw [h1]
      nlinarith
    calc
      ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          ∫⁻ z in Metric.ball (0 : ℂ) R,
            g z * volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
              ‖z - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 2 * τ}
          ≤ ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
              ∫⁻ z in Metric.ball (0 : ℂ) R,
                h_ann z * ENNReal.ofReal (4 * Real.pi * Real.sqrt 2 * τ) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_ball hpt_bd) _
      _ = ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            ENNReal.ofReal (4 * Real.pi * Real.sqrt 2 * τ) *
            ∫⁻ z in Metric.ball (0 : ℂ) R, h_ann z := by
            rw [lintegral_mul_const _ hh_meas,
              mul_comm (∫⁻ z in Metric.ball (0 : ℂ) R, h_ann z), ← mul_assoc]
      _ ≤ ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            ENNReal.ofReal (4 * Real.pi * Real.sqrt 2 * τ) *
            (ENNReal.ofReal (12 * Real.pi * τ) * Complex.diskCircleMeanRpow p R f) :=
            mul_le_mul_right hann_int _
      _ = ENNReal.ofReal ((Real.pi * τ ^ 2)⁻¹ * (4 * Real.pi * Real.sqrt 2 * τ) *
            (12 * Real.pi * τ)) * Complex.diskCircleMeanRpow p R f := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (512 * Real.pi) * Complex.diskCircleMeanRpow p R f :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hconst) _

/-- **Radial maximal inequality on short segments**: for `0 < p`, there exists `C > 0` such that
for any holomorphic function `f` on the open unit disc and any radial segment `[r₁, r₂]` with
`r₂ - r₁ ≤ (1 - r₂) / 4`, the angular integral of the radial supremum of `‖f‖ ^ p` is controlled
by `C * M_p^p((1 + r₂) / 2, f)`. -/
theorem lintegral_iSup_radial_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 → r₂ - r₁ ≤ (1 - r₂) / 4 →
        (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ⨆ u ∈ Set.Icc r₁ r₂,
            ENNReal.ofReal (‖f ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)) ≤
          ENNReal.ofReal C * Complex.diskCircleMeanRpow p ((1 + r₂) / 2) f := by
  refine ⟨512 * Real.pi, by positivity, fun {f} hf {r₁ r₂} hr₁ h12 hr₂ hgap ↦ ?_⟩
  let τ : ℝ := (1 - r₂) / 4
  have hτ0 : 0 < τ := by simp only [τ]; linarith
  have hpt : ∀ θ : ℝ,
      (⨆ u ∈ Set.Icc r₁ r₂,
        ENNReal.ofReal (‖f ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)) ≤
        ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          ∫⁻ z in Metric.ball ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
            ENNReal.ofReal (‖f z‖ ^ p) := by
    intro θ
    refine iSup₂_le fun u hu ↦ ?_
    let w : ℂ := (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans hu.1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hball_sub_unit : Metric.ball w (1 - u) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_ball_zero_iff]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri := norm_le_norm_sub_add z w
      linarith
    have hτ_lt : τ < 1 - u := by simp only [τ]; linarith [hu.2]
    have harea := area_mean_value_le (hf.mono hball_sub_unit) hτ0 hτ_lt hp
    refine harea.trans (mul_le_mul_right (lintegral_mono_set fun z hz ↦ ?_) _)
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hwc : ‖w - (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r₂ - u := by
      rw [show w - (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
          (((u - r₂ : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) by
            simp only [w, Complex.ofReal_sub]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2]),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      ring
    have htri := norm_sub_le_norm_sub_add_norm_sub z w
      ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    simp only [τ] at hz ⊢
    linarith [hu.1]
  calc
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ⨆ u ∈ Set.Icc r₁ r₂,
          ENNReal.ofReal (‖f ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
        ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
              ∫⁻ z in Metric.ball ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
                ENNReal.ofReal (‖f z‖ ^ p) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ
    _ = ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ∫⁻ z in Metric.ball ((r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
              ENNReal.ofReal (‖f z‖ ^ p) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (512 * Real.pi) * Complex.diskCircleMeanRpow p ((1 + r₂) / 2) f :=
          lintegral_ball_average_le hp hf (hr₁.trans h12) hr₂
            (by simp only [τ]; linarith) (by simp only [τ]; linarith)

/-- **Cauchy's derivative estimate**: if `f` is complex differentiable on `Metric.closedBall c R`
and `‖f z‖ ≤ M` on `Metric.sphere c R`, then `‖iteratedDeriv n f c‖ / n! ≤ M / R ^ n`. -/
theorem norm_iteratedDeriv_le_of_sphere_bound {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} {n : ℕ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (hR : 0 < R) (hbound : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ / (Nat.factorial n : ℝ) ≤ M / R ^ n := by
  have hcauchy := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  have hnorm_lhs : ‖∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z‖ ≤
      2 * Real.pi * R * (M / R ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz ↦ ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (hbound z (by simpa [Metric.mem_sphere, dist_eq_norm] using hz)) (pow_nonneg hR.le _)
  have hnorm_rhs : ‖((2 * Real.pi * Complex.I / (Nat.factorial n : ℂ)) • iteratedDeriv n f c)‖ =
      2 * Real.pi * (‖iteratedDeriv n f c‖ / (Nat.factorial n : ℝ)) := by
    rw [smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_natCast]
    ring
  rw [hcauchy, hnorm_rhs] at hnorm_lhs
  have hRpow : 2 * Real.pi * R * (M / R ^ (n + 1)) = 2 * Real.pi * (M / R ^ n) := by
    rw [pow_succ']
    field_simp [hR.ne']
  rw [hRpow] at hnorm_lhs
  exact le_of_mul_le_mul_left hnorm_lhs Real.two_pi_pos

/-- **Hardy–Littlewood circular mean derivative bound**: for `0 < p`, there exists `C > 0` such
that for any holomorphic function `f` on the open unit disc and any `r ∈ [0, 1)`,
`M_p^p(r, f') ≤ C * (1 - r) ^ (-p) * M_p^p((1 + r) / 2, f)`. -/
theorem diskCircleMeanRpow_deriv_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        Complex.diskCircleMeanRpow p r (deriv f) ≤
          ENNReal.ofReal (C * (1 - r) ^ (-p)) * Complex.diskCircleMeanRpow p ((1 + r) / 2) f := by
  refine ⟨256 * 8 ^ p, by positivity, fun {f} hf {r} hr0 hr1 ↦ ?_⟩
  let τ : ℝ := (1 - r) / 8
  have hτ0 : 0 < τ := by simp only [τ]; linarith
  have hpt : ∀ θ : ℝ,
      ENNReal.ofReal (‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
        ENNReal.ofReal (τ ^ (-p)) * (ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
          ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
            ENNReal.ofReal (‖f z‖ ^ p)) := by
    intro θ
    let c : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hc_norm : ‖c‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hclo_sub : Metric.closedBall c τ ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_ball_zero_iff]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri := norm_le_norm_sub_add z c
      simp only [τ] at hz; linarith
    have hcomp : IsCompact (Metric.sphere c τ) := isCompact_sphere c τ
    have hne : (Metric.sphere c τ).Nonempty := NormedSpace.sphere_nonempty.mpr hτ0.le
    have hcont : ContinuousOn (fun z ↦ ‖f z‖) (Metric.sphere c τ) :=
      continuous_norm.comp_continuousOn
        (hf.continuousOn.mono (sphere_subset_closedBall.trans hclo_sub))
    obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn hne hcont
    have hderiv_le : ‖deriv f c‖ ≤ ‖f w‖ / τ := by
      have h1 := norm_iteratedDeriv_le_of_sphere_bound (n := 1) (hf.mono hclo_sub) hτ0
        fun z hz ↦ hw_max hz
      simpa [iteratedDeriv_one] using h1
    have hpow_le : ‖deriv f c‖ ^ p ≤ τ ^ (-p) * ‖f w‖ ^ p := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hderiv_le hp.le
      rw [Real.div_rpow (norm_nonneg _) hτ0.le, div_eq_mul_inv, ← Real.rpow_neg hτ0.le,
        mul_comm] at h1
      exact h1
    have hw_sub : Metric.ball w (2 * τ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_ball_zero_iff]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Metric.mem_sphere, dist_eq_norm] at hw_mem
      have htri1 := norm_le_norm_sub_add z w
      have htri2 := norm_le_norm_sub_add w c
      simp only [τ] at hz hw_mem; linarith
    have harea := area_mean_value_le (hf.mono hw_sub) hτ0 (by linarith) hp
    calc
      ENNReal.ofReal (‖deriv f c‖ ^ p)
          ≤ ENNReal.ofReal (τ ^ (-p) * ‖f w‖ ^ p) := ENNReal.ofReal_le_ofReal hpow_le
      _ = ENNReal.ofReal (τ ^ (-p)) * ENNReal.ofReal (‖f w‖ ^ p) :=
            ENNReal.ofReal_mul (Real.rpow_nonneg hτ0.le _)
      _ ≤ ENNReal.ofReal (τ ^ (-p)) * (ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            ∫⁻ z in Metric.ball w τ, ENNReal.ofReal (‖f z‖ ^ p)) :=
            mul_le_mul_right harea _
      _ ≤ ENNReal.ofReal (τ ^ (-p)) * (ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            ∫⁻ z in Metric.ball c (2 * τ), ENNReal.ofReal (‖f z‖ ^ p)) := by
            refine mul_le_mul_right (mul_le_mul_right (lintegral_mono_set fun z hz ↦ ?_) _) _
            rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
            rw [Metric.mem_sphere, dist_eq_norm] at hw_mem
            have htri := norm_sub_le_norm_sub_add_norm_sub z w c
            linarith
  have hτ_rpow : τ ^ (-p) = 8 ^ p * (1 - r) ^ (-p) := by
    simp only [τ]
    rw [Real.div_rpow (by linarith) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 8), neg_neg, mul_comm]
  have hconst_eq : (2 * Real.pi)⁻¹ * (8 ^ p * (1 - r) ^ (-p)) * (512 * Real.pi) =
      256 * 8 ^ p * (1 - r) ^ (-p) := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [Complex.diskCircleMeanRpow_def]
  calc
    ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
        ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (τ ^ (-p)) * (ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
                ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
                  ENNReal.ofReal (‖f z‖ ^ p)) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hpt θ) _
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (τ ^ (-p)) *
          (ENNReal.ofReal (Real.pi * τ ^ 2)⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ z in Metric.ball ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (2 * τ),
                ENNReal.ofReal (‖f z‖ ^ p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (τ ^ (-p)) *
          (ENNReal.ofReal (512 * Real.pi) * Complex.diskCircleMeanRpow p ((1 + r) / 2) f) :=
          mul_le_mul_right (lintegral_ball_average_le hp hf hr0 hr1
            (by simp only [τ]; linarith) (by simp only [τ]; linarith)) _
    _ = ENNReal.ofReal (256 * 8 ^ p * (1 - r) ^ (-p)) *
          Complex.diskCircleMeanRpow p ((1 + r) / 2) f := by
          rw [hτ_rpow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), hconst_eq]

end PaperLib.Analysis.InnerFunctionRegularity
