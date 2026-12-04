module

public import PaperLib.Probability.RandomMatrix.AiryBridgeDensity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.ENNReal
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.StochasticAiry.LocalTimeConvergence

/-!
# Small-Time Main-Term Limit for the Dirichlet Stochastic Airy Trace Variance

Evaluates the linearized frozen-weight main term `dirichletVarianceMainTerm β B P_B t` explicitly
as `(1 / β) * ∫ z in Ioi 0, (mainTermDensity t z) ^ 2` and proves its exact small-time limit
`1 / (2 * π * β)` as `t → 0⁺`. Combined with `dirichletVariance_eq_toReal` and the uniform
`O(t^(3/2))` error bound `exists_abs_dirichletVariance_sub_mainTerm_le`, this yields the small-time
variance limit `variance (Z t) P_W → 1 / (2 * π * β)` for any family satisfying the Dirichlet
Feynman–Kac trace formula at time `2 * t` (in particular, `1 / (4 * π)` at `β = 2`,
Gaudreau Lamarre, Ghosal, and Liao 2020, Proposition 2.27).

## Main declarations

* `PaperLib.Probability.dirichletVarianceMainTerm_eq_integral_sq`: exact identity
  `dirichletVarianceMainTerm β B P_B t = (1 / β) * ∫ z in Ioi 0, (mainTermDensity t z) ^ 2`.
* `PaperLib.Probability.tendsto_dirichletVarianceMainTerm`: small-time limit
  `Tendsto (dirichletVarianceMainTerm β B P_B) (𝓝[>] 0) (𝓝 (1 / (2 * π * β)))`.
* `PaperLib.Probability.tendsto_variance_of_feynmanKac_dirichlet`: small-time trace variance limit
  `Tendsto (fun t ↦ variance (Z t) P_W) (𝓝[>] 0) (𝓝 (1 / (2 * π * β)))` from the Dirichlet
  Feynman–Kac trace formula.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace PaperLib.Probability

section VarianceMainTermLimit

/-! ### 1. Exact Integral Identity for `dirichletVarianceMainTerm` -/

private lemma halfLineInner_le_half_sum_of_memLp {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    halfLineInner f g ≤ (1 / 2 : ℝ) * (halfLineL2NormSq f + halfLineL2NormSq g) := by
  have hsub : 0 ≤ ∫ a in Set.Ioi (0 : ℝ), (f a - g a) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp (a : ℝ) : (f a - g a) ^ 2 = f a ^ 2 + g a ^ 2 - 2 * (f a * g a) := by ring
  have hi1 : IntegrableOn (fun a ↦ f a ^ 2) (Set.Ioi (0 : ℝ)) volume :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).congr
      (Eventually.of_forall fun a ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hi2 : IntegrableOn (fun a ↦ g a ^ 2) (Set.Ioi (0 : ℝ)) volume :=
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).congr
      (Eventually.of_forall fun a ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hsum : IntegrableOn (fun a ↦ f a ^ 2 + g a ^ 2) (Set.Ioi (0 : ℝ)) volume := hi1.add hi2
  have hmul : IntegrableOn (fun a ↦ 2 * (f a * g a)) (Set.Ioi (0 : ℝ)) volume :=
    (hf.integrable_mul hg).const_mul 2
  simp_rw [hexp] at hsub
  rw [integral_sub hsum hmul, integral_add hi1 hi2, integral_const_mul,
    ← halfLineL2NormSq_def, ← halfLineL2NormSq_def, ← halfLineInner_def] at hsub
  linarith

/-- **Exact Integral Representation of `dirichletVarianceMainTerm`**: for `β > 0`, `t ∈ (0, 1]`,
and a standard Brownian motion `B` with measurable marginals and continuous paths,
`dirichletVarianceMainTerm β B P_B t = (1 / β) * ∫ z in Ioi 0, (mainTermDensity t z) ^ 2`. -/
theorem dirichletVarianceMainTerm_eq_integral_sq {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    dirichletVarianceMainTerm β B P_B t =
      (1 / β) * ∫ z in Set.Ioi (0 : ℝ), mainTermDensity t z ^ 2 := by
  have _ : IsProbabilityMeasure P_B := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := reflectedBridgeMeasure P_B
  let g_occ (x : ℝ) (n : ℕ) (ω : Ω_B × ℝ) : ℝ → ℝ :=
    reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n
  let M_n (n : ℕ) : ℝ≥0∞ :=
    ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
        Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
        ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
          ENNReal.ofReal (halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β) ∂(μ.prod μ)
  -- Step A: exact factorization of `M_n n` via the 1D marginal density of `reflectedBrownianBridge`
  have hsingle (n : ℕ) (a : ℝ) :
      (∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
            ∫⁻ ω, ENNReal.ofReal (g_occ x n ω a) ∂μ) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z * mainTermDensity t z) := by
    have hinner_x (x : ℝ) :
        ENNReal.ofReal (reflectedHeatKernel t x x) *
            (∫⁻ ω, ENNReal.ofReal (g_occ x n ω a) ∂μ) =
          ∫⁻ s in Set.Ioo (0 : ℝ) t, ∫⁻ z in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x *
              reflectedHeatKernel (localTimeScale n) a z) := by
      have hg_eq (ω : Ω_B × ℝ) : ENNReal.ofReal (g_occ x n ω a) =
          ∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal
            (reflectedHeatKernel (localTimeScale n)
              (reflectedBrownianBridge t x B s.toNNReal ω) a) := by
        dsimp only [g_occ]
        rw [reflectedMollifiedOcc_def]
        have hIoo : (Set.Ioo (0 : ℝ) t : Set ℝ) =ᵐ[volume] Set.Ioc 0 t := Ioo_ae_eq_Ioc
        rw [← setIntegral_congr_set hIoo]
        have hconst : IntegrableOn (fun _ : ℝ ↦ 2 / Real.sqrt (2 * Real.pi * localTimeScale n))
            (Set.Ioo (0 : ℝ) t) volume :=
          integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        have hint : IntegrableOn (fun s : ℝ ↦ reflectedHeatKernel (localTimeScale n)
            (reflectedBrownianBridge t x B s.toNNReal ω) a) (Set.Ioo (0 : ℝ) t) volume :=
          hconst.mono'
            (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
              (((continuous_reflectedBrownianBridge t x B ω).measurable.comp
                measurable_real_toNNReal).prodMk measurable_const))).aestronglyMeasurable
            (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _)]
              exact reflectedHeatKernel_le (localTimeScale_pos n) _ _)
        exact ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ reflectedHeatKernel_nonneg _ _ _)
      simp_rw [hg_eq]
      have hm_ωs : Measurable (fun p : (Ω_B × ℝ) × ℝ ↦ ENNReal.ofReal
          (reflectedHeatKernel (localTimeScale n)
            (reflectedBrownianBridge t x B p.2.toNNReal p.1) a)) :=
        ENNReal.measurable_ofReal.comp (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk
            (((measurable_uncurry_reflectedBrownianBridge hBm).comp
              (measurable_const.prodMk (measurable_const.prodMk
                ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))).prodMk
              measurable_const)))
      rw [lintegral_lintegral_swap hm_ωs.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hf_m : Measurable (fun z : ℝ ↦ ENNReal.ofReal
          (reflectedHeatKernel (localTimeScale n) z a)) :=
        ENNReal.measurable_ofReal.comp (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      rw [lintegral_reflectedBrownianBridge_eval hB hBm hs.1 hs.2 x hf_m]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [reflectedHeatKernel_symm (localTimeScale n) z a,
        ← ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
          (reflectedHeatKernel_nonneg _ _ _))]
    have hstep1 :
        (∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
              ∫⁻ ω, ENNReal.ofReal (g_occ x n ω a) ∂μ) =
          ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioo (0 : ℝ) t, ∫⁻ z in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) *
              reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x *
              reflectedHeatKernel (localTimeScale n) a z) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _),
        mul_comm (ENNReal.ofReal (reflectedHeatKernel t x x)), mul_assoc, hinner_x x,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    rw [hstep1]
    have hm_xsz : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * p.1.1) * reflectedHeatKernel p.1.2 p.1.1 p.2 *
          reflectedHeatKernel (t -
            p.1.2) p.2 p.1.1 * reflectedHeatKernel (localTimeScale n) a p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((Real.measurable_exp.comp
          (measurable_const.mul (measurable_fst.comp measurable_fst))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            ((measurable_snd.comp measurable_fst).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
              (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
    have hm_xs : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * p.1) * reflectedHeatKernel p.2 p.1 z *
          reflectedHeatKernel (t - p.2) z p.1 * reflectedHeatKernel (localTimeScale n) a z)) :=
      hm_xsz.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    have hm_xz (s : ℝ) : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * p.1) * reflectedHeatKernel s p.1 p.2 *
          reflectedHeatKernel (t - s) p.2 p.1 * reflectedHeatKernel (localTimeScale n) a p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
    have hm_szx : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * p.2) * reflectedHeatKernel p.1.1 p.2 p.1.2 *
          reflectedHeatKernel (t - p.1.1) p.1.2 p.2 *
            reflectedHeatKernel (localTimeScale n) a p.1.2)) :=
      ENNReal.measurable_ofReal.comp
        ((((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk
              (measurable_const.prodMk (measurable_snd.comp measurable_fst)))))
    have hm_sz : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel p.1 x p.2 *
          reflectedHeatKernel (t - p.1) p.2 x * reflectedHeatKernel (localTimeScale n) a p.2)) :=
      hm_szx.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    rw [lintegral_lintegral_swap hm_xs.aemeasurable]
    have hswap_xz (s : ℝ) :
        (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x * reflectedHeatKernel (localTimeScale n) a z)) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x * reflectedHeatKernel (localTimeScale n) a z) :=
      lintegral_lintegral_swap (hm_xz s).aemeasurable
    simp_rw [hswap_xz]
    rw [lintegral_lintegral_swap hm_sz.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    have hinner_z (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) t) :
        (∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x * reflectedHeatKernel (localTimeScale n) a z)) =
        ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
          ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
              reflectedHeatKernel (t - s) z x) := by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t * x) *
          reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x)
          (Set.Ioi (0 : ℝ)) volume := by
        have hm : Measurable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t * x) *
            reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) :=
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            (measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        refine ((integrable_reflectedHeatKernel hts z).integrableOn.const_mul
          (2 / Real.sqrt (2 * Real.pi * s))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (reflectedHeatKernel_nonneg _ _ _)) (reflectedHeatKernel_nonneg _ _ _))]
        have hexp : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])
        calc Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
              reflectedHeatKernel (t - s) z x
            ≤ 1 * (2 / Real.sqrt (2 * Real.pi * s)) * reflectedHeatKernel (t - s) z x :=
              mul_le_mul_of_nonneg_right (mul_le_mul hexp (reflectedHeatKernel_le hs.1 x z)
                (reflectedHeatKernel_nonneg _ _ _) zero_le_one) (reflectedHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      have heq (x : ℝ) : ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) *
            reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x *
            reflectedHeatKernel (localTimeScale n) a z) =
          ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
            ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t * x) *
              reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) := by
        rw [mul_comm _ (reflectedHeatKernel (localTimeScale n) a z),
          ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _)]
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
            (reflectedHeatKernel_nonneg _ _ _))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner_z,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _)]
    congr 1
    have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) (Set.Ioo (0 : ℝ) t) volume := by
      have hm : Measurable (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x) :=
        ((((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'
          ).measurable
      have hconst : IntegrableOn (fun _ : ℝ ↦ 2 / Real.sqrt (2 * Real.pi * t))
          (Set.Ioo (0 : ℝ) t) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      refine hconst.mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
          (reflectedHeatKernel_nonneg _ _ _))]
      exact inner_density_le hs.1 hs.2 z
    rw [mainTermDensity_def, ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
          (reflectedHeatKernel_nonneg _ _ _))]
  have hMn_eq (n : ℕ) : M_n n = ENNReal.ofReal (1 / β) * ∫⁻ a in Set.Ioi (0 : ℝ),
      (∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
          ENNReal.ofReal (mainTermDensity t z)) ^ (2 : ℝ) := by
    have hinner_xy (x y : ℝ) :
        (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal (halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β) ∂(μ.prod μ)) =
          ENNReal.ofReal (1 / β) * ∫⁻ a in Set.Ioi (0 : ℝ),
            (∫⁻ ω₁, ENNReal.ofReal (g_occ x n ω₁ a) ∂μ) *
              ∫⁻ ω₂, ENNReal.ofReal (g_occ y n ω₂ a) ∂μ := by
      have hinner_q (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
          ENNReal.ofReal (halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β) =
            ENNReal.ofReal (1 / β) * ∫⁻ a in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (g_occ x n q.1 a) * ENNReal.ofReal (g_occ y n q.2 a) := by
        rw [div_eq_mul_inv, mul_comm, ← one_div, ENNReal.ofReal_mul (by positivity),
          halfLineInner_def]
        congr 1
        have hint : IntegrableOn (fun a ↦ g_occ x n q.1 a * g_occ y n q.2 a)
            (Set.Ioi (0 : ℝ)) volume :=
          (memLp_reflectedMollifiedOcc (continuous_reflectedBrownianBridge t x B q.1).measurable
            t n).integrable_mul
            (memLp_reflectedMollifiedOcc (continuous_reflectedBrownianBridge t y B q.2).measurable
              t n)
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a ↦
          mul_nonneg (reflectedMollifiedOcc_nonneg _ _ _ _) (reflectedMollifiedOcc_nonneg _ _ _ _))]
        refine lintegral_congr fun a ↦ ENNReal.ofReal_mul (reflectedMollifiedOcc_nonneg _ _ _ _)
      simp_rw [hinner_q]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hg_m (z : ℝ) : Measurable (fun p : (Ω_B × ℝ) × ℝ ↦
          ENNReal.ofReal (g_occ z n p.1 p.2)) := by
        dsimp only [g_occ]
        simp_rw [reflectedMollifiedOcc_def]
        exact ENNReal.measurable_ofReal.comp
          ((measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
            (((measurable_uncurry_reflectedBrownianBridge hBm).comp
              (measurable_const.prodMk (measurable_const.prodMk
                ((measurable_real_toNNReal.comp measurable_snd).prodMk
                  (measurable_fst.comp measurable_fst))))).prodMk
              (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'
            ).measurable
      have hm_qa : Measurable (fun p : ((Ω_B × ℝ) × (Ω_B × ℝ)) × ℝ ↦
          ENNReal.ofReal (g_occ x n p.1.1 p.2) * ENNReal.ofReal (g_occ y n p.1.2 p.2)) :=
        ((hg_m x).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          ((hg_m y).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      rw [lintegral_lintegral_swap hm_qa.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      have hm1 : Measurable (fun ω₁ : Ω_B × ℝ ↦ ENNReal.ofReal (g_occ x n ω₁ a)) :=
        (hg_m x).comp (measurable_id.prodMk measurable_const)
      have hm2 : Measurable (fun ω₂ : Ω_B × ℝ ↦ ENNReal.ofReal (g_occ y n ω₂ a)) :=
        (hg_m y).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod (fun q : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
          ENNReal.ofReal (g_occ x n q.1 a) * ENNReal.ofReal (g_occ y n q.2 a))
        ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
      simp_rw [lintegral_const_mul _ hm2]
      exact lintegral_mul_const _ hm1
    have hM_rew : M_n n = ENNReal.ofReal (1 / β) *
        ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
            ∫⁻ ω₁, ENNReal.ofReal (g_occ x n ω₁ a) ∂μ) *
          (ENNReal.ofReal (reflectedHeatKernel t y y * Real.exp (-(1 / 2 : ℝ) * t * y)) *
            ∫⁻ ω₂, ENNReal.ofReal (g_occ y n ω₂ a) ∂μ) := by
      dsimp only [M_n]
      simp_rw [hinner_xy]
      have hfactor (x y : ℝ) :
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
            (ENNReal.ofReal (1 / β) * ∫⁻ a in Set.Ioi (0 : ℝ),
              (∫⁻ ω₁, ENNReal.ofReal (g_occ x n ω₁ a) ∂μ) *
                ∫⁻ ω₂, ENNReal.ofReal (g_occ y n ω₂ a) ∂μ) =
          ENNReal.ofReal (1 / β) * ∫⁻ a in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
              ∫⁻ ω₁, ENNReal.ofReal (g_occ x n ω₁ a) ∂μ) *
            (ENNReal.ofReal (reflectedHeatKernel t y y * Real.exp (-(1 / 2 : ℝ) * t * y)) *
              ∫⁻ ω₂, ENNReal.ofReal (g_occ y n ω₂ a) ∂μ) := by
        rw [show reflectedHeatKernel t x x * reflectedHeatKernel t y y *
              Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y) =
            (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
              (reflectedHeatKernel t y y * Real.exp (-(1 / 2 : ℝ) * t * y)) by ring,
          ENNReal.ofReal_mul (mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (Real.exp_pos _).le),
          mul_left_comm, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
        congr 1
        refine lintegral_congr fun a ↦ by ring
      simp_rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hM_rew]
    congr 1
    let φ (x a : ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (reflectedHeatKernel t x x * Real.exp (-(1 / 2 : ℝ) * t * x)) *
        ∫⁻ ω, ENNReal.ofReal (g_occ x n ω a) ∂μ
    have hφ_m : Measurable (fun p : ℝ × ℝ ↦ φ p.1 p.2) := by
      have hg_joint : Measurable (fun p : (ℝ × ℝ) × (Ω_B × ℝ) ↦
          ENNReal.ofReal (g_occ p.1.1 n p.2 p.1.2)) := by
        dsimp only [g_occ]
        simp_rw [reflectedMollifiedOcc_def]
        exact ENNReal.measurable_ofReal.comp
          ((measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
            (((measurable_uncurry_reflectedBrownianBridge hBm).comp
              (measurable_const.prodMk
                ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
                  ((measurable_real_toNNReal.comp measurable_snd).prodMk
                    (measurable_snd.comp measurable_fst))))).prodMk
              (measurable_snd.comp (measurable_fst.comp measurable_fst))))
            ).stronglyMeasurable.integral_prod_right').measurable
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_fst)))).mul
        (hg_joint.lintegral_prod_right' (ν := μ))
    have hφ_swap : (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ∫⁻ a in Set.Ioi (0 : ℝ), φ x a * φ y a) =
        ∫⁻ a in Set.Ioi (0 : ℝ), (∫⁻ x in Set.Ioi (0 : ℝ), φ x a) ^ (2 : ℝ) := by
      have hswap_ya (x : ℝ) : (∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ), φ x a * φ y a) =
          ∫⁻ a in Set.Ioi (0 : ℝ), φ x a * ∫⁻ y in Set.Ioi (0 : ℝ), φ y a := by
        have hm_ya : Measurable (fun p : ℝ × ℝ ↦ φ x p.2 * φ p.1 p.2) :=
          (hφ_m.comp (measurable_const.prodMk measurable_snd)).mul
            (hφ_m.comp (measurable_fst.prodMk measurable_snd))
        rw [lintegral_lintegral_swap hm_ya.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦
          lintegral_const_mul _ (hφ_m.comp (measurable_id.prodMk measurable_const))
      simp_rw [hswap_ya]
      have hm_xa : Measurable (fun p : ℝ × ℝ ↦ φ p.1 p.2 * ∫⁻ y in Set.Ioi (0 : ℝ), φ y p.2) :=
        hφ_m.mul (((hφ_m.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))).comp measurable_snd)
      rw [lintegral_lintegral_swap hm_xa.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
      have hφ_ma : Measurable (fun x : ℝ ↦ φ x a) :=
        hφ_m.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ hφ_ma,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    change (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ∫⁻ a in Set.Ioi (0 : ℝ), φ x a * φ y a) = _
    rw [hφ_swap]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    congr 1
    rw [show (∫⁻ x in Set.Ioi (0 : ℝ), φ x a) = ∫⁻ z in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z * mainTermDensity t z) from
      hsingle n a]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦
      ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _)
  -- Step B: `M_n n → dirichletVarianceMainTermENNReal β B P_B t` via dominated convergence
  have hM0_lt : dirichletVarianceMainTermENNReal β B P_B t < ⊤ :=
    (exists_abs_dirichletVariance_sub_mainTerm_le hβ hB hBm hBc).choose_spec.2 ht ht1 |>.2.1
  have hM_le_dom (n : ℕ) : M_n n ≤
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) ∂(μ.prod μ) := by
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦
      setLIntegral_mono' measurableSet_Ioi fun y hy ↦
        mul_le_mul_of_nonneg_left ?_ zero_le
    refine lintegral_mono_ae ?_
    have hae1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
      (halfLineL2NormSq_reflectedMollifiedOcc_le_ae hB hBm ht hx)
    have hae2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
      (halfLineL2NormSq_reflectedMollifiedOcc_le_ae hB hBm ht hy)
    filter_upwards [hae1, hae2] with q hq1 hq2
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs := halfLineInner_le_half_sum_of_memLp
      (memLp_reflectedMollifiedOcc (continuous_reflectedBrownianBridge t x B q.1).measurable t n)
      (memLp_reflectedMollifiedOcc (continuous_reflectedBrownianBridge t y B q.2).measurable t n)
    have hle1 := hq1 n
    have hle2 := hq2 n
    have hle : halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β ≤
        ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
          halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
      div_le_div_of_nonneg_right (by linarith) hβ.le
    calc halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β
        ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β := hle
      _ = (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
            halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β) := by ring
  have hdom_lt :
      (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
          Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
          ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) ∂(μ.prod μ)) < ⊤ := by
    obtain ⟨C, hC_pos, hC⟩ := lintegral_prod_L2_pow_mul_exp_le hB hBm 0 le_rfl 1
    have hbd (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
            ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) ∂(μ.prod μ)) ≤
          ENNReal.ofReal (C * t ^ (3 / 2 : ℝ) / (2 * β)) := by
      have hrew (q : (Ω_B × ℝ) × (Ω_B × ℝ)) :
          ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) =
          ENNReal.ofReal (1 / (2 * β)) * ENNReal.ofReal
            ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
              halfLineL2NormSq (reflectedLocalTime t y B q.2)) ^ 1 *
              Real.exp (0 * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp [div_eq_inv_mul]
      simp_rw [hrew]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (1 / (2 * β)) * _
          ≤ ENNReal.ofReal (1 / (2 * β)) * ENNReal.ofReal (C * t ^ ((3 * (1 : ℕ)) / 2 : ℝ)) := by
            gcongr; exact hC ht ht1 hx hy
        _ = ENNReal.ofReal (C * t ^ (3 / 2 : ℝ) / (2 * β)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num; ring
    have hle :
        (∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel t x x * reflectedHeatKernel t y y *
            Real.exp (-(1 / 2 : ℝ) * t * x) * Real.exp (-(1 / 2 : ℝ) * t * y)) *
            ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
              ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) ∂(μ.prod μ)) ≤
        ENNReal.ofReal ((2 / (Real.pi * t)) * (C * t ^ (3 / 2 : ℝ) / (2 * β)) *
          ((1 / 2 : ℝ) * t)⁻¹ * ((1 / 2 : ℝ) * t)⁻¹) := by
      have hk_bd (x y : ℝ) : reflectedHeatKernel t x x * reflectedHeatKernel t y y ≤
          2 / (Real.pi * t) := by
        calc reflectedHeatKernel t x x * reflectedHeatKernel t y y
            ≤ (2 / Real.sqrt (2 * Real.pi * t)) * (2 / Real.sqrt (2 * Real.pi * t)) :=
              mul_le_mul (reflectedHeatKernel_le ht x x) (reflectedHeatKernel_le ht y y)
                (reflectedHeatKernel_nonneg _ _ _) (by positivity)
          _ = 4 / (Real.sqrt (2 * Real.pi * t)) ^ 2 := by ring
          _ = 2 / (Real.pi * t) := by
              rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne', ht.ne']; ring
      have hexp_m : Measurable (fun x : ℝ ↦
          ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x))) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
      calc _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((2 / (Real.pi * t)) * (C * t ^ (3 / 2 : ℝ) / (2 * β))) *
                (ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * x)) *
                  ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * t) * y))) := by
            refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦
              setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
            calc _ ≤ ENNReal.ofReal ((2 / (Real.pi * t)) * Real.exp (-(1 / 2 : ℝ) * t * x) *
                    Real.exp (-(1 / 2 : ℝ) * t * y)) *
                    ENNReal.ofReal (C * t ^ (3 / 2 : ℝ) / (2 * β)) := by
                  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hbd x y hx hy)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hk_bd x y) (Real.exp_pos _).le)
                    (Real.exp_pos _).le
              _ = _ := by
                  have hexp (z : ℝ) : -(1 / 2 : ℝ) * t * z = -((1 / 2 : ℝ) * t) * z := by ring
                  rw [← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; simp only [hexp]; ring
        _ = ENNReal.ofReal ((2 / (Real.pi * t)) * (C * t ^ (3 / 2 : ℝ) / (2 * β)) *
              ((1 / 2 : ℝ) * t)⁻¹ * ((1 / 2 : ℝ) * t)⁻¹) := by
            have ha : 0 < (1 / 2 : ℝ) * t := by positivity
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_Ioi_exp_neg_mul_le ha, lintegral_mul_const _ hexp_m]
            rw [lintegral_Ioi_exp_neg_mul_le ha, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hMn_lim : Tendsto (fun n : ℕ ↦ (M_n n).toReal) atTop
      (𝓝 (dirichletVarianceMainTerm β B P_B t)) := by
    let ν : Measure ((ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) :=
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))).prod (μ.prod μ)
    let wt (p : ℝ × ℝ) : ℝ := reflectedHeatKernel t p.1 p.1 * reflectedHeatKernel t p.2 p.2 *
      Real.exp (-(1 / 2 : ℝ) * t * p.1) * Real.exp (-(1 / 2 : ℝ) * t * p.2)
    have hwt_nn (p : ℝ × ℝ) : 0 ≤ wt p := by
      dsimp only [wt]
      exact mul_nonneg (mul_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
        (reflectedHeatKernel_nonneg _ _ _)) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hwt_m : Measurable wt :=
      (((measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_fst))).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_snd.prodMk measurable_snd)))).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd))
    let F_n (n : ℕ) (s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) : ℝ :=
      wt s.1 * (halfLineInner (g_occ s.1.1 n s.2.1) (g_occ s.1.2 n s.2.2) / β)
    let F_lim (s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) : ℝ :=
      wt s.1 * (halfLineInner (reflectedLocalTime t s.1.1 B s.2.1)
        (reflectedLocalTime t s.1.2 B s.2.2) / β)
    let G_dom (s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) : ℝ :=
      wt s.1 * ((halfLineL2NormSq (reflectedLocalTime t s.1.1 B s.2.1) +
        halfLineL2NormSq (reflectedLocalTime t s.1.2 B s.2.2)) / (2 * β))
    have hG_m : Measurable G_dom :=
      (hwt_m.comp measurable_fst).mul
        ((((measurable_halfLineL2NormSq_reflectedLocalTime_joint hBm t).comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).add
          ((measurable_halfLineL2NormSq_reflectedLocalTime_joint hBm t).comp
            ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd)))).div_const (2 * β))
    have hG_nn (s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) : 0 ≤ G_dom s :=
      mul_nonneg (hwt_nn s.1) (div_nonneg (add_nonneg (halfLineL2NormSq_nonneg _)
        (halfLineL2NormSq_nonneg _)) (by positivity))
    have hG_int : Integrable G_dom ν := by
      refine ⟨hG_m.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nn)]
      have hl : (∫⁻ s, ENNReal.ofReal (G_dom s) ∂ν) =
          ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (wt (x, y)) * ∫⁻ q : (Ω_B × ℝ) × (Ω_B × ℝ),
              ENNReal.ofReal ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) ∂(μ.prod μ) := by
        dsimp only [ν]
        rw [lintegral_prod _ hG_m.ennreal_ofReal.aemeasurable,
          lintegral_prod _ hG_m.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have heq (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : ENNReal.ofReal (G_dom ((x, y), q)) =
            ENNReal.ofReal (wt (x, y)) * ENNReal.ofReal
              ((halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β)) :=
          ENNReal.ofReal_mul (hwt_nn (x, y))
        simp_rw [heq]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hl]
      exact hdom_lt
    have hFn_m (n : ℕ) : Measurable (F_n n) := by
      have hg_j : Measurable (fun p : (ℝ × (Ω_B × ℝ)) × ℝ ↦ g_occ p.1.1 n p.1.2 p.2) := by
        dsimp only [g_occ]
        simp_rw [reflectedMollifiedOcc_def]
        exact ((measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
          (((measurable_uncurry_reflectedBrownianBridge hBm).comp
            (measurable_const.prodMk
              ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
                ((measurable_real_toNNReal.comp measurable_snd).prodMk
                  (measurable_snd.comp (measurable_fst.comp measurable_fst)))))).prodMk
            (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'
          ).measurable
      have hinner_m : Measurable (fun s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
          halfLineInner (g_occ s.1.1 n s.2.1) (g_occ s.1.2 n s.2.2)) := by
        simp_rw [halfLineInner_def]
        have h1 : Measurable (fun p : ((ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) × ℝ ↦
            g_occ p.1.1.1 n p.1.2.1 p.2) :=
          hg_j.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
        have h2 : Measurable (fun p : ((ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) × ℝ ↦
            g_occ p.1.1.2 n p.1.2.2 p.2) :=
          hg_j.comp (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
        exact ((h1.mul h2).stronglyMeasurable.integral_prod_right').measurable
      exact (hwt_m.comp measurable_fst).mul (hinner_m.div_const β)
    have hFn_eq (n : ℕ) : (M_n n).toReal = ∫ s, F_n n s ∂ν := by
      have hl : M_n n = ∫⁻ s, ENNReal.ofReal (F_n n s) ∂ν := by
        dsimp only [M_n, ν]
        rw [lintegral_prod _ (hFn_m n).ennreal_ofReal.aemeasurable,
          lintegral_prod _ (hFn_m n).ennreal_ofReal.lintegral_prod_right'.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have heq (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : ENNReal.ofReal (F_n n ((x, y), q)) =
            ENNReal.ofReal (wt (x, y)) *
              ENNReal.ofReal (halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β) :=
          ENNReal.ofReal_mul (hwt_nn (x, y))
        simp_rw [heq]
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      have hnn : 0 ≤ᶠ[ae ν] F_n n := Eventually.of_forall fun s ↦ by
        refine mul_nonneg (hwt_nn s.1) (div_nonneg ?_ hβ.le)
        rw [halfLineInner_def]
        exact integral_nonneg fun _ ↦ mul_nonneg (reflectedMollifiedOcc_nonneg _ _ _ _)
          (reflectedMollifiedOcc_nonneg _ _ _ _)
      rw [hl]
      exact (integral_eq_lintegral_of_nonneg_ae hnn (hFn_m n).aestronglyMeasurable).symm
    have hFlim_m : Measurable F_lim := (hwt_m.comp measurable_fst).mul
      ((measurable_halfLineInner_reflectedLocalTime_prod hBm t t).div_const β)
    have hFlim_eq : dirichletVarianceMainTerm β B P_B t = ∫ s, F_lim s ∂ν := by
      have hl : dirichletVarianceMainTermENNReal β B P_B t =
          ∫⁻ s, ENNReal.ofReal (F_lim s) ∂ν := by
        rw [dirichletVarianceMainTermENNReal_def]
        dsimp only [ν]
        rw [lintegral_prod _ hFlim_m.ennreal_ofReal.aemeasurable,
          lintegral_prod _ hFlim_m.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        have heq (q : (Ω_B × ℝ) × (Ω_B × ℝ)) : ENNReal.ofReal (F_lim ((x, y), q)) =
            ENNReal.ofReal (wt (x, y)) * ENNReal.ofReal
              (halfLineInner (reflectedLocalTime t x B q.1)
                (reflectedLocalTime t y B q.2) / β) := ENNReal.ofReal_mul (hwt_nn (x, y))
        simp_rw [heq]; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      rw [dirichletVarianceMainTerm_def, hl]
      exact (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun s : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦ mul_nonneg (hwt_nn s.1)
          (div_nonneg (halfLineInner_reflectedLocalTime_nonneg t t s.1.1 s.1.2 B s.2.1 s.2.2)
            hβ.le)) hFlim_m.aestronglyMeasurable).symm
    have hae_good : ∀ᵐ s ∂ν,
        (∀ n : ℕ, ‖F_n n s‖ ≤ G_dom s) ∧ Tendsto (fun n : ℕ ↦ F_n n s) atTop (𝓝 (F_lim s)) := by
      let S : Set ((ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))) :=
        {s | (∀ n : ℕ, ‖F_n n s‖ ≤ G_dom s) ∧ Tendsto (fun n : ℕ ↦ F_n n s) atTop (𝓝 (F_lim s))}
      have hm_set : MeasurableSet S := by
        have h1 : MeasurableSet {s | ∀ n : ℕ, ‖F_n n s‖ ≤ G_dom s} := by
          rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun n ↦ measurableSet_le (hFn_m n).norm hG_m
        have h2 : MeasurableSet {s | Tendsto (fun n : ℕ ↦ F_n n s) atTop (𝓝 (F_lim s))} := by
          have heq : {s | Tendsto (fun n : ℕ ↦ F_n n s) atTop (𝓝 (F_lim s))} =
              {s | Tendsto (fun n : ℕ ↦ F_n n s - F_lim s) atTop (𝓝 0)} := by
            ext s; exact tendsto_sub_nhds_zero_iff.symm
          rw [heq]; exact measurableSet_tendsto (𝓝 0) (fun n ↦ (hFn_m n).sub hFlim_m)
        exact h1.inter h2
      dsimp only [ν]
      rw [Measure.ae_prod_iff_ae_ae hm_set]
      have hpred : MeasurableSet {p : ℝ × ℝ | ∀ᵐ q ∂(μ.prod μ),
          (∀ n : ℕ, ‖F_n n (p, q)‖ ≤ G_dom (p, q)) ∧
            Tendsto (fun n : ℕ ↦ F_n n (p, q)) atTop (𝓝 (F_lim (p, q)))} := by
        have heq : {p : ℝ × ℝ | ∀ᵐ q ∂(μ.prod μ),
            (∀ n : ℕ, ‖F_n n (p, q)‖ ≤ G_dom (p, q)) ∧
              Tendsto (fun n : ℕ ↦ F_n n (p, q)) atTop (𝓝 (F_lim (p, q)))} =
            {p : ℝ × ℝ | (μ.prod μ) (Prod.mk p ⁻¹' Sᶜ) = 0} := by
          ext p
          change (∀ᵐ q ∂(μ.prod μ), (∀ n : ℕ, ‖F_n n (p, q)‖ ≤ G_dom (p, q)) ∧
            Tendsto (fun n : ℕ ↦ F_n n (p, q)) atTop (𝓝 (F_lim (p, q)))) ↔
            (μ.prod μ) (Prod.mk p ⁻¹' Sᶜ) = 0
          rw [ae_iff]; rfl
        rw [heq]
        exact measurableSet_eq_fun (measurable_measure_prodMk_left hm_set.compl)
          measurable_const
      rw [Measure.ae_prod_iff_ae_ae hpred]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h1 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
        (halfLineL2NormSq_reflectedMollifiedOcc_le_ae hB hBm ht hx)
      have h2 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
        (halfLineL2NormSq_reflectedMollifiedOcc_le_ae hB hBm ht hy)
      have h3 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
        (tendsto_reflectedMollifiedOcc_L2_ae hB hBm ht hx)
      have h4 := QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
        (tendsto_reflectedMollifiedOcc_L2_ae hB hBm ht hy)
      filter_upwards [h1, h2, h3, h4] with q hq1 hq2 hq3 hq4
      refine ⟨fun n ↦ ?_, ?_⟩
      · dsimp only [F_n, G_dom]
        have hnn_in : 0 ≤ halfLineInner (g_occ x n q.1) (g_occ y n q.2) := by
          rw [halfLineInner_def]
          exact integral_nonneg fun _ ↦ mul_nonneg (reflectedMollifiedOcc_nonneg _ _ _ _)
            (reflectedMollifiedOcc_nonneg _ _ _ _)
        rw [Real.norm_of_nonneg (mul_nonneg (hwt_nn (x, y)) (div_nonneg hnn_in hβ.le))]
        refine mul_le_mul_of_nonneg_left ?_ (hwt_nn (x, y))
        have hcs := halfLineInner_le_half_sum_of_memLp
          (memLp_reflectedMollifiedOcc
            (continuous_reflectedBrownianBridge t x B q.1).measurable t n)
          (memLp_reflectedMollifiedOcc
            (continuous_reflectedBrownianBridge t y B q.2).measurable t n)
        have := hq1 n; have := hq2 n
        calc halfLineInner (g_occ x n q.1) (g_occ y n q.2) / β
            ≤ ((1 / 2 : ℝ) * (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2))) / β :=
              div_le_div_of_nonneg_right (by linarith) hβ.le
          _ = (halfLineL2NormSq (reflectedLocalTime t x B q.1) +
                halfLineL2NormSq (reflectedLocalTime t y B q.2)) / (2 * β) := by ring
      · have hinner_lim : Tendsto (fun n ↦ halfLineInner (g_occ x n q.1) (g_occ y n q.2))
            atTop (𝓝 (halfLineInner (reflectedLocalTime t x B q.1)
              (reflectedLocalTime t y B q.2))) := by
          have hlim := Tendsto.inner (𝕜 := ℝ) hq3 hq4
          have hL2_eq {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ))))
              (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
              @inner ℝ _ _ (hf.toLp f) (hg.toLp g) = halfLineInner f g := by
            rw [L2.inner_def, halfLineInner_def]
            refine integral_congr_ae ?_
            filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a ha1 ha2
            rw [RCLike.inner_apply, conj_trivial, ha1, ha2, mul_comm]
          simp_rw [hL2_eq] at hlim
          exact hlim
        exact (hinner_lim.div_const β).const_mul (wt (x, y))
    simp_rw [hFn_eq]
    rw [hFlim_eq]
    refine tendsto_integral_of_dominated_convergence G_dom (fun n ↦ (hFn_m n).aestronglyMeasurable)
      hG_int (fun n ↦ hae_good.mono fun s hs ↦ hs.1 n) (hae_good.mono fun s hs ↦ hs.2)
  -- Step C: combine Schur upper bound and Fatou lower bound for `M_n n`
  have hMn_tendsto_enn : Tendsto M_n atTop (𝓝 (dirichletVarianceMainTermENNReal β B P_B t)) := by
    have hfin (n : ℕ) : M_n n ≠ ⊤ := ((hM_le_dom n).trans_lt hdom_lt).ne
    have hconv := (ENNReal.continuous_ofReal.tendsto _).comp hMn_lim
    rw [dirichletVarianceMainTerm_def, ENNReal.ofReal_toReal hM0_lt.ne] at hconv
    exact hconv.congr fun n ↦ ENNReal.ofReal_toReal (hfin n)
  have hschur_upper (n : ℕ) : M_n n ≤
      ENNReal.ofReal (1 / β) * ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (mainTermDensity t z) ^ (2 : ℝ) := by
    rw [hMn_eq n]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact lintegral_Ioi_sq_reflectedHeatKernel_lintegral_le (localTimeScale_pos n)
      (continuous_mainTermDensity t).measurable.ennreal_ofReal
  have hfatou_lower : ENNReal.ofReal (1 / β) *
        (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (mainTermDensity t z) ^ (2 : ℝ)) ≤
      dirichletVarianceMainTermENNReal β B P_B t := by
    have hpt (a : ℝ) (ha : a ∈ Set.Ioi (0 : ℝ)) :
        Tendsto (fun n : ℕ ↦ (∫⁻ z in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
              ENNReal.ofReal (mainTermDensity t z)) ^ (2 : ℝ))
          atTop (𝓝 (ENNReal.ofReal (mainTermDensity t a) ^ (2 : ℝ))) := by
      have hconv : Tendsto (fun n : ℕ ↦ ∫ z in Set.Ioi (0 : ℝ),
            reflectedHeatKernel (localTimeScale n) a z * mainTermDensity t z)
          atTop (𝓝 (mainTermDensity t a)) :=
        tendsto_integral_Ioi_reflectedHeatKernel_mul (continuous_mainTermDensity t)
          (by positivity : 0 ≤ 2 * t / Real.sqrt (2 * Real.pi * t)) (fun z ↦ by
            rw [abs_of_nonneg (mainTermDensity_nonneg t z)]
            exact mainTermDensity_le ht z) ha
      have heq (n : ℕ) : (∫⁻ z in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
              ENNReal.ofReal (mainTermDensity t z)) =
          ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ),
            reflectedHeatKernel (localTimeScale n) a z * mainTermDensity t z) := by
        have hint : IntegrableOn (fun z ↦ reflectedHeatKernel (localTimeScale n) a z *
            mainTermDensity t z) (Set.Ioi (0 : ℝ)) volume :=
          ((integrable_reflectedHeatKernel (localTimeScale_pos n) a).integrableOn.mul_const
            (2 * t / Real.sqrt (2 * Real.pi * t))).mono'
            ((measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
              (continuous_mainTermDensity t).measurable).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
                (mainTermDensity_nonneg _ _))]
              exact mul_le_mul_of_nonneg_left (mainTermDensity_le ht z)
                (reflectedHeatKernel_nonneg _ _ _))
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦
          mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (mainTermDensity_nonneg _ _))]
        refine lintegral_congr fun z ↦ (ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _)).symm
      simp_rw [heq]
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hconv)
    have hliminf_le : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (mainTermDensity t a) ^ (2 : ℝ)) ≤
        liminf (fun n : ℕ ↦ ∫⁻ a in Set.Ioi (0 : ℝ),
          (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
            ENNReal.ofReal (mainTermDensity t z)) ^ (2 : ℝ)) atTop := by
      calc (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (mainTermDensity t a) ^ (2 : ℝ))
          = ∫⁻ a in Set.Ioi (0 : ℝ), liminf (fun n : ℕ ↦ (∫⁻ z in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
                ENNReal.ofReal (mainTermDensity t z)) ^ (2 : ℝ)) atTop := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦ (hpt a ha).liminf_eq.symm
        _ ≤ _ := lintegral_liminf_le fun n ↦
            (((ENNReal.measurable_ofReal.comp (measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk measurable_id))).mul
              ((continuous_mainTermDensity t).measurable.ennreal_ofReal.comp
                measurable_snd)).lintegral_prod_right'
              (ν := volume.restrict (Set.Ioi (0 : ℝ)))).pow_const _
    calc ENNReal.ofReal (1 / β) *
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (mainTermDensity t z) ^ (2 : ℝ))
        ≤ ENNReal.ofReal (1 / β) * liminf (fun n : ℕ ↦ ∫⁻ a in Set.Ioi (0 : ℝ),
            (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a z) *
              ENNReal.ofReal (mainTermDensity t z)) ^ (2 : ℝ)) atTop :=
          mul_le_mul_of_nonneg_left hliminf_le zero_le
      _ = liminf (fun n : ℕ ↦ M_n n) atTop := by
          simp_rw [hMn_eq]
          exact (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
      _ = dirichletVarianceMainTermENNReal β B P_B t := hMn_tendsto_enn.liminf_eq
  have hupper_lim : dirichletVarianceMainTermENNReal β B P_B t ≤
      ENNReal.ofReal (1 / β) * ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (mainTermDensity t z) ^ (2 : ℝ) :=
    le_of_tendsto hMn_tendsto_enn (Eventually.of_forall hschur_upper)
  have heq_enn : dirichletVarianceMainTermENNReal β B P_B t =
      ENNReal.ofReal (1 / β) * ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (mainTermDensity t z ^ 2) := by
    have hsq (z : ℝ) : ENNReal.ofReal (mainTermDensity t z) ^ (2 : ℝ) =
        ENNReal.ofReal (mainTermDensity t z ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mainTermDensity_nonneg t z) (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [← hsq]
    exact le_antisymm hupper_lim hfatou_lower
  have hint_sq : IntegrableOn (fun z : ℝ ↦ mainTermDensity t z ^ 2) (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨((continuous_mainTermDensity t).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hlt : ENNReal.ofReal (1 / β) *
        (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (mainTermDensity t z ^ 2)) < ⊤ :=
      heq_enn ▸ hM0_lt
    by_contra htop
    rw [not_lt_top_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  rw [dirichletVarianceMainTerm_def, heq_enn,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))]

/-! ### 2. Rescaling and Exact Small-Time Limit `1 / (2 * π * β)` -/

/-- Exact Gaussian completion of the square:
`exp(-(1/2) t x) · N(z, v)(x) = exp(-(1/2) t z + (1/8) t² v) · N(z - (1/2) t v, v)(x)`. -/
private lemma exp_neg_mul_gaussianPDFReal (t z : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal z v x =
      Real.exp (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) *
        gaussianPDFReal (z - (1 / 2 : ℝ) * t * (v : ℝ)) v x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hexp : -(1 / 2 : ℝ) * t * x + -(x - z) ^ 2 / (2 * (v : ℝ)) =
      (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) +
        -(x - (z - (1 / 2 : ℝ) * t * (v : ℝ))) ^ 2 / (2 * (v : ℝ)) := by
    field_simp [hv.ne']; ring
  calc Real.exp (-(1 / 2 : ℝ) * t * x) *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * (v : ℝ))))
      = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * t * x + -(x - z) ^ 2 / (2 * (v : ℝ))) := by
        rw [Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp ((-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) +
            -(x - (z - (1 / 2 : ℝ) * t * (v : ℝ))) ^ 2 / (2 * (v : ℝ))) := by
        rw [hexp]
    _ = _ := by rw [Real.exp_add]; ring

/-- Scaled profile `G(t, u) = (√t)⁻¹ * mainTermDensity t (u / t)` satisfies both a uniform
`L²((0, ∞))`-integrable envelope and pointwise convergence to `(2 π)^(-1/2) * exp(-u / 2)`. -/
private lemma scaled_mainTermDensity_bounds {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    let G := (Real.sqrt t)⁻¹ * mainTermDensity t (u / t)
    G ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-u / 2 + 1 / 32) + (Real.sqrt 2 + 2) * Real.exp (-u ^ 2)) ∧
      (t ≤ 4 * u →
        (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))))) ≤ G ∧
          G ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-u / 2 + t ^ 3 / 32) +
              (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3)))) := by
  intro G
  let z : ℝ := u / t
  have hz : 0 < z := div_pos hu ht
  have hsqrt_cancel : (Real.sqrt t)⁻¹ * t * brownianHeatKernel t 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [brownianHeatKernel_eq_of_pos ht, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
      mul_one, Real.sqrt_mul (by positivity), mul_inv]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    calc (Real.sqrt t)⁻¹ * t * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt t)⁻¹)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (t / (Real.sqrt t * Real.sqrt t)) := by
          field_simp [hst]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hsq, div_self ht.ne', mul_one]
  -- Pointwise bounds on the inner x-integral for each s ∈ (0, t)
  have hinner_split (s : ℝ) (hs : 0 < s) (hst : s < t) :
      let v : ℝ≥0 := ⟨s * (1 - s / t),
        mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one ht).mpr hst.le))⟩
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) =
        brownianHeatKernel t 0 *
          ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal z v x) +
           (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-z) v x) +
           Real.exp (-(2 * z ^ 2 / t)) *
             (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) *
               gaussianPDFReal ((1 - 2 * s / t) * z) v x) +
           Real.exp (-(2 * z ^ 2 / t)) *
             (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) *
               gaussianPDFReal (-((1 - 2 * s / t) * z)) v x)) := by
    intro v
    have h2z : brownianHeatKernel t (2 * z) =
        brownianHeatKernel t 0 * Real.exp (-(2 * z ^ 2 / t)) := by
      rw [brownianHeatKernel_eq_of_pos ht, brownianHeatKernel_eq_of_pos ht,
        zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      congr 2; ring
    have hpt (x : ℝ) : Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x =
        brownianHeatKernel t 0 * (Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal z v x) +
        brownianHeatKernel t 0 * (Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-z) v x) +
        (brownianHeatKernel t 0 * Real.exp (-(2 * z ^ 2 / t))) *
          (Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal ((1 - 2 * s / t) * z) v x) +
        (brownianHeatKernel t 0 * Real.exp (-(2 * z ^ 2 / t))) *
          (Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-((1 - 2 * s / t) * z)) v x) := by
      have h1 : brownianHeatKernel t 0 * gaussianPDFReal z v x =
          brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z - x) := by
        have := brownianHeatKernel_mul_gaussianPDFReal_diag hs hst z x
        have ha : brownianHeatKernel s (z - x) = brownianHeatKernel s (x - z) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        have hb : brownianHeatKernel (t - s) (x - z) = brownianHeatKernel (t - s) (z - x) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        simpa [ha, hb] using this
      have h2 : brownianHeatKernel t 0 * gaussianPDFReal (-z) v x =
          brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z + x) := by
        have := brownianHeatKernel_mul_gaussianPDFReal_diag hs hst (-z) x
        have ha : brownianHeatKernel s (-z - x) = brownianHeatKernel s (x + z) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        have hb : x - -z = z + x := by ring
        simpa [ha, hb] using this
      have h3 : brownianHeatKernel t (2 * z) * gaussianPDFReal ((1 - 2 * s / t) * z) v x =
          brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z + x) := by
        have := brownianHeatKernel_mul_gaussianPDFReal_cross hs hst z x
        have ha : brownianHeatKernel s (z - x) = brownianHeatKernel s (x - z) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        have hb : x + z = z + x := by ring
        simpa [ha, hb] using this
      have h4 : brownianHeatKernel t (2 * z) * gaussianPDFReal (-((1 - 2 * s / t) * z)) v x =
          brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z - x) := by
        have := brownianHeatKernel_mul_gaussianPDFReal_cross hs hst (-z) x
        have h2neg : brownianHeatKernel t (2 * -z) = brownianHeatKernel t (2 * z) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        have hm : (1 - 2 * s / t) * -z = -((1 - 2 * s / t) * z) := by ring
        have ha : brownianHeatKernel s (-z - x) = brownianHeatKernel s (x + z) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        have hb : brownianHeatKernel (t - s) (x + -z) = brownianHeatKernel (t - s) (z - x) := by
          rw [← brownianHeatKernel_neg]; congr 1; ring
        simpa [h2neg, hm, ha, hb] using this
      rw [← h2z]
      calc Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x
          = Real.exp (-(1 / 2 : ℝ) * t * x) *
              (brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z - x) +
               brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z + x) +
               brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z + x) +
               brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z - x)) := by
            rw [reflectedHeatKernel_def, reflectedHeatKernel_def]; ring
        _ = Real.exp (-(1 / 2 : ℝ) * t * x) *
              (brownianHeatKernel t 0 * gaussianPDFReal z v x +
               brownianHeatKernel t 0 * gaussianPDFReal (-z) v x +
               brownianHeatKernel t (2 * z) * gaussianPDFReal ((1 - 2 * s / t) * z) v x +
               brownianHeatKernel t (2 * z) * gaussianPDFReal (-((1 - 2 * s / t) * z)) v x) := by
            rw [h1, h2, h3, h4]
        _ = _ := by ring
    have hint_g (m : ℝ) : IntegrableOn (fun x : ℝ ↦
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal m v x) (Set.Ioi (0 : ℝ)) volume := by
      refine (integrable_gaussianPDFReal m v).integrableOn.mono'
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (measurable_gaussianPDFReal m v)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx]))
    have hadd {f g : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
        (hg : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
        IntegrableOn (fun x ↦ f x + g x) (Set.Ioi (0 : ℝ)) volume := hf.add hg
    have hcm {f : ℝ → ℝ} (c : ℝ) (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) :
        IntegrableOn (fun x ↦ c * f x) (Set.Ioi (0 : ℝ)) volume := hf.const_mul c
    simp_rw [hpt]
    rw [integral_add (hadd (hadd (hcm _ (hint_g _)) (hcm _ (hint_g _))) (hcm _ (hint_g _)))
        (hcm _ (hint_g _)),
      integral_add (hadd (hcm _ (hint_g _)) (hcm _ (hint_g _))) (hcm _ (hint_g _)),
      integral_add (hcm _ (hint_g _)) (hcm _ (hint_g _)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hinner_upper (s : ℝ) (hs : 0 < s) (hst : s < t) :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) ≤
        brownianHeatKernel t 0 * (Real.exp (-u / 2 + t ^ 3 / 32) +
          (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3))) := by
    rw [hinner_split s hs hst]
    let v : ℝ≥0 := ⟨s * (1 - s / t),
      mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one ht).mpr hst.le))⟩
    have hv_val : (v : ℝ) = s * (t - s) / t := by
      change s * (1 - s / t) = s * (t - s) / t; field_simp [ht.ne']
    have hv_pos : 0 < (v : ℝ) := by rw [hv_val]; have := sub_pos.mpr hst; positivity
    have hv_ne : v ≠ 0 := by intro h0; have : (v : ℝ) = 0 := congrArg NNReal.toReal h0; linarith
    have hv_le : (v : ℝ) ≤ t / 4 := by
      rw [hv_val, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (2 * s - t)]
    have htz : -(1 / 2 : ℝ) * t * z = -u / 2 := by dsimp only [z]; field_simp [ht.ne']
    have hJ1 : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal z v x) ≤
        Real.exp (-u / 2 + t ^ 3 / 32) := by
      simp_rw [exp_neg_mul_gaussianPDFReal t z hv_pos]
      rw [integral_const_mul]
      calc Real.exp (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) *
              ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal (z - (1 / 2 : ℝ) * t * (v : ℝ)) v x
          ≤ Real.exp (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) *
              ∫ x : ℝ, gaussianPDFReal (z - (1 / 2 : ℝ) * t * (v : ℝ)) v x :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gaussianPDFReal _ v)
              (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) := by
            rw [integral_gaussianPDFReal_eq_one _ hv_ne, mul_one]
        _ ≤ Real.exp (-u / 2 + t ^ 3 / 32) := by
            rw [htz]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    have hJ2 : (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-z) v x) ≤
        Real.sqrt 2 * Real.exp (-(u ^ 2 / t ^ 3)) := by
      have h1 : (∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-z) v x) ≤
          ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal (-z) v x := by
        refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal (-z) v).integrableOn
          measurableSet_Ioi fun x hx ↦
            mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
              (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx]))
        refine (integrable_gaussianPDFReal (-z) v).integrableOn.mono'
          ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            (measurable_gaussianPDFReal (-z) v)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
        exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
          (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx]))
      have h2 := integral_gaussianPDFReal_tail_le (μ := -z) hv_pos hz.le measurableSet_Ioi
        fun x hx ↦ by
          have hx0 : 0 < x := mem_Ioi.mp hx
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
      have hexp : -(z ^ 2 / (4 * (v : ℝ))) ≤ -(u ^ 2 / t ^ 3) := by
        have h4v : 4 * (v : ℝ) ≤ t := by linarith
        have hden : t ^ 2 * (4 * (v : ℝ)) ≤ t ^ 3 := by nlinarith [sq_nonneg t]
        have hdiv : u ^ 2 / t ^ 3 ≤ z ^ 2 / (4 * (v : ℝ)) := by
          dsimp only [z]
          rw [div_pow, div_div]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden
        linarith
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (Real.sqrt_nonneg 2)))
    have hJ34 (m : ℝ) : (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal m v x) ≤ 1 := by
      calc (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal m v x)
          ≤ ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m v x := by
            refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal m v).integrableOn
              measurableSet_Ioi fun x hx ↦
                mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
                  (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx]))
            refine (integrable_gaussianPDFReal m v).integrableOn.mono'
              ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
                (measurable_gaussianPDFReal m v)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
            exact mul_le_of_le_one_left (gaussianPDFReal_nonneg _ _ _)
              (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx]))
        _ ≤ ∫ x : ℝ, gaussianPDFReal m v x :=
            setIntegral_le_integral (integrable_gaussianPDFReal m v)
              (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)
        _ = 1 := integral_gaussianPDFReal_eq_one m hv_ne
    have h2z_le : Real.exp (-(2 * z ^ 2 / t)) ≤ Real.exp (-(u ^ 2 / t ^ 3)) := by
      refine Real.exp_le_exp.mpr ?_
      have hrew : 2 * z ^ 2 / t = 2 * (u ^ 2 / t ^ 3) := by
        dsimp only [z]; field_simp [ht.ne']
      rw [hrew]; linarith [div_nonneg (sq_nonneg u) (pow_nonneg ht.le 3)]
    refine mul_le_mul_of_nonneg_left ?_ (brownianHeatKernel_nonneg _ _)
    have h3 := hJ34 ((1 - 2 * s / t) * z)
    have h4 := hJ34 (-((1 - 2 * s / t) * z))
    nlinarith [Real.exp_pos (-(2 * z ^ 2 / t)), hJ1, hJ2, h2z_le]
  have hinner_lower (ht4u : t ≤ 4 * u) (s : ℝ) (hs : 0 < s) (hst : s < t) :
      brownianHeatKernel t 0 *
          (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))))) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x := by
    rw [hinner_split s hs hst]
    let v : ℝ≥0 := ⟨s * (1 - s / t),
      mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one ht).mpr hst.le))⟩
    have hv_val : (v : ℝ) = s * (t - s) / t := by
      change s * (1 - s / t) = s * (t - s) / t; field_simp [ht.ne']
    have hv_pos : 0 < (v : ℝ) := by rw [hv_val]; have := sub_pos.mpr hst; positivity
    have hv_ne : v ≠ 0 := by intro h0; have : (v : ℝ) = 0 := congrArg NNReal.toReal h0; linarith
    have hv_le : (v : ℝ) ≤ t / 4 := by
      rw [hv_val, div_le_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (2 * s - t)]
    have htz : -(1 / 2 : ℝ) * t * z = -u / 2 := by dsimp only [z]; field_simp [ht.ne']
    let m : ℝ := z - (1 / 2 : ℝ) * t * (v : ℝ)
    have hm_ge : u / (2 * t) ≤ m := by
      dsimp only [m, z]
      have ht3 : t ^ 3 ≤ 4 * u := by nlinarith [sq_nonneg t]
      have hv1 : (1 / 2 : ℝ) * t * (v : ℝ) ≤ t ^ 2 / 8 := by nlinarith
      have hv2 : t ^ 2 / 8 ≤ u / (2 * t) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
        nlinarith
      have hhalf : u / t - u / (2 * t) = u / (2 * t) := by field_simp [ht.ne']; ring
      linarith
    have hIic_le : (∫ x in Set.Iic (0 : ℝ), gaussianPDFReal m v x) ≤
        Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))) := by
      have hu2t_nn : 0 ≤ u / (2 * t) := by positivity
      have htail := integral_gaussianPDFReal_tail_le (μ := m) hv_pos
        hu2t_nn measurableSet_Iic fun x hx ↦ by
          have hx0 : x ≤ 0 := mem_Iic.mp hx
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg 2))
      have h4v : 4 * (v : ℝ) ≤ t := by linarith
      have hden : 16 * t ^ 2 * (v : ℝ) ≤ 4 * t ^ 3 := by nlinarith [sq_nonneg t]
      have hdiv : u ^ 2 / (4 * t ^ 3) ≤ (u / (2 * t)) ^ 2 / (4 * (v : ℝ)) := by
        rw [div_pow, div_div, show (2 * t) ^ 2 * (4 * (v : ℝ)) = 16 * t ^ 2 * (v : ℝ) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden
      linarith
    have hIoi_ge : 1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))) ≤
        ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m v x := by
      have huniv : (∫ x in Set.Iic (0 : ℝ), gaussianPDFReal m v x) +
          (∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m v x) = 1 := by
        rw [← setIntegral_union (disjoint_left.mpr fun x (h1 : x ≤ 0) (h2 : 0 < x) ↦ h1.not_gt h2)
          measurableSet_Ioi (integrable_gaussianPDFReal m v).integrableOn
          (integrable_gaussianPDFReal m v).integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
          integral_gaussianPDFReal_eq_one m hv_ne]
      linarith
    have hJ1_ge : Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3)))) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal z v x := by
      simp_rw [exp_neg_mul_gaussianPDFReal t z hv_pos]
      rw [integral_const_mul]
      have hexp_ge : Real.exp (-u / 2) ≤
          Real.exp (-(1 / 2 : ℝ) * t * z + (1 / 8 : ℝ) * t ^ 2 * (v : ℝ)) := by
        rw [htz]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal m v x :=
        integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
      exact (mul_le_mul_of_nonneg_left hIoi_ge (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hexp_ge hnn)
    have hnn2 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-z) v x :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
    have hnn3 : 0 ≤ Real.exp (-(2 * z ^ 2 / t)) * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal ((1 - 2 * s / t) * z) v x :=
      mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
    have hnn4 : 0 ≤ Real.exp (-(2 * z ^ 2 / t)) * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * gaussianPDFReal (-((1 - 2 * s / t) * z)) v x :=
      mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
    exact mul_le_mul_of_nonneg_left (by linarith) (brownianHeatKernel_nonneg _ _)
  -- Integrate the s-independent bounds over s ∈ (0, t)
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
        reflectedHeatKernel (t - s) z x) (Set.Ioo (0 : ℝ) t) volume := by
    have hm : Measurable (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) :=
      ((((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'
        ).measurable
    have hconst : IntegrableOn (fun _ : ℝ ↦ 2 / Real.sqrt (2 * Real.pi * t))
        (Set.Ioo (0 : ℝ) t) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
        (reflectedHeatKernel_nonneg _ _ _))]
    exact inner_density_le hs.1 hs.2 z
  have hG_upper : G ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.exp (-u / 2 + t ^ 3 / 32) + (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3))) := by
    dsimp only [G]
    rw [mainTermDensity_def]
    calc (Real.sqrt t)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
              reflectedHeatKernel (t - s) z x
        ≤ (Real.sqrt t)⁻¹ * ∫ _ in Set.Ioo (0 : ℝ) t,
            (brownianHeatKernel t 0 * (Real.exp (-u / 2 + t ^ 3 / 32) +
              (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3)))) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_s
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo fun s hs ↦ hinner_upper s hs.1 hs.2)
            (by positivity)
      _ = ((Real.sqrt t)⁻¹ * t * brownianHeatKernel t 0) *
            (Real.exp (-u / 2 + t ^ 3 / 32) +
              (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3))) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal ht.le, smul_eq_mul]; ring
      _ = _ := by rw [hsqrt_cancel]
  refine ⟨hG_upper.trans ?_, fun ht4u ↦ ⟨?_, hG_upper⟩⟩
  · refine mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.mpr ?_)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))) (by positivity)
    · have : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
      linarith
    · have ht3_le : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
      have hdiv : u ^ 2 ≤ u ^ 2 / t ^ 3 := by
        rw [le_div_iff₀ (pow_pos ht 3)]; nlinarith [sq_nonneg u]
      linarith
  · dsimp only [G]
    rw [mainTermDensity_def]
    calc (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3)))))
        = ((Real.sqrt t)⁻¹ * t * brownianHeatKernel t 0) *
            (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))))) := by
          rw [hsqrt_cancel]
      _ = (Real.sqrt t)⁻¹ * ∫ _ in Set.Ioo (0 : ℝ) t,
            (brownianHeatKernel t 0 *
              (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3)))))) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal ht.le, smul_eq_mul]; ring
      _ ≤ (Real.sqrt t)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
              reflectedHeatKernel (t - s) z x :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              hint_s measurableSet_Ioo fun s hs ↦ hinner_lower ht4u s hs.1 hs.2)
            (by positivity)

/-- **Small-Time Limit of the Dirichlet Trace Variance Main Term**: for `β > 0` and a standard
Brownian motion `B` with measurable marginals and continuous paths,
`dirichletVarianceMainTerm β B P_B t → 1 / (2 * π * β)` as `t → 0⁺`. -/
theorem tendsto_dirichletVarianceMainTerm {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β) {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous (B · ω)) :
    Tendsto (dirichletVarianceMainTerm β B P_B) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (2 * Real.pi * β))) := by
  let F : ℝ → ℝ → ℝ := fun t u ↦ ((Real.sqrt t)⁻¹ * mainTermDensity t (u / t)) ^ 2
  let limF : ℝ → ℝ := fun u ↦ (1 / (2 * Real.pi)) * Real.exp (-u)
  let dom : ℝ → ℝ := fun u ↦ (1 / (2 * Real.pi)) *
    (2 * Real.exp (1 / 16 : ℝ) * Real.exp (-u) +
      2 * (Real.sqrt 2 + 2) ^ 2 * Real.exp (-2 * u ^ 2))
  have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) volume := by
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * u ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
      simpa [neg_mul] using (integrable_exp_neg_mul_sq two_pos).integrableOn
    exact ((hexp_int.const_mul _).add (h2.const_mul _)).const_mul _
  have hlim_int : (∫ u in Set.Ioi (0 : ℝ), limF u) = 1 / (2 * Real.pi) := by
    dsimp only [limF]
    rw [integral_const_mul]
    have hexp : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
      have h1 := lintegral_Ioi_exp_neg_mul_le one_pos
      have h1' : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u))) =
          ENNReal.ofReal 1 := by
        simpa only [neg_one_mul, inv_one] using h1
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at h1'
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        zero_le_one).mp h1'
    rw [hexp, mul_one]
  have hF_lim : Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F t u) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (2 * Real.pi))) := by
    rw [← hlim_int]
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact ((continuous_const.mul ((continuous_mainTermDensity t).comp
        (continuous_id.div_const t))).pow 2).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hG_nn : 0 ≤ (Real.sqrt t)⁻¹ * mainTermDensity t (u / t) :=
        mul_nonneg (by positivity) (mainTermDensity_nonneg _ _)
      have hG_le := (scaled_mainTermDensity_bounds ht.1 ht.2 hu).1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [F, dom]
      have hsq_pi : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = 1 / (2 * Real.pi) := by
        rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
      have h2ab (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        nlinarith [sq_nonneg (a - b)]
      calc ((Real.sqrt t)⁻¹ * mainTermDensity t (u / t)) ^ 2
          ≤ ((Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-u / 2 + 1 / 32) + (Real.sqrt 2 + 2) * Real.exp (-u ^ 2))) ^ 2 :=
            pow_le_pow_left₀ hG_nn hG_le 2
        _ = (1 / (2 * Real.pi)) *
              (Real.exp (-u / 2 + 1 / 32) + (Real.sqrt 2 + 2) * Real.exp (-u ^ 2)) ^ 2 := by
            rw [mul_pow, hsq_pi]
        _ ≤ (1 / (2 * Real.pi)) *
              (2 * Real.exp (-u / 2 + 1 / 32) ^ 2 +
                2 * ((Real.sqrt 2 + 2) * Real.exp (-u ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_left (h2ab _ _) (by positivity)
        _ = (1 / (2 * Real.pi)) *
              (2 * Real.exp (1 / 16 : ℝ) * Real.exp (-u) +
                2 * (Real.sqrt 2 + 2) ^ 2 * Real.exp (-2 * u ^ 2)) := by
            congr 1
            have he1 : Real.exp (-u / 2 + 1 / 32) ^ 2 =
                Real.exp (1 / 16 : ℝ) * Real.exp (-u) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
            have he2 : ((Real.sqrt 2 + 2) * Real.exp (-u ^ 2)) ^ 2 =
                (Real.sqrt 2 + 2) ^ 2 * Real.exp (-2 * u ^ 2) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
            rw [he1, he2]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hG_tendsto : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * mainTermDensity t (u / t))
          (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u / 2))) := by
        have ht3_nhds : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝 0) (𝓝 (0 ^ 3)) := (continuous_pow 3).tendsto 0
          rw [zero_pow (by norm_num : 3 ≠ 0)] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        have ht3 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht3_nhds
            (Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦ pow_pos ht 3)
        have hinv1 : Tendsto (fun t : ℝ ↦ -(u ^ 2 / (4 * t ^ 3))) (𝓝[>] (0 : ℝ)) atBot := by
          have h4t3 : Tendsto (fun t : ℝ ↦ 4 * t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa only [mul_zero] using ht3_nhds.const_mul 4)
              (Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦
                mul_pos (by norm_num) (pow_pos ht 3))
          have h1 : Tendsto (fun t : ℝ ↦ (4 * t ^ 3)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
            Tendsto.inv_tendsto_nhdsGT_zero h4t3
          have hneg : Tendsto (fun t : ℝ ↦ -(u ^ 2 * (4 * t ^ 3)⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
            tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop (sq_pos_of_pos hu))
          exact hneg.congr fun t ↦ by rw [div_eq_mul_inv]
        have hinv2 : Tendsto (fun t : ℝ ↦ -(u ^ 2 / t ^ 3)) (𝓝[>] (0 : ℝ)) atBot := by
          have h1 : Tendsto (fun t : ℝ ↦ (t ^ 3)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
            Tendsto.inv_tendsto_nhdsGT_zero ht3
          have hneg : Tendsto (fun t : ℝ ↦ -(u ^ 2 * (t ^ 3)⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
            tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop (sq_pos_of_pos hu))
          exact hneg.congr fun t ↦ by rw [div_eq_mul_inv]
        have hlow : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-u / 2) * (1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3))))))
            (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u / 2))) := by
          have hsub : Tendsto (fun t : ℝ ↦
              1 - Real.sqrt 2 * Real.exp (-(u ^ 2 / (4 * t ^ 3)))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
            simpa only [mul_zero, sub_zero, Function.comp_apply] using
              tendsto_const_nhds.sub
                ((Real.tendsto_exp_atBot.comp hinv1).const_mul (Real.sqrt 2))
          simpa only [mul_one] using
            (hsub.const_mul (Real.exp (-u / 2))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
        have hhigh : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-u / 2 + t ^ 3 / 32) +
                (Real.sqrt 2 + 2) * Real.exp (-(u ^ 2 / t ^ 3))))
            (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u / 2))) := by
          have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-u / 2 + t ^ 3 / 32)) (𝓝[>] (0 : ℝ))
              (𝓝 (Real.exp (-u / 2))) := by
            have harg : Tendsto (fun t : ℝ ↦ -u / 2 + t ^ 3 / 32) (𝓝[>] (0 : ℝ))
                (𝓝 (-u / 2)) := by
              simpa only [zero_div, add_zero] using
                tendsto_const_nhds.add (ht3_nhds.div_const 32)
            exact (Real.continuous_exp.tendsto _).comp harg
          simpa only [mul_zero, add_zero, Function.comp_apply] using
            (he1.add ((Real.tendsto_exp_atBot.comp hinv2).const_mul
              (Real.sqrt 2 + 2))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
        · filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4)
            hu))] with t ht
          exact ((scaled_mainTermDensity_bounds ht.1 (ht.2.trans (min_le_left _ _)) hu).2
            (ht.2.trans (min_le_right _ _))).1
        · filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 4)
            hu))] with t ht
          exact ((scaled_mainTermDensity_bounds ht.1 (ht.2.trans (min_le_left _ _)) hu).2
            (ht.2.trans (min_le_right _ _))).2
      have hsq : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u / 2)) ^ 2 = limF u := by
        dsimp only [limF]
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, one_div]
        congr 2; ring
      rw [← hsq]
      exact (continuous_pow 2).tendsto _ |>.comp hG_tendsto
  have hmain_eq : dirichletVarianceMainTerm β B P_B =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (1 / β) * ∫ u in Set.Ioi (0 : ℝ), F t u := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [dirichletVarianceMainTerm_eq_integral_sq hβ hB hBm hBc ht.1 ht.2]
    congr 1
    have hcov := integral_comp_mul_left_Ioi (fun z : ℝ ↦ mainTermDensity t z ^ 2) 0
      (inv_pos.mpr ht.1)
    rw [mul_zero, inv_inv, smul_eq_mul] at hcov
    have hF_rew (u : ℝ) : F t u = t⁻¹ * mainTermDensity t (t⁻¹ * u) ^ 2 := by
      dsimp only [F]
      rw [mul_pow, inv_pow, Real.sq_sqrt ht.1.le, div_eq_inv_mul]
    simp_rw [hF_rew]
    rw [integral_const_mul, hcov, inv_mul_cancel_left₀ ht.1.ne']
  have hlim_β : Tendsto (fun t : ℝ ↦ (1 / β) * ∫ u in Set.Ioi (0 : ℝ), F t u) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (2 * Real.pi * β))) := by
    rw [show 1 / (2 * Real.pi * β) = (1 / β) * (1 / (2 * Real.pi)) by ring]
    exact hF_lim.const_mul (1 / β)
  exact hlim_β.congr' hmain_eq.symm

/-! ### 3. Main Theorem: Small-Time Variance Limit from the Dirichlet Feynman–Kac Trace Formula -/

/-- **Small-Time Variance Limit from the Dirichlet Feynman–Kac Trace Formula**:
for any `β > 0`, standard Brownian motions `W` (white noise) and `B` (bridge driver with measurable
marginals and continuous paths), if `Z t` satisfies the Dirichlet (`w = ⊤`) Feynman–Kac trace
representation at time `2 * t` for all `t > 0`, then
`variance (Z t) P_W → 1 / (2 * π * β)` as `t → 0⁺`. -/
theorem tendsto_variance_of_feynmanKac_dirichlet {Ω_W Ω_B : Type*} [MeasurableSpace Ω_W]
    [MeasurableSpace Ω_B] {P_W : Measure Ω_W} {P_B : Measure Ω_B} {β : ℝ} (hβ : 0 < β)
    {W : ℝ≥0 → Ω_W → ℝ} (hW : IsBrownianReal W P_W) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B) (hB_meas : ∀ s : ℝ≥0, Measurable (B s))
    (hB_cont : ∀ ω, Continuous (B · ω)) {Z : ℝ → Ω_W → ℝ}
    (hZ : ∀ {t : ℝ}, 0 < t →
      ∀ᵐ ω ∂P_W, Z t ω = ∫ x in Set.Ioi (0 : ℝ),
        reflectedHeatKernel (2 * t) x x *
          ∫ ω_X : Ω_B × ℝ, Real.exp (-(1 / 2 : ℝ) *
              halfLineInner (reflectedLocalTime (2 * t) x B ω_X) airyPotential -
              (1 / 2 : ℝ) * saoWhiteNoise β W (reflectedLocalTime (2 * t) x B ω_X) ω) *
            boundaryKillWeight ⊤ (originBoundaryLocalTime (2 * t) x B ω_X)
            ∂(reflectedBridgeMeasure P_B)) :
    Tendsto (fun t : ℝ ↦ variance (Z t) P_W) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (2 * Real.pi * β))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_dirichletVariance_sub_mainTerm_le hβ hB hB_meas hB_cont
  have h2t_nhds : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 (2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto (fun t : ℝ ↦ dirichletVarianceMainTerm β B P_B (2 * t))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * Real.pi * β))) := by
    have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2t_nhds
        (Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦ mul_pos two_pos ht)
    exact (tendsto_dirichletVarianceMainTerm hβ hB hB_meas hB_cont).comp h2t
  have herr : Tendsto (fun t : ℝ ↦ C * (2 * t) ^ (3 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ (2 * t) ^ (3 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0
      rw [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] at hc
      exact hc.comp h2t_nhds
    simpa only [mul_zero] using hpow.const_mul C
  have hlow : Tendsto (fun t : ℝ ↦
      dirichletVarianceMainTerm β B P_B (2 * t) - C * (2 * t) ^ (3 / 2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * Real.pi * β))) := by
    simpa only [sub_zero] using hmain.sub herr
  have hhigh : Tendsto (fun t : ℝ ↦
      dirichletVarianceMainTerm β B P_B (2 * t) + C * (2 * t) ^ (3 / 2 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * Real.pi * β))) := by
    simpa only [add_zero] using hmain.add herr
  have hbd_ae : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |variance (Z t) P_W - dirichletVarianceMainTerm β B P_B (2 * t)| ≤
        C * (2 * t) ^ (3 / 2 : ℝ) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have h2t : 0 < 2 * t := by linarith [ht.1]
    have h2t1 : 2 * t ≤ 1 := by linarith [ht.2]
    rw [(dirichletVariance_eq_toReal hβ hW hW_meas hB hB_meas hB_cont h2t h2t1 (hZ ht.1)).1]
    exact (hC h2t h2t1).2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hbd_ae.mono fun t ht ↦ by linarith [(abs_le.mp ht).1])
    (hbd_ae.mono fun t ht ↦ by linarith [(abs_le.mp ht).2])

end VarianceMainTermLimit

end PaperLib.Probability
