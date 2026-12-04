module

public import PaperLib.Probability.RandomMatrix.AiryVarianceError

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.BrownianMotion.Bridge
import PaperLib.Probability.StochasticAiry.LocalTimeConvergence

/-!
# Reflected Brownian Bridge Marginal Density and Frozen-Weight Occupation Profile

Establishes the reflected heat-kernel semigroup identity and `L²((0, ∞))` Schur contraction,
identifies the mollified occupation density `reflectedMollifiedOcc` as the reflected heat-kernel
convolution of `reflectedLocalTime`, derives the exact one-dimensional marginal density of
`reflectedBrownianBridge t x B`, and defines and analyzes the frozen-weight occupation density
`mainTermDensity t z` together with the approximate identity property of `reflectedHeatKernel`.

## Main declarations

* `PaperLib.Probability.integral_Ioi_reflectedHeatKernel_mul`: Chapman–Kolmogorov semigroup
  identity for `reflectedHeatKernel` on `(0, ∞)`.
* `PaperLib.Probability.lintegral_Ioi_sq_reflectedHeatKernel_lintegral_le`: Schur `L²((0, ∞))`
  contraction for the reflected heat kernel operator in `ℝ≥0∞`.
* `PaperLib.Probability.halfLineL2NormSq_reflectedMollifiedOcc_le_ae`: almost-sure monotonicity
  `halfLineL2NormSq (reflectedMollifiedOcc ...) ≤ halfLineL2NormSq (reflectedLocalTime ...)`.
* `PaperLib.Probability.lintegral_reflectedBrownianBridge_eval`: exact 1D marginal density
  `p_t^+(x, x) · E[f(X_t^{x,x}(s))] = ∫_{z > 0} p_s^+(x, z) · p_{t-s}^+(z, x) · f(z) dz`.
* `PaperLib.Probability.mainTermDensity`: the frozen-weight reflected-bridge occupation density
  `ρ_t(z) = ∫ s ∈ (0, t), ∫ x > 0, exp(-(1/2) t x) · p_s^+(x, z) · p_{t-s}^+(z, x)`.
* `PaperLib.Probability.continuous_mainTermDensity`: continuity of `z ↦ mainTermDensity t z`.
* `PaperLib.Probability.tendsto_integral_Ioi_reflectedHeatKernel_mul`: approximate identity
  property of `reflectedHeatKernel (localTimeScale n)` on `(0, ∞)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace PaperLib.Probability

section ReflectedBridgeDensity

/-! ### 1. Reflected Heat Kernel Semigroup and Schur `L²` Contraction -/

private lemma integral_Ioi_add_neg_eq_integral {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ b in Set.Ioi (0 : ℝ), (f b + f (-b))) = ∫ b : ℝ, f b := by
  have hneg_int : IntegrableOn (fun b : ℝ ↦ f (-b)) (Set.Ioi (0 : ℝ)) volume :=
    (hf.comp_neg).integrableOn
  rw [integral_add hf.integrableOn hneg_int]
  have hneg : (∫ b in Set.Ioi (0 : ℝ), f (-b)) = ∫ b in Set.Iio (0 : ℝ), f b := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ioi (0 : ℝ)))
        (volume.restrict (Set.Iio (0 : ℝ))) := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Set.Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Set.Iio (0 : ℝ)) := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
        exact and_congr_right' neg_lt_zero.symm
      rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
        Measure.map_neg_eq_self]
    exact hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  rw [hneg, add_comm, ← setIntegral_union
    (disjoint_left.mpr fun z (hz1 : z < 0) (hz2 : 0 < z) ↦ hz1.not_gt hz2)
    measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext z
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ h (Or.inr hp))
        (not_lt.mp fun hn ↦ h (Or.inl hn)), fun h ↦ by subst h; simp⟩
    rw [ae_eq_univ, hcompl, Real.volume_singleton]
  rw [setIntegral_congr_set hunion, setIntegral_univ]

private lemma integrable_brownianHeatKernel_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y z : ℝ) :
    Integrable (fun b : ℝ ↦ brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b))
      volume := by
  have h1 : Integrable (fun b : ℝ ↦ brownianHeatKernel α (y - b)) volume := by
    have h := (integrable_gaussianPDFReal 0 ⟨α, hα.le⟩).comp_sub_left y
    refine h.congr (Eventually.of_forall fun b ↦ ?_)
    exact (brownianHeatKernel_eq_gaussianPDFReal (t := ⟨α, hα.le⟩)
      (Subtype.mk_lt_mk.mpr hα) (y - b)).symm
  have hbound : ∀ b : ℝ, ‖brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b)‖ ≤
      (Real.sqrt (2 * Real.pi * β))⁻¹ * brownianHeatKernel α (y - b) := fun b ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (brownianHeatKernel_nonneg _ _)
      (brownianHeatKernel_nonneg _ _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (brownianHeatKernel_le_of_pos hβ _)
      (brownianHeatKernel_nonneg _ _)
  have hm : Measurable (fun b : ℝ ↦ brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b)) :=
    (measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
    (measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id)))
  exact (h1.const_mul _).mono' hm.aestronglyMeasurable (Eventually.of_forall hbound)

/-- Chapman–Kolmogorov semigroup identity for the reflected heat kernel on `(0, ∞)`. -/
theorem integral_Ioi_reflectedHeatKernel_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y a : ℝ) :
    (∫ b in Set.Ioi (0 : ℝ), reflectedHeatKernel α y b * reflectedHeatKernel β b a) =
      reflectedHeatKernel (α + β) y a := by
  let f1 (b : ℝ) := brownianHeatKernel α (y - b) * brownianHeatKernel β (a - b)
  let f2 (b : ℝ) := brownianHeatKernel α (y - b) * brownianHeatKernel β (-a - b)
  have hrew (b : ℝ) : reflectedHeatKernel α y b * reflectedHeatKernel β b a =
      (f1 b + f1 (-b)) + (f2 b + f2 (-b)) := by
    dsimp only [f1, f2]
    rw [reflectedHeatKernel_def, reflectedHeatKernel_def]
    have hb1 : brownianHeatKernel β (b - a) = brownianHeatKernel β (a - b) := by
      rw [← brownianHeatKernel_neg, neg_sub]
    have hb2 : brownianHeatKernel β (b + a) = brownianHeatKernel β (-a - b) := by
      rw [← brownianHeatKernel_neg]; congr 1; ring
    have hb3 : brownianHeatKernel β (a - (-b)) = brownianHeatKernel β (b + a) := by
      congr 1; ring
    have hb4 : brownianHeatKernel β (-a - (-b)) = brownianHeatKernel β (b - a) := by
      congr 1; ring
    have hy : y - (-b) = y + b := by ring
    rw [hy, hb3, hb4, hb1, hb2]; ring
  simp_rw [hrew]
  have hi1 : Integrable f1 volume := integrable_brownianHeatKernel_mul hα hβ y a
  have hi2 : Integrable f2 volume := integrable_brownianHeatKernel_mul hα hβ y (-a)
  have hi1_sum : IntegrableOn (fun b ↦ f1 b + f1 (-b)) (Set.Ioi (0 : ℝ)) volume :=
    hi1.integrableOn.add hi1.comp_neg.integrableOn
  have hi2_sum : IntegrableOn (fun b ↦ f2 b + f2 (-b)) (Set.Ioi (0 : ℝ)) volume :=
    hi2.integrableOn.add hi2.comp_neg.integrableOn
  rw [integral_add hi1_sum hi2_sum,
    integral_Ioi_add_neg_eq_integral hi1, integral_Ioi_add_neg_eq_integral hi2]
  dsimp only [f1, f2]
  rw [integral_brownianHeatKernel_mul_eq hα hβ y a,
    integral_brownianHeatKernel_mul_eq hα hβ y (-a),
    sub_neg_eq_add, reflectedHeatKernel_def]

private lemma lintegral_Ioi_reflectedHeatKernel_eq_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε x b)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_reflectedHeatKernel hε x).integrableOn
    (Eventually.of_forall fun _ ↦ reflectedHeatKernel_nonneg _ _ _),
    integral_Ioi_reflectedHeatKernel_eq_one hε x, ENNReal.ofReal_one]

/-- Schur `L²((0, ∞))` contraction for the reflected heat kernel operator in `ℝ≥0∞`. -/
theorem lintegral_Ioi_sq_reflectedHeatKernel_lintegral_le {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ a in Set.Ioi (0 : ℝ),
        (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b) ^ (2 : ℝ)) ≤
      ∫⁻ b in Set.Ioi (0 : ℝ), g b ^ (2 : ℝ) := by
  have hp2 : Real.HolderConjugate (2 : ℝ) (2 : ℝ) := by
    constructor <;> norm_num
  have hinner (a : ℝ) :
      (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b) ^ (2 : ℝ) ≤
        ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ) := by
    let u : ℝ → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (reflectedHeatKernel ε a b) ^ (1 / 2 : ℝ)
    let v : ℝ → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (reflectedHeatKernel ε a b) ^ (1 / 2 : ℝ) * g b
    have hu_m : Measurable u := (ENNReal.measurable_ofReal.comp
      (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).pow_const _
    have hv_m : Measurable v := hu_m.mul hg
    have huv (b : ℝ) : ENNReal.ofReal (reflectedHeatKernel ε a b) * g b = u b * v b := by
      dsimp only [u, v]
      have hhalf : ENNReal.ofReal (reflectedHeatKernel ε a b) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (reflectedHeatKernel ε a b) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (reflectedHeatKernel ε a b) := by
        rw [← ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (reflectedHeatKernel ε a b))
          (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
        norm_num
      rw [← mul_assoc, hhalf]
    have hu2 (b : ℝ) : u b ^ (2 : ℝ) = ENNReal.ofReal (reflectedHeatKernel ε a b) := by
      dsimp only [u]
      rw [← ENNReal.rpow_mul]; norm_num
    have hv2 (b : ℝ) : v b ^ (2 : ℝ) =
        ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ) := by
      dsimp only [v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioi (0 : ℝ))) hp2
      hu_m.aemeasurable hv_m.aemeasurable
    have hcs' : (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b) ≤
        (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by
      calc (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b)
          = ∫⁻ b in Set.Ioi (0 : ℝ), u b * v b := lintegral_congr huv
        _ ≤ (∫⁻ b in Set.Ioi (0 : ℝ), u b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫⁻ b in Set.Ioi (0 : ℝ), v b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
        _ = (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b)) ^ (1 / 2 : ℝ) *
              (∫⁻ b in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [lintegral_congr hu2, lintegral_congr hv2]
        _ = (∫⁻ b in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [lintegral_Ioi_reflectedHeatKernel_eq_one hε a, ENNReal.one_rpow, one_mul]
    calc (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b) ^ (2 : ℝ)
        ≤ ((∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) *
            g b ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hcs' (by norm_num)
      _ = ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) *
            g b ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (reflectedHeatKernel ε p.1 p.2) * g p.2 ^ (2 : ℝ)) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk measurable_id))).mul
    ((hg.comp measurable_snd).pow_const _)
  calc (∫⁻ a in Set.Ioi (0 : ℝ),
          (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel ε a b) * g b) ^ (2 : ℝ))
      ≤ ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioi fun a _ ↦ hinner a
    _ = ∫⁻ b in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel ε a b) * g b ^ (2 : ℝ) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ b in Set.Ioi (0 : ℝ), g b ^ (2 : ℝ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun b _ ↦ ?_
        have hkm : Measurable (fun a : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel ε b a)) :=
          ENNReal.measurable_ofReal.comp (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        simp_rw [reflectedHeatKernel_symm ε _ b]
        rw [lintegral_mul_const _ hkm, lintegral_Ioi_reflectedHeatKernel_eq_one hε b, one_mul]

/-! ### 2. Mollified Local Time as Heat-Kernel Convolution of `reflectedLocalTime` -/

private lemma reflectedMollifiedOcc_eq_integral_reflectedLocalTime_ae {Ω_B : Type*}
    [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hBm : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂(reflectedBridgeMeasure P_B), ∀ (n : ℕ) (a : ℝ),
      reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a =
        ∫ b in Set.Ioi (0 : ℝ),
          reflectedHeatKernel (localTimeScale n) a b * reflectedLocalTime t x B ω b := by
  filter_upwards [tendsto_reflectedMollifiedOcc_L2_ae hB hBm ht hx] with ω hL2 n a
  let X : ℝ≥0 → ℝ := fun s ↦ reflectedBrownianBridge t x B s ω
  have hXc : Continuous X := continuous_reflectedBrownianBridge t x B ω
  let k : ℝ → ℝ := fun b ↦ reflectedHeatKernel (localTimeScale n) a b
  have hk_m : Measurable k := measurable_uncurry_reflectedHeatKernel.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hk_lp : MemLp k 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hk_int : Integrable k (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrable_reflectedHeatKernel (localTimeScale_pos n) a).integrableOn
    have hk_sq : Integrable (fun b ↦ ‖k b‖ ^ 2) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hbd (b : ℝ) : ‖‖k b‖ ^ 2‖ ≤
          (2 / Real.sqrt (2 * Real.pi * localTimeScale n)) * k b := by
        rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _),
          sq]
        exact mul_le_mul_of_nonneg_right (reflectedHeatKernel_le (localTimeScale_pos n) a b)
          (reflectedHeatKernel_nonneg _ _ _)
      exact (hk_int.const_mul _).mono' (hk_m.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall hbd)
    exact (memLp_two_iff_integrable_sq_norm hk_m.aestronglyMeasurable).mpr hk_sq
  have hlhs_lim : Tendsto (fun m : ℕ ↦ ∫ b in Set.Ioi (0 : ℝ), k b * reflectedMollifiedOcc X t m b)
      atTop (𝓝 (∫ b in Set.Ioi (0 : ℝ), k b * reflectedLocalTime t x B ω b)) := by
    have hcont_inner : Continuous
        (fun f : Lp ℝ 2 saoHalfLineMeasure ↦ @inner ℝ _ _ (hk_lp.toLp k) f) :=
      (continuous_const (y := hk_lp.toLp k)).inner (𝕜 := ℝ) continuous_id
    have hinner := hcont_inner.continuousAt.tendsto.comp hL2
    have heq (m : ℕ) :
        @inner ℝ _ _ (hk_lp.toLp k)
          ((memLp_reflectedMollifiedOcc hXc.measurable t m).toLp
            (reflectedMollifiedOcc X t m)) =
          ∫ b in Set.Ioi (0 : ℝ), k b * reflectedMollifiedOcc X t m b := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp,
        (memLp_reflectedMollifiedOcc hXc.measurable t m).coeFn_toLp] with b hb1 hb2
      rw [RCLike.inner_apply, conj_trivial, hb1, hb2, mul_comm]
    have heqL : @inner ℝ _ _ (hk_lp.toLp k)
          ((memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)) =
        ∫ b in Set.Ioi (0 : ℝ), k b * reflectedLocalTime t x B ω b := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp.coeFn_toLp,
        (memLp_reflectedLocalTime t x B ω).coeFn_toLp] with b hb1 hb2
      rw [RCLike.inner_apply, conj_trivial, hb1, hb2, mul_comm]
    rw [heqL] at hinner
    exact hinner.congr fun m ↦ heq m
  have hfub (m : ℕ) :
      (∫ b in Set.Ioi (0 : ℝ), k b * reflectedMollifiedOcc X t m b) =
        ∫ s in Set.Ioc (0 : ℝ) t,
          reflectedHeatKernel (localTimeScale m + localTimeScale n) (X s.toNNReal) a := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        k p.1 * reflectedHeatKernel (localTimeScale m) (X p.2.toNNReal) p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦
          k p.1 * reflectedHeatKernel (localTimeScale m) (X p.2.toNNReal) p.1) :=
        (hk_m.comp measurable_fst).mul
          (measurable_uncurry_reflectedHeatKernel.comp
            (measurable_const.prodMk
              ((hXc.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).prodMk
                measurable_fst)))
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          (2 / Real.sqrt (2 * Real.pi * localTimeScale m)) * k p.1)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
        have h1 : Integrable (fun b : ℝ ↦ (2 / Real.sqrt (2 * Real.pi * localTimeScale m)) * k b)
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          (integrable_reflectedHeatKernel (localTimeScale_pos n) a).integrableOn.const_mul _
        have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        simpa [mul_one] using h1.mul_prod h2
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
        (reflectedHeatKernel_nonneg _ _ _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (reflectedHeatKernel_le (localTimeScale_pos m) _ _)
        (reflectedHeatKernel_nonneg _ _ _)
    have hrew : (∫ b in Set.Ioi (0 : ℝ), k b * reflectedMollifiedOcc X t m b) =
        ∫ b in Set.Ioi (0 : ℝ), ∫ s in Set.Ioc (0 : ℝ) t,
          k b * reflectedHeatKernel (localTimeScale m) (X s.toNNReal) b := by
      refine setIntegral_congr_fun measurableSet_Ioi fun b _ ↦ ?_
      rw [reflectedMollifiedOcc_def, integral_const_mul]
    rw [hrew, integral_integral_swap hprod_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hsymm (b : ℝ) : k b * reflectedHeatKernel (localTimeScale m) (X s.toNNReal) b =
        reflectedHeatKernel (localTimeScale m) (X s.toNNReal) b *
          reflectedHeatKernel (localTimeScale n) b a := by
      dsimp only [k]; rw [mul_comm, reflectedHeatKernel_symm (localTimeScale n) a b]
    simp_rw [hsymm]
    exact integral_Ioi_reflectedHeatKernel_mul (localTimeScale_pos m) (localTimeScale_pos n) _ _
  have hrhs_lim : Tendsto (fun m : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) t,
        reflectedHeatKernel (localTimeScale m + localTimeScale n) (X s.toNNReal) a)
      atTop (𝓝 (reflectedMollifiedOcc X t n a)) := by
    rw [reflectedMollifiedOcc_def]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ 2 / Real.sqrt (2 * Real.pi * localTimeScale n)) ?_ ?_ ?_ ?_
    · intro m
      exact (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk
          ((hXc.measurable.comp measurable_real_toNNReal).prodMk
            measurable_const))).aestronglyMeasurable
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · intro m
      refine Eventually.of_forall fun s ↦ ?_
      have hpos : 0 < localTimeScale m + localTimeScale n :=
        add_pos (localTimeScale_pos m) (localTimeScale_pos n)
      have hn_pos : 0 < localTimeScale n := localTimeScale_pos n
      rw [Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _)]
      calc reflectedHeatKernel (localTimeScale m + localTimeScale n) (X s.toNNReal) a
          ≤ 2 / Real.sqrt (2 * Real.pi * (localTimeScale m + localTimeScale n)) :=
            reflectedHeatKernel_le hpos _ _
        _ ≤ 2 / Real.sqrt (2 * Real.pi * localTimeScale n) := by
            have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * localTimeScale n) := by positivity
            gcongr
            linarith [localTimeScale_pos m]
    · refine Eventually.of_forall fun s ↦ ?_
      have hε : Tendsto (fun m ↦ localTimeScale m + localTimeScale n) atTop
          (𝓝 (localTimeScale n)) := by
        simpa using tendsto_localTimeScale.add tendsto_const_nhds
      have hcont_b (z : ℝ) : ContinuousAt (fun ε : ℝ ↦ brownianHeatKernel ε z)
          (localTimeScale n) := by
        have hpos : 0 < localTimeScale n := localTimeScale_pos n
        have hEq : (fun ε : ℝ ↦ brownianHeatKernel ε z) =ᶠ[𝓝 (localTimeScale n)]
            (fun ε : ℝ ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-z ^ 2 / (2 * ε))) := by
          filter_upwards [Ioi_mem_nhds hpos] with ε hε_pos
          exact brownianHeatKernel_eq_of_pos hε_pos z
        refine ContinuousAt.congr ?_ hEq.symm
        have h1 : ContinuousAt (fun ε : ℝ ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹)
            (localTimeScale n) :=
          (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.inv₀
            (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hpos)).ne'
        have h2 : ContinuousAt (fun ε : ℝ ↦ Real.exp (-z ^ 2 / (2 * ε)))
            (localTimeScale n) :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
              (mul_pos two_pos hpos).ne')
        exact h1.mul h2
      simp_rw [reflectedHeatKernel_def]
      exact ((hcont_b (X s.toNNReal - a)).add (hcont_b (X s.toNNReal + a))).tendsto.comp hε
  simp_rw [hfub] at hlhs_lim
  exact tendsto_nhds_unique hrhs_lim hlhs_lim

/-- Almost-sure monotonicity of the `L²((0, ∞))` norm squared under heat-kernel mollification:
`‖g_n^+(X_t^{x,x})‖_{L²}^2 ≤ ‖L_t(X_t^{x,x})‖_{L²}^2` for all `n` simultaneously. -/
theorem halfLineL2NormSq_reflectedMollifiedOcc_le_ae {Ω_B : Type*}
    [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ}
    (hB : IsBrownianReal B P_B) (hBm : ∀ s : ℝ≥0, Measurable (B s))
    {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂(reflectedBridgeMeasure P_B), ∀ n : ℕ,
      halfLineL2NormSq (reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n) ≤
        halfLineL2NormSq (reflectedLocalTime t x B ω) := by
  filter_upwards [reflectedMollifiedOcc_eq_integral_reflectedLocalTime_ae hB hBm ht hx]
    with ω hω n
  have hXc := continuous_reflectedBrownianBridge t x B ω
  have hg_sq : IntegrableOn (fun a ↦
      reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := (memLp_two_iff_integrable_sq_norm
      (memLp_reflectedMollifiedOcc hXc.measurable t n).aestronglyMeasurable).mp
      (memLp_reflectedMollifiedOcc hXc.measurable t n)
    exact h.congr (Eventually.of_forall fun a ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hL_sq : IntegrableOn (fun b ↦ reflectedLocalTime t x B ω b ^ 2)
      (Set.Ioi (0 : ℝ)) volume := by
    have h := (memLp_two_iff_integrable_sq_norm
      (memLp_reflectedLocalTime t x B ω).aestronglyMeasurable).mp
      (memLp_reflectedLocalTime t x B ω)
    exact h.congr (Eventually.of_forall fun b ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  let L_mk : ℝ → ℝ := (memLp_reflectedLocalTime t x B ω).aestronglyMeasurable.mk _
  have hL_m : Measurable (fun b ↦ ENNReal.ofReal (L_mk b)) :=
    (memLp_reflectedLocalTime t x B ω).aestronglyMeasurable.measurable_mk.ennreal_ofReal
  have hschur : (∫⁻ a in Set.Ioi (0 : ℝ),
        ENNReal.ofReal
          (reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a ^ 2)) ≤
      ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedLocalTime t x B ω b ^ 2) := by
    have hpt (a : ℝ) :
        ENNReal.ofReal
            (reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a ^ 2) =
          (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a b) *
            ENNReal.ofReal (reflectedLocalTime t x B ω b)) ^ (2 : ℝ) := by
      have hint_nn : 0 ≤ ∫ b in Set.Ioi (0 : ℝ),
          reflectedHeatKernel (localTimeScale n) a b * reflectedLocalTime t x B ω b :=
        integral_nonneg fun _ ↦
          mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (reflectedLocalTime_nonneg _ _ _ _ _)
      rw [hω n a, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow hint_nn]
      congr 1
      have hint : IntegrableOn (fun b ↦ reflectedHeatKernel (localTimeScale n) a b *
          reflectedLocalTime t x B ω b) (Set.Ioi (0 : ℝ)) volume := by
        have hk_lp : MemLp (fun b ↦ reflectedHeatKernel (localTimeScale n) a b) 2
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
          have hk_m : Measurable (fun b ↦ reflectedHeatKernel (localTimeScale n) a b) :=
            measurable_uncurry_reflectedHeatKernel.comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hk_int : IntegrableOn (fun b ↦ reflectedHeatKernel (localTimeScale n) a b)
              (Set.Ioi (0 : ℝ)) volume :=
            (integrable_reflectedHeatKernel (localTimeScale_pos n) a).integrableOn
          refine (memLp_two_iff_integrable_sq_norm hk_m.aestronglyMeasurable).mpr ?_
          exact (hk_int.const_mul (2 / Real.sqrt (2 * Real.pi * localTimeScale n))).mono'
            (hk_m.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun b ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _),
                Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _), sq]
              exact mul_le_mul_of_nonneg_right
                (reflectedHeatKernel_le (localTimeScale_pos n) a b)
                (reflectedHeatKernel_nonneg _ _ _))
        exact hk_lp.integrable_mul (memLp_reflectedLocalTime t x B ω)
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun b ↦
        mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (reflectedLocalTime_nonneg _ _ _ _ _))]
      refine lintegral_congr fun b ↦ ?_
      rw [ENNReal.ofReal_mul (reflectedHeatKernel_nonneg _ _ _)]
    have hL_ae : (fun b ↦ reflectedLocalTime t x B ω b) =ᵐ[volume.restrict (Set.Ioi 0)] L_mk :=
      (memLp_reflectedLocalTime t x B ω).aestronglyMeasurable.ae_eq_mk
    simp_rw [hpt]
    have h1 : (∫⁻ a in Set.Ioi (0 : ℝ),
        (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a b) *
          ENNReal.ofReal (reflectedLocalTime t x B ω b)) ^ (2 : ℝ)) =
        ∫⁻ a in Set.Ioi (0 : ℝ),
          (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedHeatKernel (localTimeScale n) a b) *
            ENNReal.ofReal (L_mk b)) ^ (2 : ℝ) := by
      refine lintegral_congr fun a ↦ ?_
      congr 1
      exact lintegral_congr_ae (hL_ae.mono fun b hb ↦ by dsimp only at hb ⊢; rw [hb])
    have h2 : (∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (reflectedLocalTime t x B ω b ^ 2)) =
        ∫⁻ b in Set.Ioi (0 : ℝ), ENNReal.ofReal (L_mk b) ^ (2 : ℝ) := by
      refine lintegral_congr_ae (hL_ae.mono fun b hb ↦ ?_)
      dsimp only at hb ⊢
      rw [← hb, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (reflectedLocalTime_nonneg _ _ _ _ _)]
    rw [h1, h2]
    exact lintegral_Ioi_sq_reflectedHeatKernel_lintegral_le (localTimeScale_pos n) hL_m
  rw [halfLineL2NormSq_def, halfLineL2NormSq_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_sq (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hL_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    at hschur
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hschur

/-! ### 3. Exact Gaussian Product Identities and 1D Marginal Density of `reflectedBrownianBridge` -/

/-- Exact diagonal Gaussian product identity for Brownian bridge marginal density. -/
theorem brownianHeatKernel_mul_gaussianPDFReal_diag {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (x z : ℝ) :
    let v : ℝ≥0 := ⟨s * (1 - s / t),
      mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one (hs.trans hst)).mpr hst.le))⟩
    brownianHeatKernel t 0 * gaussianPDFReal x v z =
      brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z - x) := by
  intro v
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hv : (v : ℝ) = s * (t - s) / t := by
    change s * (1 - s / t) = s * (t - s) / t; field_simp [ht.ne']
  have hv_pos : 0 < (v : ℝ) := by rw [hv]; positivity
  rw [brownianHeatKernel_eq_of_pos ht, brownianHeatKernel_eq_of_pos hs,
    brownianHeatKernel_eq_of_pos hts, gaussianPDFReal_def]
  have hsqrt : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * (t - s)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hv]
    congr 1; field_simp [ht.ne']
  have hexp : -(0 : ℝ) ^ 2 / (2 * t) + -(z - x) ^ 2 / (2 * (v : ℝ)) =
      -(x - z) ^ 2 / (2 * s) + -(z - x) ^ 2 / (2 * (t - s)) := by
    rw [hv]; field_simp [ht.ne', hs.ne', hts.ne']; ring
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(0 : ℝ) ^ 2 / (2 * t)) *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(z - x) ^ 2 / (2 * (v : ℝ))))
      = (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(0 : ℝ) ^ 2 / (2 * t) + -(z - x) ^ 2 / (2 * (v : ℝ))) := by
        rw [mul_inv, Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * (t - s)))⁻¹ *
          Real.exp (-(x - z) ^ 2 / (2 * s) + -(z - x) ^ 2 / (2 * (t - s))) := by
        rw [hsqrt, hexp]
    _ = _ := by rw [mul_inv, Real.exp_add]; ring

/-- Exact reflected-image Gaussian product identity for Brownian bridge marginal density. -/
theorem brownianHeatKernel_mul_gaussianPDFReal_cross {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (x z : ℝ) :
    let v : ℝ≥0 := ⟨s * (1 - s / t),
      mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one (hs.trans hst)).mpr hst.le))⟩
    brownianHeatKernel t (2 * x) * gaussianPDFReal ((1 - 2 * s / t) * x) v z =
      brownianHeatKernel s (x - z) * brownianHeatKernel (t - s) (z + x) := by
  intro v
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hv : (v : ℝ) = s * (t - s) / t := by
    change s * (1 - s / t) = s * (t - s) / t; field_simp [ht.ne']
  have hv_pos : 0 < (v : ℝ) := by rw [hv]; positivity
  rw [brownianHeatKernel_eq_of_pos ht, brownianHeatKernel_eq_of_pos hs,
    brownianHeatKernel_eq_of_pos hts, gaussianPDFReal_def]
  have hsqrt : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * (t - s)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hv]
    congr 1; field_simp [ht.ne']
  have hexp : -(2 * x) ^ 2 / (2 * t) + -(z - (1 - 2 * s / t) * x) ^ 2 / (2 * (v : ℝ)) =
      -(x - z) ^ 2 / (2 * s) + -(z + x) ^ 2 / (2 * (t - s)) := by
    rw [hv]; field_simp [ht.ne', hs.ne', hts.ne']; ring
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(2 * x) ^ 2 / (2 * t)) *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(z - (1 - 2 * s / t) * x) ^ 2 / (2 * (v : ℝ))))
      = (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(2 * x) ^ 2 / (2 * t) +
            -(z - (1 - 2 * s / t) * x) ^ 2 / (2 * (v : ℝ))) := by
        rw [mul_inv, Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * (t - s)))⁻¹ *
          Real.exp (-(x - z) ^ 2 / (2 * s) + -(z + x) ^ 2 / (2 * (t - s))) := by
        rw [hsqrt, hexp]
    _ = _ := by rw [mul_inv, Real.exp_add]; ring

private lemma lintegral_abs_gaussianReal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w : ℝ, f |w| ∂gaussianReal μ v) =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (gaussianPDFReal μ v z + gaussianPDFReal μ v (-z)) * f z := by
  have hpdf_m : Measurable (gaussianPDF μ v) := measurable_gaussianPDF μ v
  have hf_abs : Measurable (fun w : ℝ ↦ f |w|) := hf.comp continuous_abs.measurable
  rw [gaussianReal_of_var_ne_zero μ hv,
    lintegral_withDensity_eq_lintegral_mul _ hpdf_m hf_abs]
  have hpdf (w : ℝ) : gaussianPDF μ v w = ENNReal.ofReal (gaussianPDFReal μ v w) := rfl
  simp_rw [Pi.mul_apply, hpdf]
  have hm : Measurable (fun w : ℝ ↦ ENNReal.ofReal (gaussianPDFReal μ v w) * f |w|) :=
    (measurable_gaussianPDFReal μ v).ennreal_ofReal.mul hf_abs
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext z
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ h (Or.inr hp))
        (not_lt.mp fun hn ↦ h (Or.inl hn)), fun h ↦ by subst h; simp⟩
    rw [ae_eq_univ, hcompl, Real.volume_singleton]
  have hsplit : (∫⁻ w : ℝ, ENNReal.ofReal (gaussianPDFReal μ v w) * f |w|) =
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (gaussianPDFReal μ v z) * f z) +
      ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (gaussianPDFReal μ v (-z)) * f z := by
    conv_lhs =>
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← setLIntegral_congr hunion]
    rw [lintegral_union measurableSet_Ioi
        (disjoint_left.mpr fun z (hz1 : z < 0) (hz2 : 0 < z) ↦ hz1.not_gt hz2), add_comm]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [abs_of_pos hz]
    · have hmp : MeasurePreserving Neg.neg (volume.restrict (Set.Ioi (0 : ℝ)))
          (volume.restrict (Set.Iio (0 : ℝ))) := by
        refine ⟨measurable_neg, ?_⟩
        ext s hs
        rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
          Measure.restrict_apply hs]
        have hpre : Neg.neg ⁻¹' s ∩ Set.Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Set.Iio (0 : ℝ)) := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
          exact and_congr_right' neg_lt_zero.symm
        rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
          Measure.map_neg_eq_self]
      rw [← hmp.lintegral_comp hm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [abs_neg, abs_of_pos hz]
  have hpdf_mul : Measurable (fun z : ℝ ↦ ENNReal.ofReal (gaussianPDFReal μ v z) * f z) :=
    (measurable_gaussianPDFReal μ v).ennreal_ofReal.mul hf
  rw [hsplit, ← lintegral_add_left hpdf_mul]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [← add_mul, ← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)]

/-- **Exact 1D marginal density** of `reflectedBrownianBridge t x B` at time `s ∈ (0, t)`:
`p_t^+(x, x) · E[f(X_t^{x,x}(s))] = ∫_{z > 0} p_s^+(x, z) · p_{t-s}^+(z, x) · f(z) dz`. -/
theorem lintegral_reflectedBrownianBridge_eval {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) {t s : ℝ} (hs : 0 < s) (hst : s < t) (x : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (reflectedHeatKernel t x x) *
        ∫⁻ ω, f (reflectedBrownianBridge t x B s.toNNReal ω) ∂(reflectedBridgeMeasure P_B) =
      ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) * f z := by
  have ht : 0 < t := hs.trans hst
  have hT_pos : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hs_le : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst.le
  have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  let W' := reflectedContMod B
  have hW' : IsBrownianReal W' P_B := hB.reflectedContMod
  have hW'_m : ∀ r : ℝ≥0, Measurable (W' r) := measurable_reflectedContMod hBm
  have hbm_m : Measurable (brownianBridge t.toNNReal W' s.toNNReal) := by
    have heq : brownianBridge t.toNNReal W' s.toNNReal =
        fun ω_B ↦ W' s.toNNReal ω_B - (s / t) * W' t.toNNReal ω_B := by
      ext ω_B; rw [brownianBridge_of_le hT_pos hs_le, hs_coe, ht_coe]
    rw [heq]
    exact (hW'_m _).sub (measurable_const.mul (hW'_m _))
  let θ : ℝ := brownianHeatKernel t 0 / reflectedHeatKernel t x x
  have hpR : 0 < reflectedHeatKernel t x x := reflectedHeatKernel_pos ht x x
  have hθ_pos : 0 < θ := div_pos (brownianHeatKernel_pos ht 0) hpR
  have hθ_lt : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hpR, reflectedHeatKernel_def, sub_self]
    linarith [brownianHeatKernel_pos ht (x + x)]
  have h1mθ : 1 - θ = brownianHeatKernel t (2 * x) / reflectedHeatKernel t x x := by
    dsimp only [θ]
    rw [eq_div_iff hpR.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpR.ne', reflectedHeatKernel_def,
      sub_self, show x + x = 2 * x by ring]
    ring
  have hmix : ENNReal.ofReal (reflectedHeatKernel t x x) *
        ∫⁻ ω, f (reflectedBrownianBridge t x B s.toNNReal ω) ∂(reflectedBridgeMeasure P_B) =
      ENNReal.ofReal (brownianHeatKernel t 0) *
        (∫⁻ ω_B, f |x + brownianBridge t.toNNReal W' s.toNNReal ω_B| ∂P_B) +
      ENNReal.ofReal (brownianHeatKernel t (2 * x)) *
        (∫⁻ ω_B, f |(1 - 2 * s / t) * x + brownianBridge t.toNNReal W' s.toNNReal ω_B| ∂P_B) := by
    have hm_prod : Measurable (fun ω : Ω_B × ℝ ↦
        f (reflectedBrownianBridge t x B s.toNNReal ω)) :=
      hf.comp (measurable_reflectedBrownianBridge hBm t x s.toNNReal)
    rw [reflectedBridgeMeasure_def, lintegral_prod _ hm_prod.aemeasurable]
    have hinner (ω_B : Ω_B) :
        (∫⁻ u in Set.Ioc (0 : ℝ) 1, f (reflectedBrownianBridge t x B s.toNNReal (ω_B, u))) =
          ENNReal.ofReal θ * f |x + brownianBridge t.toNNReal W' s.toNNReal ω_B| +
          ENNReal.ofReal (1 - θ) *
            f |(1 - 2 * s / t) * x + brownianBridge t.toNNReal W' s.toNNReal ω_B| := by
      have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 θ ∪ Set.Ioc θ 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hθ_pos.le hθ_lt.le).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) θ) (Set.Ioc θ 1) :=
        disjoint_left.mpr fun u hu1 hu2 ↦ hu1.2.not_gt hu2.1
      rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
      have hc1 : ∀ u ∈ Set.Ioc (0 : ℝ) θ,
          f (reflectedBrownianBridge t x B s.toNNReal (ω_B, u)) =
            f |x + brownianBridge t.toNNReal W' s.toNNReal ω_B| := fun u hu ↦ by
        rw [reflectedBrownianBridge_def, reflectedBrownianBridgeEndpoints_def,
          unreflectedMixedBridge_def,
          ite_eq_left_iff.mpr fun h ↦ absurd ht h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [sub_self, θ] using hu.2) h,
          pinnedBrownianBridge_of_le hT_pos hs_le]
        congr 2; ring
      have hc2 : ∀ u ∈ Set.Ioc θ 1,
          f (reflectedBrownianBridge t x B s.toNNReal (ω_B, u)) =
            f |(1 - 2 * s / t) * x + brownianBridge t.toNNReal W' s.toNNReal ω_B| := fun u hu ↦ by
        rw [reflectedBrownianBridge_def, reflectedBrownianBridgeEndpoints_def,
          unreflectedMixedBridge_def,
          ite_eq_left_iff.mpr fun h ↦ absurd ht h,
          ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [sub_self, θ] using h) hu.1.not_ge,
          pinnedBrownianBridge_of_le hT_pos hs_le, hs_coe, ht_coe]
        congr 2; ring
      rw [setLIntegral_congr_fun measurableSet_Ioc hc1,
        setLIntegral_congr_fun measurableSet_Ioc hc2,
        setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
        mul_comm _ (ENNReal.ofReal θ), mul_comm _ (ENNReal.ofReal (1 - θ))]
    simp_rw [hinner]
    have hm1 : Measurable (fun ω_B : Ω_B ↦
        ENNReal.ofReal θ * f |x + brownianBridge t.toNNReal W' s.toNNReal ω_B|) :=
      measurable_const.mul (hf.comp (continuous_abs.measurable.comp (measurable_const.add hbm_m)))
    rw [lintegral_add_left hm1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hpR.le, ← ENNReal.ofReal_mul hpR.le, h1mθ]
    have hc1 : reflectedHeatKernel t x x * θ = brownianHeatKernel t 0 := by
      dsimp only [θ]; exact mul_div_cancel₀ _ hpR.ne'
    have hc2 : reflectedHeatKernel t x x *
        (brownianHeatKernel t (2 * x) / reflectedHeatKernel t x x) =
        brownianHeatKernel t (2 * x) := mul_div_cancel₀ _ hpR.ne'
    rw [hc1, hc2]
  let v : ℝ≥0 := ⟨s * (1 - s / t),
    mul_nonneg hs.le (sub_nonneg.mpr ((div_le_one ht).mpr hst.le))⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval : s * (1 - s / t) = 0 := congrArg NNReal.toReal h0
    have hpos : 0 < s * (1 - s / t) :=
      mul_pos hs (sub_pos.mpr ((div_lt_one ht).mpr hst))
    linarith
  have hlaw_raw := hasLaw_brownianBridge_of_le hW'.toIsPreBrownianReal hT_pos hs_le
  have hlaw : HasLaw (brownianBridge t.toNNReal W' s.toNNReal) (gaussianReal 0 v) P_B := by
    convert hlaw_raw using 2
    ext; simp [v, hs_coe, ht_coe]
  have heval_shift (μ : ℝ) :
      (∫⁻ ω_B, f |μ + brownianBridge t.toNNReal W' s.toNNReal ω_B| ∂P_B) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianPDFReal μ v z + gaussianPDFReal μ v (-z)) * f z := by
    have hmap : Measure.map (fun ω_B ↦ μ + brownianBridge t.toNNReal W' s.toNNReal ω_B) P_B =
        gaussianReal μ v := by
      have h1 : (fun ω_B ↦ μ + brownianBridge t.toNNReal W' s.toNNReal ω_B) =
          (fun w ↦ μ + w) ∘ brownianBridge t.toNNReal W' s.toNNReal := rfl
      rw [h1, ← Measure.map_map (measurable_const_add μ) hbm_m, hlaw.map_eq]
      simpa using gaussianReal_map_const_add (μ := 0) (v := v) μ
    have hshift : (∫⁻ ω_B, f |μ + brownianBridge t.toNNReal W' s.toNNReal ω_B| ∂P_B) =
        ∫⁻ w : ℝ, f |w| ∂gaussianReal μ v := by
      rw [← hmap]
      exact (lintegral_map (hf.comp continuous_abs.measurable) (measurable_const.add hbm_m)).symm
    rw [hshift, lintegral_abs_gaussianReal hv_ne hf]
  rw [hmix, heval_shift x, heval_shift ((1 - 2 * s / t) * x),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm_t1 : Measurable (fun z : ℝ ↦ ENNReal.ofReal (brownianHeatKernel t 0) *
      (ENNReal.ofReal (gaussianPDFReal x v z + gaussianPDFReal x v (-z)) * f z)) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp
      ((measurable_gaussianPDFReal x v).add
        ((measurable_gaussianPDFReal x v).comp measurable_neg))).mul hf)
  rw [← lintegral_add_left hm_t1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul,
    ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg _ _),
    ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg _ _),
    ← ENNReal.ofReal_add
      (mul_nonneg (brownianHeatKernel_nonneg _ _)
        (add_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)))
      (mul_nonneg (brownianHeatKernel_nonneg _ _)
        (add_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)))]
  congr 2
  have h1 := brownianHeatKernel_mul_gaussianPDFReal_diag hs hst x z
  have h2 := brownianHeatKernel_mul_gaussianPDFReal_diag hs hst x (-z)
  have h3 := brownianHeatKernel_mul_gaussianPDFReal_cross hs hst x z
  have h4 := brownianHeatKernel_mul_gaussianPDFReal_cross hs hst x (-z)
  have h2' : brownianHeatKernel t 0 * gaussianPDFReal x v (-z) =
      brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z + x) := by
    have ha : x - -z = x + z := by ring
    have hb : brownianHeatKernel (t - s) (-z - x) = brownianHeatKernel (t - s) (z + x) := by
      rw [← brownianHeatKernel_neg]; congr 1; ring
    simpa [ha, hb] using h2
  have h4' : brownianHeatKernel t (2 * x) * gaussianPDFReal ((1 - 2 * s / t) * x) v (-z) =
      brownianHeatKernel s (x + z) * brownianHeatKernel (t - s) (z - x) := by
    have ha : x - -z = x + z := by ring
    have hb : brownianHeatKernel (t - s) (-z + x) = brownianHeatKernel (t - s) (z - x) := by
      rw [← brownianHeatKernel_neg]; congr 1; ring
    simpa [ha, hb] using h4
  rw [mul_add, mul_add, h1, h2', h3, h4', reflectedHeatKernel_def, reflectedHeatKernel_def]
  ring

/-! ### 4. Frozen-Weight Occupation Density and Approximate Identity -/

/-- The frozen-weight reflected-bridge occupation density
`ρ_t(z) = ∫ s ∈ (0, t), ∫ x > 0, exp(-(1/2) t x) · p_s^+(x, z) · p_{t-s}^+(z, x)`. -/
def mainTermDensity (t z : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioi (0 : ℝ),
    Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x

/-- Definitional unfolding of `mainTermDensity`. -/
theorem mainTermDensity_def (t z : ℝ) :
    mainTermDensity t z =
      ∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x := by rfl

/-- Nonnegativity of `mainTermDensity`. -/
theorem mainTermDensity_nonneg (t z : ℝ) : 0 ≤ mainTermDensity t z :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
      (reflectedHeatKernel_nonneg _ _ _)

/-- Uniform pointwise bound on the spatial slice of `mainTermDensity`. -/
theorem inner_density_le {t s : ℝ} (hs : 0 < s) (hst : s < t) (z : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) ≤
      2 / Real.sqrt (2 * Real.pi * t) := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hint_prod : IntegrableOn (fun x : ℝ ↦
      reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) (Set.Ioi (0 : ℝ)) volume := by
    have hm : Measurable (fun x : ℝ ↦
        reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) :=
      (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))).mul
      (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hint1 : IntegrableOn (fun x ↦ reflectedHeatKernel (t - s) z x) (Set.Ioi (0 : ℝ)) volume :=
      (integrable_reflectedHeatKernel hts z).integrableOn
    exact (hint1.const_mul (2 / Real.sqrt (2 * Real.pi * s))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _)
          (reflectedHeatKernel_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_right (reflectedHeatKernel_le hs x z)
          (reflectedHeatKernel_nonneg _ _ _))
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t * x) *
      reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) (Set.Ioi (0 : ℝ)) volume := by
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t * x) *
        reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) :=
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).mul
      (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    refine hint_prod.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (reflectedHeatKernel_nonneg _ _ _)) (reflectedHeatKernel_nonneg _ _ _)), mul_assoc]
    have hexp : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])
    calc Real.exp (-(1 / 2 : ℝ) * t * x) *
          (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x)
        ≤ 1 * (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) :=
          mul_le_mul_of_nonneg_right hexp
            (mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (reflectedHeatKernel_nonneg _ _ _))
      _ = _ := one_mul _
  calc (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t * x) *
          reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x)
      ≤ ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x := by
        refine setIntegral_mono_on hint_exp hint_prod measurableSet_Ioi fun x hx ↦ ?_
        have hexp : Real.exp (-(1 / 2 : ℝ) * t * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hx])
        rw [mul_assoc]
        calc Real.exp (-(1 / 2 : ℝ) * t * x) *
              (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x)
            ≤ 1 * (reflectedHeatKernel s x z * reflectedHeatKernel (t - s) z x) :=
              mul_le_mul_of_nonneg_right hexp
                (mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (reflectedHeatKernel_nonneg _ _ _))
          _ = _ := one_mul _
    _ = ∫ x in Set.Ioi (0 : ℝ), reflectedHeatKernel (t - s) z x * reflectedHeatKernel s x z := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
    _ = reflectedHeatKernel ((t - s) + s) z z :=
        integral_Ioi_reflectedHeatKernel_mul hts hs z z
    _ = reflectedHeatKernel t z z := by rw [sub_add_cancel]
    _ ≤ 2 / Real.sqrt (2 * Real.pi * t) := reflectedHeatKernel_le ht z z

/-- Uniform global upper bound `mainTermDensity t z ≤ 2 * t / √(2 * π * t)`. -/
theorem mainTermDensity_le {t : ℝ} (ht : 0 < t) (z : ℝ) :
    mainTermDensity t z ≤ 2 * t / Real.sqrt (2 * Real.pi * t) := by
  rw [mainTermDensity_def]
  have hint : IntegrableOn (fun s : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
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
  calc (∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
            reflectedHeatKernel (t - s) z x)
      ≤ ∫ _s in Set.Ioo (0 : ℝ) t, (2 / Real.sqrt (2 * Real.pi * t)) :=
        setIntegral_mono_on hint
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun s hs ↦ inner_density_le hs.1 hs.2 z
    _ = 2 * t / Real.sqrt (2 * Real.pi * t) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, sub_zero]; ring

/-- Continuity of the frozen-weight occupation density `z ↦ mainTermDensity t z`. -/
theorem continuous_mainTermDensity (t : ℝ) :
    Continuous (mainTermDensity t) := by
  have hcont_k (α : ℝ) (hα : 0 < α) (x : ℝ) : Continuous (fun z : ℝ ↦ reflectedHeatKernel α x z)
    := by
    have hcb (c : ℝ) : Continuous (fun z : ℝ ↦ brownianHeatKernel α (c - z)) := by
      have heq : (fun z : ℝ ↦ brownianHeatKernel α (c - z)) =
          fun z : ℝ ↦ (Real.sqrt (2 * Real.pi * α))⁻¹ * Real.exp (-(c - z) ^ 2 / (2 * α)) :=
        funext fun z ↦ brownianHeatKernel_eq_of_pos hα (c - z)
      rw [heq]; fun_prop
    have heq2 : (fun z : ℝ ↦ reflectedHeatKernel α x z) =
        fun z : ℝ ↦ brownianHeatKernel α (x - z) + brownianHeatKernel α (-x - z) := by
      ext z
      rw [reflectedHeatKernel_def, ← brownianHeatKernel_neg α (x + z)]
      congr 2; ring
    rw [heq2]; exact (hcb x).add (hcb (-x))
  have hinner_cont (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) t) :
      Continuous (fun z : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(1 / 2 : ℝ) * t * x) * reflectedHeatKernel s x z *
          reflectedHeatKernel (t - s) z x) := by
    have hs1 : 0 < s := hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    let C : ℝ := (2 / Real.sqrt (2 * Real.pi * s)) * (2 / Real.sqrt (2 * Real.pi * (t - s)))
    refine continuous_of_dominated
      (bound := fun x ↦ C * Real.exp (-((1 / 2 : ℝ) * t) * x)) ?_ ?_ ?_ ?_
    · intro z
      exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).mul
        (measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    · intro z
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (reflectedHeatKernel_nonneg _ _ _)) (reflectedHeatKernel_nonneg _ _ _)),
        show -((1 / 2 : ℝ) * t) * x = -(1 / 2 : ℝ) * t * x by ring, mul_assoc,
        mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (reflectedHeatKernel_le hs1 x z) (reflectedHeatKernel_le hts z x)
          (reflectedHeatKernel_nonneg _ _ _) (by positivity))
        (Real.exp_pos _).le
    · have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t) * x))
          (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (a := -((1 / 2 : ℝ) * t)) (by linarith) 0
      exact hexp_int.const_mul C
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 := hcont_k s hs1 x
      have h2 : Continuous (fun z : ℝ ↦ reflectedHeatKernel (t - s) z x) := by
        simp_rw [reflectedHeatKernel_symm (t - s) _ x]
        exact hcont_k (t - s) hts x
      exact (continuous_const.mul h1).mul h2
  refine continuous_of_dominated (bound := fun _ ↦ 2 / Real.sqrt (2 * Real.pi * t)) ?_ ?_ ?_ ?_
  · intro z
    exact ((((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
      (measurable_uncurry_reflectedHeatKernel.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).mul
      (measurable_uncurry_reflectedHeatKernel.comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'
      ).aestronglyMeasurable
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (reflectedHeatKernel_nonneg _ _ _))
        (reflectedHeatKernel_nonneg _ _ _))]
    exact inner_density_le hs.1 hs.2 z
  · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hinner_cont s hs

/-- Gaussian tail bound: for `v > 0` and `a ≥ 0`, the mass of `gaussianPDFReal μ v` on
`S ⊆ {x | a ≤ |x - μ|}` is at most `√2 * exp(-(a^2 / (4 * v)))`. -/
theorem integral_gaussianPDFReal_tail_le {μ a v : ℝ} (hv : 0 < v) (ha : 0 ≤ a)
    {S : Set ℝ} (hS_m : MeasurableSet S) (hS : ∀ x ∈ S, a ≤ |x - μ|) :
    (∫ x in S, gaussianPDFReal μ ⟨v, hv.le⟩ x) ≤
      Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v))) := by
  let v1 : ℝ≥0 := ⟨v, hv.le⟩
  let v2 : ℝ≥0 := ⟨2 * v, by positivity⟩
  have hv2_ne : v2 ≠ 0 := by
    intro h0; have : (2 * v : ℝ) = 0 := congrArg NNReal.toReal h0; linarith
  have hpt : ∀ x ∈ S, gaussianPDFReal μ v1 x ≤
      (Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v)))) * gaussianPDFReal μ v2 x := fun x hx ↦ by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp only [v1, v2, NNReal.coe_mk]
    have hsq : Real.sqrt (2 * Real.pi * (2 * v)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * v) := by
      rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
        Real.sqrt_mul (by norm_num)]
    have hcoeff : Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ =
        (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      rw [hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]
    have hxa : a ^ 2 ≤ (x - μ) ^ 2 := by
      have := hS x hx
      nlinarith [sq_abs (x - μ), abs_nonneg (x - μ)]
    have hexp : -(x - μ) ^ 2 / (2 * v) ≤ -(a ^ 2 / (4 * v)) + -(x - μ) ^ 2 / (2 * (2 * v)) := by
      have h1 : -(x - μ) ^ 2 / (2 * v) - (-(x - μ) ^ 2 / (2 * (2 * v))) =
          -(x - μ) ^ 2 / (4 * v) := by field_simp [hv.ne']; ring
      have h2 : -(x - μ) ^ 2 / (4 * v) ≤ -(a ^ 2 / (4 * v)) := by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hxa (by positivity))
      linarith
    calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))
        ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-(a ^ 2 / (4 * v)) + -(x - μ) ^ 2 / (2 * (2 * v))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = (Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v)))) *
            ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ *
              Real.exp (-(x - μ) ^ 2 / (2 * (2 * v)))) := by
          rw [Real.exp_add, ← hcoeff]; ring
  calc (∫ x in S, gaussianPDFReal μ ⟨v, hv.le⟩ x)
      ≤ ∫ x in S, (Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v)))) * gaussianPDFReal μ v2 x :=
        setIntegral_mono_on (integrable_gaussianPDFReal μ ⟨v, hv.le⟩).integrableOn
          ((integrable_gaussianPDFReal μ v2).integrableOn.const_mul _) hS_m hpt
    _ = (Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v)))) * ∫ x in S, gaussianPDFReal μ v2 x :=
        integral_const_mul _ _
    _ ≤ (Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v)))) * ∫ x : ℝ, gaussianPDFReal μ v2 x :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gaussianPDFReal μ v2)
          (Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _)) (by positivity)
    _ = Real.sqrt 2 * Real.exp (-(a ^ 2 / (4 * v))) := by
        rw [integral_gaussianPDFReal_eq_one μ hv2_ne, mul_one]

/-- Approximate identity property of the reflected heat kernel on `(0, ∞)` at any `a > 0`. -/
theorem tendsto_integral_Ioi_reflectedHeatKernel_mul {h : ℝ → ℝ}
    (hc : Continuous h) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ z, |h z| ≤ B) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ ∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel (localTimeScale n) a z * h z)
      atTop (𝓝 (h a)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hc.continuousAt (δ / 2) (half_pos hδ)
  let r : ℝ := min r₀ (a / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos ha)
  have h1 : Tendsto (fun n : ℕ ↦ 2 * B * (2 * Real.sqrt 2 *
      Real.exp (-(r ^ 2 / (4 * localTimeScale n))))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ -(r ^ 2 / (4 * localTimeScale n))) atTop atBot := by
      have hinv : Tendsto (fun n : ℕ ↦ (4 * localTimeScale n)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using tendsto_localTimeScale.const_mul 4)
          (Eventually.of_forall fun n ↦ mul_pos (by norm_num) (localTimeScale_pos n)))
      have hm : Tendsto (fun n : ℕ ↦ r ^ 2 * (4 * localTimeScale n)⁻¹) atTop atTop :=
        hinv.const_mul_atTop (sq_pos_of_pos hr_pos)
      have hneg : Tendsto (fun n : ℕ ↦ -(r ^ 2 * (4 * localTimeScale n)⁻¹)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hm
      exact hneg.congr fun n ↦ by rw [div_eq_mul_inv]
    simpa only [mul_zero, Function.comp_apply] using
      ((Real.tendsto_exp_atBot.comp hdiv).const_mul (2 * Real.sqrt 2)).const_mul (2 * B)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  let ε := localTimeScale n
  have hε : 0 < ε := localTimeScale_pos n
  have hint_k : IntegrableOn (fun z ↦ reflectedHeatKernel ε a z) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_reflectedHeatKernel hε a).integrableOn
  have hint_kh : IntegrableOn (fun z ↦ reflectedHeatKernel ε a z * h z)
      (Set.Ioi (0 : ℝ)) volume :=
    (hint_k.const_mul B).mono'
      ((measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
        hc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul, Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hbd z) (reflectedHeatKernel_nonneg _ _ _))
  have hdiff : (∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * h z) - h a =
      ∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * (h z - h a) := by
    have hha : h a = ∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * h a := by
      rw [integral_mul_const, integral_Ioi_reflectedHeatKernel_eq_one hε a, one_mul]
    conv_lhs => rw [hha]
    rw [← integral_sub hint_kh (hint_k.mul_const (h a))]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  let S₁ : Set ℝ := Set.Ioi (0 : ℝ) ∩ {z | |z - a| < r}
  let S₂ : Set ℝ := Set.Ioi (0 : ℝ) ∩ {z | r ≤ |z - a|}
  have hS₁_m : MeasurableSet S₁ :=
    measurableSet_Ioi.inter (measurableSet_lt (continuous_abs.measurable.comp
      (measurable_id.sub measurable_const)) measurable_const)
  have hS₂_m : MeasurableSet S₂ :=
    measurableSet_Ioi.inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const)))
  have hS_union : Set.Ioi (0 : ℝ) = S₁ ∪ S₂ := by
    ext z; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hz ↦ (lt_or_ge |z - a| r).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hS_disj : Disjoint S₁ S₂ :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr (mem_ofPred.mp h1.2) (mem_ofPred.mp h2.2)
  have htail : (∫ z in S₂, reflectedHeatKernel ε a z) ≤
      2 * Real.sqrt 2 * Real.exp (-(r ^ 2 / (4 * ε))) := by
    let vε : ℝ≥0 := ⟨ε, hε.le⟩
    have hrew (z : ℝ) : reflectedHeatKernel ε a z =
        gaussianPDFReal a vε z + gaussianPDFReal (-a) vε z := by
      have hvε : (vε : ℝ) = ε := rfl
      rw [reflectedHeatKernel_def, brownianHeatKernel_eq_of_pos hε,
        brownianHeatKernel_eq_of_pos hε, gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      rw [hvε]
      congr 1 <;> congr 2 <;> ring
    simp_rw [hrew]
    rw [integral_add (integrable_gaussianPDFReal a vε).integrableOn
      (integrable_gaussianPDFReal (-a) vε).integrableOn]
    have ht1 := integral_gaussianPDFReal_tail_le (μ := a) hε hr_pos.le hS₂_m fun z hz ↦ hz.2
    have ht2 := integral_gaussianPDFReal_tail_le (μ := -a) hε hr_pos.le hS₂_m fun z hz ↦ by
      have hz0 : 0 < z := hz.1
      have hra : r ≤ a / 2 := min_le_right _ _
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
    linarith
  have hbound : |(∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * h z) - h a| ≤
      δ / 2 + 2 * B * (2 * Real.sqrt 2 * Real.exp (-(r ^ 2 / (4 * ε)))) := by
    rw [hdiff]
    have hint_sub : IntegrableOn (fun z ↦ reflectedHeatKernel ε a z * |h z - h a|)
        (Set.Ioi (0 : ℝ)) volume :=
      (hint_k.const_mul (2 * B)).mono'
        ((measurable_uncurry_reflectedHeatKernel.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          (continuous_abs.measurable.comp
            (hc.measurable.sub measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (reflectedHeatKernel_nonneg _ _ _) (abs_nonneg _)),
            mul_comm (2 * B)]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by linarith [hbd z, hbd a]))
            (reflectedHeatKernel_nonneg _ _ _))
    calc |∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * (h z - h a)|
        ≤ ∫ z in Set.Ioi (0 : ℝ), |reflectedHeatKernel ε a z * (h z - h a)| :=
          abs_integral_le_integral_abs
      _ = ∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z * |h z - h a| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
            rw [abs_mul, abs_of_nonneg (reflectedHeatKernel_nonneg _ _ _)]
      _ = (∫ z in S₁, reflectedHeatKernel ε a z * |h z - h a|) +
            ∫ z in S₂, reflectedHeatKernel ε a z * |h z - h a| := by
          rw [hS_union, setIntegral_union hS_disj hS₂_m
            (hint_sub.mono_set (hS_union ▸ Set.subset_union_left))
            (hint_sub.mono_set (hS_union ▸ Set.subset_union_right))]
      _ ≤ (∫ z in S₁, reflectedHeatKernel ε a z * (δ / 2)) +
            ∫ z in S₂, reflectedHeatKernel ε a z * (2 * B) := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on (hint_sub.mono_set (hS_union ▸ Set.subset_union_left))
              ((hint_k.mono_set (hS_union ▸ Set.subset_union_left)).mul_const _) hS₁_m fun z hz ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (le_of_lt (hr₀ (lt_of_lt_of_le hz.2 (min_le_left _ _))))
              (reflectedHeatKernel_nonneg _ _ _)
          · refine setIntegral_mono_on (hint_sub.mono_set (hS_union ▸ Set.subset_union_right))
              ((hint_k.mono_set (hS_union ▸ Set.subset_union_right)).mul_const _) hS₂_m fun z _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (by linarith [hbd z, hbd a]))
              (reflectedHeatKernel_nonneg _ _ _)
      _ ≤ δ / 2 + 2 * B * (2 * Real.sqrt 2 * Real.exp (-(r ^ 2 / (4 * ε)))) := by
          rw [integral_mul_const, integral_mul_const]
          have hS1_le : (∫ z in S₁, reflectedHeatKernel ε a z) ≤ 1 := by
            calc (∫ z in S₁, reflectedHeatKernel ε a z)
                ≤ ∫ z in Set.Ioi (0 : ℝ), reflectedHeatKernel ε a z :=
                  setIntegral_mono_set hint_k
                    (Eventually.of_forall fun _ ↦ reflectedHeatKernel_nonneg _ _ _)
                    (Eventually.of_forall (hS_union ▸ Set.subset_union_left))
              _ = 1 := integral_Ioi_reflectedHeatKernel_eq_one hε a
          have h1_le : (∫ z in S₁, reflectedHeatKernel ε a z) * (δ / 2) ≤ δ / 2 := by
            nlinarith [hδ]
          have h2_le : (∫ z in S₂, reflectedHeatKernel ε a z) * (2 * B) ≤
              2 * B * (2 * Real.sqrt 2 * Real.exp (-(r ^ 2 / (4 * ε)))) := by
            nlinarith [htail, hB]
          linarith
  have hsmall : 2 * B * (2 * Real.sqrt 2 * Real.exp (-(r ^ 2 / (4 * ε)))) < δ / 2 := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [Real.dist_eq]
  linarith

end ReflectedBridgeDensity

end PaperLib.Probability
