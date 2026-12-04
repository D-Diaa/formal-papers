module

public import PaperLib.Probability.StochasticAiry.LocalTimeMeasurability

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Almost-Sure `L²` Local-Time Convergence for Reflected Bridges and Unreflected Paths

Establishes the quantitative `O(4⁻ⁿ)` `L²(ℝ)`-Cauchy increment bound for mollified unreflected
Brownian occupation densities and proves almost-sure `L²` convergence of `unrefrMollifiedOcc` to
`pathUnrefrLocalTime` and (via spatial unconditioning and midpoint Markov factorization) of
`reflectedMollifiedOcc` to `reflectedLocalTime`.

## Main declarations

* `ProbabilityTheory.integral_brownianHeatKernel_sub_isBrownianReal`,
  `ProbabilityTheory.integral_unrefrMollifiedOcc_mul_eq`,
  `ProbabilityTheory.integral_unrefrMollifiedOcc_sub_sq_le`,
  `ProbabilityTheory.ae_summable_unrefrMollifiedOcc_norm`,
  `ProbabilityTheory.ae_summable_unrefrMollifiedOcc_add_norm`,
  `ProbabilityTheory.tendsto_unrefrMollifiedOcc_path_L2`,
  `ProbabilityTheory.tendsto_unrefrMollifiedOcc_L2_ae`,
  `ProbabilityTheory.tendsto_unrefrMollifiedOcc_add_L2_ae`,
  `ProbabilityTheory.tendsto_reflectedMollifiedOcc_path_L2`,
  `ProbabilityTheory.ae_summable_reflectedMollifiedOcc`,
  `ProbabilityTheory.tendsto_reflectedMollifiedOcc_L2_ae`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 2. Quantitative `O(4⁻ⁿ)` `L²`-Cauchy Decay and Almost-Sure `L²` Convergence -/

section L2Convergence

private lemma summable_iff_iSup_sum_range_ennreal_lt_top {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Summable u ↔ (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n)) < ⊤ := by
  refine ⟨fun hs ↦ lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := ∑' n, u n)), fun hlt ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hu n]
    exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum (Finset.range N) fun n _ ↦ hu n)
  · refine summable_of_sum_range_le
        (c := (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n)).toReal) hu fun N ↦ ?_
    have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N, u n) ≤
        ⨆ M : ℕ, ∑ n ∈ Finset.range M, ENNReal.ofReal (u n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hu n]
      exact le_iSup (fun M : ℕ ↦ ∑ n ∈ Finset.range M, ENNReal.ofReal (u n)) N
    have h2 := ENNReal.toReal_mono hlt.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hu n)] at h2

private lemma measurableSet_summable_of_nonneg {α : Type*} [MeasurableSpace α]
    {u : ℕ → α → ℝ} (hu_meas : ∀ n, Measurable (u n)) (hu_nn : ∀ n a, 0 ≤ u n a) :
    MeasurableSet {a : α | Summable (fun n ↦ u n a)} := by
  have heq : {a : α | Summable (fun n ↦ u n a)} =
      {a : α | (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n a)) < ⊤} := by
    ext a; exact summable_iff_iSup_sum_range_ennreal_lt_top fun n ↦ hu_nn n a
  rw [heq]
  exact measurableSet_lt
    (Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ (hu_meas n).ennreal_ofReal)
    measurable_const

private lemma measurable_reflectedMollifiedOcc_joint {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2)) (t : ℝ) (n : ℕ) :
    Measurable (fun p : α × ℝ ↦ reflectedMollifiedOcc (Y p.1) t n p.2) := by
  simp_rw [reflectedMollifiedOcc_def]
  exact (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
    ((hY_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_unrefrMollifiedOcc_joint {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2)) (t : ℝ) (n : ℕ) :
    Measurable (fun p : α × ℝ ↦ unrefrMollifiedOcc (Y p.1) t n p.2) := by
  simp_rw [unrefrMollifiedOcc_def]
  exact (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
    ((hY_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))).sub
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

private lemma isFiniteMeasure_Ioc (τ : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) τ)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_brownianHeatKernel_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun a ↦ brownianHeatKernel ε (g a)) μ :=
  Integrable.of_bound
    (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk hg)).aestronglyMeasurable
    (Real.sqrt (2 * Real.pi * ε))⁻¹ (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
      exact brownianHeatKernel_le_of_pos hε _)

private lemma norm_toLp_sq_volume {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ b : ℝ, f b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with b hb
  rw [RCLike.inner_apply, conj_trivial, hb, sq]

private lemma halfLineL2Norm_add_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 saoHalfLineMeasure) (hf₂ : MemLp f₂ 2 saoHalfLineMeasure) :
    halfLineL2Norm (fun a ↦ f₁ a + f₂ a) ≤ halfLineL2Norm f₁ + halfLineL2Norm f₂ := by
  have hsum : MemLp (fun a ↦ f₁ a + f₂ a) 2 saoHalfLineMeasure := hf₁.add hf₂
  have hto : hsum.toLp (fun a ↦ f₁ a + f₂ a) = hf₁.toLp f₁ + hf₂.toLp f₂ := by
    rw [← MemLp.toLp_add hf₁ hf₂]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
  rw [← norm_toLp_eq_halfLineL2Norm hsum, hto, ← norm_toLp_eq_halfLineL2Norm hf₁,
    ← norm_toLp_eq_halfLineL2Norm hf₂]
  exact norm_add_le _ _

/-- Brownian expectation of the Gaussian heat kernel on an increment: for `IsBrownianReal B P_B`,
`α > 0`, and `s u : ℝ≥0`,
`∫ ω, brownianHeatKernel α (B s ω - B u ω) ∂P_B = brownianHeatKernel (α + |(s : ℝ) - u|) 0`. -/
theorem integral_brownianHeatKernel_sub_isBrownianReal {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    {α : ℝ} (hα : 0 < α) (s u : ℝ≥0) :
    ∫ ω, brownianHeatKernel α (B s ω - B u ω) ∂P_B =
      brownianHeatKernel (α + |(s : ℝ) - u|) 0 := by
  have hlaw := hB.toIsPreBrownianReal.hasLaw_sub s u
  have hδ_coe : ((nndist s.1 u.1 : ℝ≥0) : ℝ) = |(s : ℝ) - u| := by
    rw [_root_.coe_nndist, Real.dist_eq]; rfl
  change ∫ ω, (brownianHeatKernel α ∘ (B s - B u)) ω ∂P_B = _
  rw [hlaw.integral_comp (contDiff_brownianHeatKernel (k := 0) α).continuous.aestronglyMeasurable]
  by_cases hδ : nndist s.1 u.1 = 0
  · have hsu : |(s : ℝ) - u| = 0 := by rw [← hδ_coe, hδ, NNReal.coe_zero]
    rw [hδ, gaussianReal_zero_var, integral_dirac, hsu, add_zero]
  · have hδ_pos : 0 < nndist s.1 u.1 := pos_iff_ne_zero.mpr hδ
    rw [integral_gaussianReal_eq_integral_smul hδ]
    calc ∫ z : ℝ, gaussianPDFReal 0 (nndist s.1 u.1) z • brownianHeatKernel α z
        = ∫ z : ℝ, brownianHeatKernel (nndist s.1 u.1 : ℝ) (0 - z) *
            brownianHeatKernel α (0 - z) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [smul_eq_mul, zero_sub, brownianHeatKernel_neg, brownianHeatKernel_neg,
            brownianHeatKernel_eq_gaussianPDFReal hδ_pos]
      _ = brownianHeatKernel ((nndist s.1 u.1 : ℝ) + α) (0 - 0) :=
          integral_brownianHeatKernel_mul_eq (NNReal.coe_pos.mpr hδ_pos) hα 0 0
      _ = brownianHeatKernel (α + |(s : ℝ) - u|) 0 := by rw [sub_self, hδ_coe, add_comm]

/-- Spatial inner product of two unreflected mollified occupation densities: for any measurable path
`Y`, `τ : ℝ`, and `m, k : ℕ`,
`∫ b, unrefrMollifiedOcc Y τ m b * unrefrMollifiedOcc Y τ k b =
  ∫ s in Set.Ioc 0 τ, ∫ u in Set.Ioc 0 τ, p_{ε_m + ε_k}(Y s - Y u)`. -/
theorem integral_unrefrMollifiedOcc_mul_eq {Y : ℝ≥0 → ℝ} (hY : Measurable Y)
    (τ : ℝ) (m k : ℕ) :
    ∫ b : ℝ, unrefrMollifiedOcc Y τ m b * unrefrMollifiedOcc Y τ k b =
      ∫ s in Set.Ioc (0 : ℝ) τ, ∫ u in Set.Ioc (0 : ℝ) τ,
        brownianHeatKernel (localTimeScale m + localTimeScale k)
          (Y s.toNNReal - Y u.toNNReal) := by
  let α := localTimeScale m + localTimeScale k
  have hα_pos : 0 < α := add_pos (localTimeScale_pos m) (localTimeScale_pos k)
  let μτ := volume.restrict (Set.Ioc (0 : ℝ) τ)
  have _ := isFiniteMeasure_Ioc τ
  have hint_lhs :=
    (memLp_unrefrMollifiedOcc hY τ m).integrable_mul (memLp_unrefrMollifiedOcc hY τ k)
  have hint_iter (n : ℕ) (b : ℝ) :
      Integrable (fun s : ℝ ↦ brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b)) μτ :=
    integrable_brownianHeatKernel_comp (localTimeScale_pos n)
      ((hY.comp measurable_real_toNNReal).sub measurable_const)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      brownianHeatKernel α (Y p.1.toNNReal - Y p.2.toNNReal)) (μτ.prod μτ) :=
    integrable_brownianHeatKernel_comp hα_pos
      ((hY.comp (measurable_real_toNNReal.comp measurable_fst)).sub
        (hY.comp (measurable_real_toNNReal.comp measurable_snd)))
  let f (n : ℕ) (b s : ℝ) :=
    ENNReal.ofReal (brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b))
  have hm_f (n : ℕ) (b : ℝ) : Measurable (f n b) :=
    (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hY.comp measurable_real_toNNReal).sub measurable_const))).ennreal_ofReal
  have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ f m q.1 q.2.1 * f k q.1 q.2.2) :=
    ((measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hY.comp (measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd))).sub
        measurable_fst))).ennreal_ofReal).mul
    ((measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hY.comp (measurable_real_toNNReal.comp (measurable_snd.comp measurable_snd))).sub
        measurable_fst))).ennreal_ofReal)
  have hl_eq : (∫⁻ b : ℝ, ENNReal.ofReal
        (unrefrMollifiedOcc Y τ m b * unrefrMollifiedOcc Y τ k b)) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (brownianHeatKernel α
        (Y p.1.toNNReal - Y p.2.toNNReal)) ∂(μτ.prod μτ) := by
    have hprod_b (b : ℝ) :
        ENNReal.ofReal (unrefrMollifiedOcc Y τ m b * unrefrMollifiedOcc Y τ k b) =
        ∫⁻ p : ℝ × ℝ, f m b p.1 * f k b p.2 ∂(μτ.prod μτ) := by
      rw [ENNReal.ofReal_mul (unrefrMollifiedOcc_nonneg Y τ m b), unrefrMollifiedOcc_def,
        unrefrMollifiedOcc_def, ofReal_integral_eq_lintegral_ofReal (hint_iter m b)
          (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _),
        ofReal_integral_eq_lintegral_ofReal (hint_iter k b)
          (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _)]
      exact (lintegral_prod_mul (hm_f m b).aemeasurable (hm_f k b).aemeasurable).symm
    simp_rw [hprod_b]
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hint_b : Integrable (fun b : ℝ ↦
        brownianHeatKernel (localTimeScale m) (Y p.1.toNNReal - b) *
        brownianHeatKernel (localTimeScale k) (Y p.2.toNNReal - b)) :=
      ((integrable_brownianHeatKernel (localTimeScale_pos k)).comp_sub_left _).bdd_mul
        (((contDiff_brownianHeatKernel (k := 0) (localTimeScale m)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (c := (Real.sqrt (2 * Real.pi * localTimeScale m))⁻¹) (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact brownianHeatKernel_le_of_pos (localTimeScale_pos m) _)
    simp_rw [f, ← ENNReal.ofReal_mul (brownianHeatKernel_nonneg _ _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_b (Eventually.of_forall fun _ ↦
          mul_nonneg (brownianHeatKernel_nonneg _ _) (brownianHeatKernel_nonneg _ _)),
      integral_brownianHeatKernel_mul_eq (localTimeScale_pos m) (localTimeScale_pos k)]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦
    mul_nonneg (unrefrMollifiedOcc_nonneg _ _ _ _) (unrefrMollifiedOcc_nonneg _ _ _ _))
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_prod
    (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _)
  have hreal := congrArg ENNReal.toReal (h1.trans (hl_eq.trans h2.symm))
  dsimp only [Pi.mul_apply] at hreal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (unrefrMollifiedOcc_nonneg _ _ _ _)
        (unrefrMollifiedOcc_nonneg _ _ _ _)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ brownianHeatKernel_nonneg _ _),
    integral_prod _ hint_prod] at hreal

private lemma intervalIntegral_inv_sqrt_add {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, (Real.sqrt (α + u))⁻¹ = 2 * Real.sqrt (α + b) - 2 * Real.sqrt (α + a) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt (α + x)) ((Real.sqrt (α + u))⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hsq := (((hasDerivAt_id' u).const_add α).sqrt (by linarith [hu.1])).const_mul 2
    convert hsq using 1; field_simp
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable ?_)
  rw [Set.uIcc_of_le hab]
  exact ContinuousOn.inv₀ (ContinuousOn.sqrt (continuous_const.add continuous_id).continuousOn)
    fun u hu ↦ (Real.sqrt_pos.mpr (by linarith [hu.1])).ne'

private lemma integral_Ioc_inv_sqrt_abs_sub {α τ s : ℝ} (hα : 0 < α) (hs0 : 0 ≤ s) (hsτ : s ≤ τ) :
    ∫ u in Set.Ioc (0 : ℝ) τ, (Real.sqrt (α + |s - u|))⁻¹ =
      2 * (Real.sqrt (α + s) + Real.sqrt (α + (τ - s)) - 2 * Real.sqrt α) := by
  have h1 : ∫ u in (0 : ℝ)..s, (Real.sqrt (α + |s - u|))⁻¹ =
      2 * Real.sqrt (α + s) - 2 * Real.sqrt α := by
    have h0 : ∫ u in (0 : ℝ)..s, (Real.sqrt (α + |s - u|))⁻¹ =
        ∫ u in (0 : ℝ)..s, (Real.sqrt (α + (s - u)))⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hs0] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have hc := intervalIntegral.integral_comp_sub_left
      (fun r ↦ (Real.sqrt (α + r))⁻¹) s (a := 0) (b := s)
    rw [sub_self, sub_zero] at hc
    rw [h0, hc, intervalIntegral_inv_sqrt_add hα le_rfl hs0, add_zero]
  have h2 : ∫ u in s..τ, (Real.sqrt (α + |s - u|))⁻¹ =
      2 * Real.sqrt (α + (τ - s)) - 2 * Real.sqrt α := by
    have h0 : ∫ u in s..τ, (Real.sqrt (α + |s - u|))⁻¹ =
        ∫ u in s..τ, (Real.sqrt (α + (u - s)))⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hsτ] at hu
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have hc := intervalIntegral.integral_comp_sub_right
      (fun r ↦ (Real.sqrt (α + r))⁻¹) s (a := s) (b := τ)
    rw [sub_self] at hc
    rw [h0, hc, intervalIntegral_inv_sqrt_add hα le_rfl (sub_nonneg.mpr hsτ), add_zero]
  have hcont : Continuous (fun u ↦ (Real.sqrt (α + |s - u|))⁻¹) :=
    ((continuous_const.add (continuous_abs.comp (continuous_const.sub continuous_id))).sqrt).inv₀
      fun u ↦ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hα (abs_nonneg _))).ne'
  rw [← intervalIntegral.integral_of_le (hs0.trans hsτ),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s τ), h1, h2]
  ring

private lemma unrefrMollifiedOcc_sq_integral_le {Y : ℝ≥0 → ℝ} (hY : Measurable Y)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    ∫ b : ℝ, unrefrMollifiedOcc Y τ k b ^ 2 ≤
      τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale k))⁻¹ := by
  let μτ := volume.restrict (Set.Ioc (0 : ℝ) τ)
  have _ := isFiniteMeasure_Ioc τ
  let α := localTimeScale k + localTimeScale k
  have hα : 0 < α := add_pos (localTimeScale_pos k) (localTimeScale_pos k)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      brownianHeatKernel α (Y p.1.toNNReal - Y p.2.toNNReal)) (μτ.prod μτ) :=
    integrable_brownianHeatKernel_comp hα
      ((hY.comp (measurable_real_toNNReal.comp measurable_fst)).sub
        (hY.comp (measurable_real_toNNReal.comp measurable_snd)))
  calc (∫ b : ℝ, unrefrMollifiedOcc Y τ k b ^ 2)
      = ∫ p : ℝ × ℝ, brownianHeatKernel α (Y p.1.toNNReal - Y p.2.toNNReal) ∂(μτ.prod μτ) := by
          rw [show (fun b ↦ unrefrMollifiedOcc Y τ k b ^ 2) = fun b ↦
              unrefrMollifiedOcc Y τ k b * unrefrMollifiedOcc Y τ k b from funext fun _ ↦ sq _,
            integral_unrefrMollifiedOcc_mul_eq hY τ k k, ← integral_prod _ hint_prod]
    _ ≤ ∫ _ : ℝ × ℝ, (Real.sqrt (4 * Real.pi * localTimeScale k))⁻¹ ∂(μτ.prod μτ) :=
        integral_mono hint_prod (integrable_const _) fun p ↦ by
          rw [show 4 * Real.pi * localTimeScale k = 2 * Real.pi * α by dsimp [α]; ring]
          exact brownianHeatKernel_le_of_pos hα _
    _ = τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale k))⁻¹ := by
        rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hτ.le, smul_eq_mul]; ring

private lemma integrable_and_integral_unrefrMollifiedOcc_mul {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (m k : ℕ) :
    let Φ : Ω_B → ℝ := fun ω ↦
      ∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ m b *
        unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ k b
    Integrable Φ P_B ∧ ∫ ω, Φ ω ∂P_B = ∫ s in Set.Ioc (0 : ℝ) τ,
      ∫ u in Set.Ioc (0 : ℝ) τ,
        brownianHeatKernel (localTimeScale m + localTimeScale k + |s - u|) 0 := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hB' := hB.reflectedContMod
  have hm_B' := measurable_uncurry_reflectedContMod hB_meas
  let μτ := volume.restrict (Set.Ioc (0 : ℝ) τ)
  have _ := isFiniteMeasure_Ioc τ
  let α := localTimeScale m + localTimeScale k
  have hα_pos : 0 < α := add_pos (localTimeScale_pos m) (localTimeScale_pos k)
  let Φ : Ω_B → ℝ := fun ω ↦
    ∫ b : ℝ, unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ m b *
      unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ k b
  have hm_ker : Measurable (fun q : Ω_B × (ℝ × ℝ) ↦ brownianHeatKernel α
      (reflectedContMod B q.2.1.toNNReal q.1 - reflectedContMod B q.2.2.toNNReal q.1)) :=
    measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
      ((hm_B'.comp ((measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)).prodMk
        measurable_fst)).sub
      (hm_B'.comp ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_snd)).prodMk
        measurable_fst))))
  have hint_joint : Integrable (fun q : Ω_B × (ℝ × ℝ) ↦ brownianHeatKernel α
      (reflectedContMod B q.2.1.toNNReal q.1 - reflectedContMod B q.2.2.toNNReal q.1))
      (P_B.prod (μτ.prod μτ)) :=
    Integrable.of_bound hm_ker.aestronglyMeasurable (Real.sqrt (2 * Real.pi * α))⁻¹
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact brownianHeatKernel_le_of_pos hα_pos _)
  have hΦ_prod (ω : Ω_B) : Φ ω = ∫ p : ℝ × ℝ, brownianHeatKernel α
      (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω) ∂(μτ.prod μτ) := by
    have hm_ω := (continuous_reflectedContMod B ω).measurable
    have hint_ω : Integrable (fun p : ℝ × ℝ ↦ brownianHeatKernel α
        (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω)) (μτ.prod μτ) :=
      integrable_brownianHeatKernel_comp hα_pos
        ((hm_ω.comp (measurable_real_toNNReal.comp measurable_fst)).sub
          (hm_ω.comp (measurable_real_toNNReal.comp measurable_snd)))
    rw [show Φ ω = ∫ s, ∫ u, brownianHeatKernel α
          (reflectedContMod B s.toNNReal ω - reflectedContMod B u.toNNReal ω) ∂μτ ∂μτ from
        integral_unrefrMollifiedOcc_mul_eq hm_ω τ m k,
      ← integral_prod (fun p : ℝ × ℝ ↦ brownianHeatKernel α
        (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω)) hint_ω]
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun ω ↦ ∫ p : ℝ × ℝ, brownianHeatKernel α
        (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω) ∂(μτ.prod μτ) from
      funext hΦ_prod]
    exact hm_ker.stronglyMeasurable.integral_prod_right'.measurable
  have hΦ_int : Integrable Φ P_B := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable
      (τ ^ 2 * (Real.sqrt (2 * Real.pi * α))⁻¹) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
        mul_nonneg (unrefrMollifiedOcc_nonneg _ _ _ _) (unrefrMollifiedOcc_nonneg _ _ _ _))]
    change Φ ω ≤ _
    rw [hΦ_prod ω]
    calc ∫ p : ℝ × ℝ, brownianHeatKernel α
          (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω) ∂(μτ.prod μτ)
        ≤ ∫ _ : ℝ × ℝ, (Real.sqrt (2 * Real.pi * α))⁻¹ ∂(μτ.prod μτ) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _)
            (integrable_const _)
            (Eventually.of_forall fun _ ↦ brownianHeatKernel_le_of_pos hα_pos _)
      _ = τ ^ 2 * (Real.sqrt (2 * Real.pi * α))⁻¹ := by
          rw [integral_const, Measure.real_def, ← univ_prod_univ, Measure.prod_prod,
            Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hτ.le, smul_eq_mul]; ring
  refine ⟨hΦ_int, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hΦ_prod), integral_integral_swap hint_joint]
  have h2 : ∫ p : ℝ × ℝ, ∫ ω, brownianHeatKernel α
        (reflectedContMod B p.1.toNNReal ω - reflectedContMod B p.2.toNNReal ω) ∂P_B ∂(μτ.prod μτ) =
      ∫ p : ℝ × ℝ,
        brownianHeatKernel (α + |(p.1.toNNReal : ℝ) - p.2.toNNReal|) 0 ∂(μτ.prod μτ) :=
    integral_congr_ae (Eventually.of_forall fun p ↦
      integral_brownianHeatKernel_sub_isBrownianReal hB' hα_pos p.1.toNNReal p.2.toNNReal)
  have hm2 : Measurable (fun p : ℝ × ℝ ↦
      brownianHeatKernel (α + |(p.1.toNNReal : ℝ) - p.2.toNNReal|) 0) :=
    measurable_uncurry_brownianHeatKernel.comp
      ((measurable_const.add ((continuous_abs.measurable.comp
        ((NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)).sub
          (NNReal.continuous_coe.measurable.comp
            (measurable_real_toNNReal.comp measurable_snd)))))).prodMk measurable_const)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦
      brownianHeatKernel (α + |(p.1.toNNReal : ℝ) - p.2.toNNReal|) 0) (μτ.prod μτ) :=
    Integrable.of_bound hm2.aestronglyMeasurable (Real.sqrt (2 * Real.pi * α))⁻¹
      (Eventually.of_forall fun p ↦ by
        have hnn := abs_nonneg ((p.1.toNNReal : ℝ) - p.2.toNNReal)
        rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact (brownianHeatKernel_le_of_pos (by linarith) _).trans
          (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by gcongr; linarith))))
  rw [h2, integral_prod _ hint2]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ setIntegral_congr_fun measurableSet_Ioc
    fun u hu ↦ by rw [Real.coe_toNNReal s hs.1.le, Real.coe_toNNReal u hu.1.le]

/-- Quantitative `O(4⁻ⁿ)` `L²`-Cauchy increment bound for `unrefrMollifiedOcc` along
`reflectedContMod`: for `IsBrownianReal B P_B` (`hB_meas : ∀ s, Measurable (B s)`), `τ > 0`, and
`n : ℕ`,
`∫ ω, (∫ b, (unrefrMollifiedOcc (reflectedContMod B · ω) τ (n + 1) b -
  unrefrMollifiedOcc (reflectedContMod B · ω) τ n b) ^ 2) ∂P_B ≤ 2 * τ * (4 : ℝ)⁻¹ ^ n`. -/
theorem integral_unrefrMollifiedOcc_sub_sq_le {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ∫ ω, (∫ b : ℝ, (unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b) ^ 2) ∂P_B ≤
      2 * τ * (4 : ℝ)⁻¹ ^ n := by
  let u (k : ℕ) (ω : Ω_B) (b : ℝ) := unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ k b
  let Φ (m k : ℕ) (ω : Ω_B) := ∫ b : ℝ, u m ω b * u k ω b
  obtain ⟨h11_int, h11_exp⟩ :=
    integrable_and_integral_unrefrMollifiedOcc_mul hB hB_meas hτ (n + 1) (n + 1)
  obtain ⟨h00_int, h00_exp⟩ := integrable_and_integral_unrefrMollifiedOcc_mul hB hB_meas hτ n n
  obtain ⟨h10_int, h10_exp⟩ :=
    integrable_and_integral_unrefrMollifiedOcc_mul hB hB_meas hτ (n + 1) n
  have hexp_ω (ω : Ω_B) : (∫ b : ℝ, (u (n + 1) ω b - u n ω b) ^ 2) =
      Φ (n + 1) (n + 1) ω + Φ n n ω - 2 * Φ (n + 1) n ω := by
    have h1 := memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ (n + 1)
    have h0 := memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ n
    have hi11 : Integrable (fun b ↦ u (n + 1) ω b * u (n + 1) ω b) := h1.integrable_mul h1
    have hi00 : Integrable (fun b ↦ u n ω b * u n ω b) := h0.integrable_mul h0
    have hi10 : Integrable (fun b ↦ u (n + 1) ω b * u n ω b) := h1.integrable_mul h0
    have hi_sum : Integrable (fun b ↦ u (n + 1) ω b * u (n + 1) ω b + u n ω b * u n ω b) :=
      hi11.add hi00
    have hi_mul : Integrable (fun b ↦ 2 * (u (n + 1) ω b * u n ω b)) := hi10.const_mul 2
    rw [show (fun b ↦ (u (n + 1) ω b - u n ω b) ^ 2) = fun b ↦
        (u (n + 1) ω b * u (n + 1) ω b + u n ω b * u n ω b) - 2 * (u (n + 1) ω b * u n ω b)
        from funext fun _ ↦ by ring,
      integral_sub hi_sum hi_mul, integral_add hi11 hi00, integral_const_mul]
  let α₁ := localTimeScale (n + 1) + localTimeScale (n + 1)
  let α₃ := localTimeScale n + localTimeScale n
  let α₂ := localTimeScale (n + 1) + localTimeScale n
  have hmid : (α₁ + α₃) / 2 = α₂ := by dsimp [α₁, α₂, α₃]; ring
  let J (α s : ℝ) := 2 * (Real.sqrt (α + s) + Real.sqrt (α + (τ - s)) - 2 * Real.sqrt α)
  have hΦ_J (m k : ℕ) (s : ℝ) (hs : s ∈ Set.Ioc 0 τ) :
      (∫ v in Set.Ioc (0 : ℝ) τ,
        brownianHeatKernel (localTimeScale m + localTimeScale k + |s - v|) 0) =
        (Real.sqrt (2 * Real.pi))⁻¹ * J (localTimeScale m + localTimeScale k) s := by
    have hα : 0 < localTimeScale m + localTimeScale k :=
      add_pos (localTimeScale_pos m) (localTimeScale_pos k)
    have hker (v : ℝ) : brownianHeatKernel (localTimeScale m + localTimeScale k + |s - v|) 0 =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (localTimeScale m + localTimeScale k + |s - v|))⁻¹ := by
      rw [brownianHeatKernel_eq_of_pos (by linarith [abs_nonneg (s - v)]), zero_pow two_ne_zero,
        neg_zero, zero_div, Real.exp_zero, mul_one,
        show 2 * Real.pi * (localTimeScale m + localTimeScale k + |s - v|) =
          (2 * Real.pi) * (localTimeScale m + localTimeScale k + |s - v|) by ring,
        Real.sqrt_mul (by positivity), mul_inv]
    simp_rw [hker, integral_const_mul, integral_Ioc_inv_sqrt_abs_sub hα hs.1.le hs.2]; rfl
  have hint_J (α : ℝ) :
      IntegrableOn (fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ * J α s) (Set.Ioc 0 τ) volume :=
    ((continuous_const.mul (Continuous.mul continuous_const
      (((continuous_const.add continuous_id).sqrt.add
        ((continuous_const.add (continuous_const.sub continuous_id)).sqrt)).sub
          continuous_const))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hcomb : ∫ ω, (∫ b : ℝ, (u (n + 1) ω b - u n ω b) ^ 2) ∂P_B =
      ∫ s in Set.Ioc (0 : ℝ) τ, (Real.sqrt (2 * Real.pi))⁻¹ * (J α₁ s + J α₃ s - 2 * J α₂ s) := by
    simp_rw [hexp_ω]
    have hi_sum : Integrable (fun ω ↦ Φ (n + 1) (n + 1) ω + Φ n n ω) P_B := h11_int.add h00_int
    have hi_mul : Integrable (fun ω ↦ 2 * Φ (n + 1) n ω) P_B := h10_int.const_mul 2
    rw [integral_sub hi_sum hi_mul, integral_add h11_int h00_int, integral_const_mul]
    dsimp [Φ]
    have hsumJ : (∫ s in Set.Ioc (0 : ℝ) τ, (Real.sqrt (2 * Real.pi))⁻¹ * J α₁ s) +
        ∫ s in Set.Ioc (0 : ℝ) τ, (Real.sqrt (2 * Real.pi))⁻¹ * J α₃ s =
        ∫ s in Set.Ioc (0 : ℝ) τ,
          ((Real.sqrt (2 * Real.pi))⁻¹ * J α₁ s + (Real.sqrt (2 * Real.pi))⁻¹ * J α₃ s) :=
      (integral_add (hint_J α₁) (hint_J α₃)).symm
    have h2J : 2 * ∫ s in Set.Ioc (0 : ℝ) τ, (Real.sqrt (2 * Real.pi))⁻¹ * J α₂ s =
        ∫ s in Set.Ioc (0 : ℝ) τ, 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * J α₂ s) :=
      (integral_const_mul (2 : ℝ) _).symm
    have hsubJ : (∫ s in Set.Ioc (0 : ℝ) τ,
          ((Real.sqrt (2 * Real.pi))⁻¹ * J α₁ s + (Real.sqrt (2 * Real.pi))⁻¹ * J α₃ s)) -
        ∫ s in Set.Ioc (0 : ℝ) τ, 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * J α₂ s) =
        ∫ s in Set.Ioc (0 : ℝ) τ,
          (((Real.sqrt (2 * Real.pi))⁻¹ * J α₁ s + (Real.sqrt (2 * Real.pi))⁻¹ * J α₃ s) -
            2 * ((Real.sqrt (2 * Real.pi))⁻¹ * J α₂ s)) :=
      (integral_sub ((hint_J α₁).add (hint_J α₃)) ((hint_J α₂).const_mul 2)).symm
    rw [h11_exp, h00_exp, h10_exp,
      setIntegral_congr_fun measurableSet_Ioc (hΦ_J (n + 1) (n + 1)),
      setIntegral_congr_fun measurableSet_Ioc (hΦ_J n n),
      setIntegral_congr_fun measurableSet_Ioc (hΦ_J (n + 1) n)]
    change (_ + _) - 2 * _ = _
    rw [hsumJ, h2J, hsubJ]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
  have hsqrt_conc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt ((x + y) / 2) := by
    have hcross : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
      linarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hpt (s : ℝ) (hs : s ∈ Set.Ioc (0 : ℝ) τ) :
      (Real.sqrt (2 * Real.pi))⁻¹ * (J α₁ s + J α₃ s - 2 * J α₂ s) ≤ 2 * (4 : ℝ)⁻¹ ^ n := by
    have hα₁ : 0 < α₁ := add_pos (localTimeScale_pos _) (localTimeScale_pos _)
    have hα₃ : 0 < α₃ := add_pos (localTimeScale_pos _) (localTimeScale_pos _)
    have hc1 : Real.sqrt (α₁ + s) + Real.sqrt (α₃ + s) ≤ 2 * Real.sqrt (α₂ + s) := by
      have h := hsqrt_conc (by linarith [hs.1] : 0 ≤ α₁ + s) (by linarith [hs.1] : 0 ≤ α₃ + s)
      rwa [show (α₁ + s + (α₃ + s)) / 2 = (α₁ + α₃) / 2 + s by ring, hmid] at h
    have hc2 :
        Real.sqrt (α₁ + (τ - s)) + Real.sqrt (α₃ + (τ - s)) ≤ 2 * Real.sqrt (α₂ + (τ - s)) := by
      have h := hsqrt_conc
        (by linarith [hs.2] : 0 ≤ α₁ + (τ - s)) (by linarith [hs.2] : 0 ≤ α₃ + (τ - s))
      rwa [show (α₁ + (τ - s) + (α₃ + (τ - s))) / 2 = (α₁ + α₃) / 2 + (τ - s) by ring, hmid] at h
    have hJ_le : J α₁ s + J α₃ s - 2 * J α₂ s ≤ 8 * Real.sqrt α₂ := by
      dsimp [J]; linarith [Real.sqrt_nonneg α₁, Real.sqrt_nonneg α₃]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hα₂_le : α₂ ≤ 4 * localTimeScale n := by
      dsimp [α₂]
      rw [localTimeScale_succ n]
      linarith [localTimeScale_nonneg n]
    have hsqrt_α₂ : Real.sqrt α₂ ≤ 2⁻¹ * (4 : ℝ)⁻¹ ^ n := calc
      Real.sqrt α₂ ≤ Real.sqrt (4 * localTimeScale n) := Real.sqrt_le_sqrt hα₂_le
      _ = 2 * ((4 : ℝ) ^ (n + 1))⁻¹ := by
          rw [Real.sqrt_mul (by norm_num), h4, sqrt_localTimeScale]
      _ = 2⁻¹ * (4 : ℝ)⁻¹ ^ n := by rw [pow_succ', mul_inv, inv_pow]; ring
    have hpi_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2⁻¹ :=
      inv_anti₀ (by norm_num) <| (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (J α₁ s + J α₃ s - 2 * J α₂ s)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (8 * Real.sqrt α₂) :=
          mul_le_mul_of_nonneg_left hJ_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ 2⁻¹ * (8 * (2⁻¹ * (4 : ℝ)⁻¹ ^ n)) := by gcongr
      _ = 2 * (4 : ℝ)⁻¹ ^ n := by ring
  rw [hcomb]
  have hint_diff : IntegrableOn
      (fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (J α₁ s + J α₃ s - 2 * J α₂ s))
      (Set.Ioc 0 τ) volume :=
    (((hint_J α₁).add (hint_J α₃)).sub ((hint_J α₂).const_mul 2)).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) measurableSet_Ioc
  calc (∫ s in Set.Ioc (0 : ℝ) τ, (Real.sqrt (2 * Real.pi))⁻¹ * (J α₁ s + J α₃ s - 2 * J α₂ s))
      ≤ ∫ _ in Set.Ioc (0 : ℝ) τ, (2 * (4 : ℝ)⁻¹ ^ n) :=
        setIntegral_mono_on hint_diff (integrable_const _) measurableSet_Ioc hpt
    _ = 2 * τ * (4 : ℝ)⁻¹ ^ n := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hτ.le, smul_eq_mul]; ring

private lemma unrefrMollifiedOcc_const_add (x : ℝ) (Y : ℝ≥0 → ℝ) (τ : ℝ) (n : ℕ) (b : ℝ) :
    unrefrMollifiedOcc (fun s ↦ x + Y s) τ n b = unrefrMollifiedOcc Y τ n (b - x) := by
  simp_rw [unrefrMollifiedOcc_def]; congr 1; ext s; ring_nf

private lemma integral_unrefrMollifiedOcc_add_sub_sq_eq (x : ℝ) (Y : ℝ≥0 → ℝ) (τ : ℝ) (n : ℕ) :
    (∫ b : ℝ, (unrefrMollifiedOcc (fun s ↦ x + Y s) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ x + Y s) τ n b) ^ 2) =
      ∫ b : ℝ, (unrefrMollifiedOcc Y τ (n + 1) b - unrefrMollifiedOcc Y τ n b) ^ 2 := by
  simp_rw [unrefrMollifiedOcc_const_add]
  exact integral_sub_right_eq_self
    (fun b ↦ (unrefrMollifiedOcc Y τ (n + 1) b - unrefrMollifiedOcc Y τ n b) ^ 2) x

private lemma lintegral_ofReal_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : AEMeasurable g μ) {b : ℝ} (hb : 0 ≤ b)
    (hg2 : ∫⁻ a, ENNReal.ofReal (g a ^ 2) ∂μ ≤ ENNReal.ofReal (b ^ 2)) :
    ∫⁻ a, ENNReal.ofReal |g a| ∂μ ≤ ENNReal.ofReal b * (μ Set.univ) ^ (1 / 2 : ℝ) := by
  have hf_m : AEMeasurable (fun a ↦ ENNReal.ofReal |g a|) μ :=
    (continuous_abs.aemeasurable.comp_aemeasurable hg).ennreal_ofReal
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    hf_m (aemeasurable_const : AEMeasurable (fun _ : α ↦ (1 : ℝ≥0∞)) μ)
  have hl1 : ∫⁻ a, ENNReal.ofReal |g a| ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (b ^ 2) := by
    refine (lintegral_congr fun a ↦ ?_).trans_le hg2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs1 : (∫⁻ a, ENNReal.ofReal |g a| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b := by
    calc (∫⁻ a, ENNReal.ofReal |g a| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (b ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hl1 (by positivity)
      _ = ENNReal.ofReal b := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hb 2) (by positivity),
            ← Real.rpow_natCast b 2, ← Real.rpow_mul hb]; norm_num
  have h1 : (∫⁻ _ : α, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (μ Set.univ) ^ (1 / 2 : ℝ) := by
    simp
  have hcs' : ∫⁻ a, ENNReal.ofReal |g a| ∂μ ≤
      (∫⁻ a, ENNReal.ofReal |g a| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ _ : α, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, mul_one] using hcs
  exact hcs'.trans (mul_le_mul hrhs1 h1.le (by positivity) (by positivity))

private lemma ae_summable_unrefrMollifiedOcc_norm_aux {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∀ᵐ ω ∂P_B, Summable (fun n : ℕ ↦ Real.sqrt (∫ b : ℝ,
      (unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω) τ n b) ^ 2)) := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let D (n : ℕ) (ω : Ω_B) := ∫ b : ℝ,
    (unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b -
      unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b) ^ 2
  have hm_occ (k : ℕ) : Measurable (fun p : Ω_B × ℝ ↦
      unrefrMollifiedOcc (fun s ↦ reflectedContMod B s p.1) τ k p.2) :=
    measurable_unrefrMollifiedOcc_joint (Y := fun ω s ↦ reflectedContMod B s ω)
      ((measurable_uncurry_reflectedContMod hB_meas).comp
        (measurable_snd.prodMk measurable_fst)) τ k
  have hm_D (n : ℕ) : Measurable (D n) := by
    have hm_sq := (((hm_occ (n + 1)).sub (hm_occ n)).pow_const 2).ennreal_ofReal
    have heq : D n = fun ω ↦ (∫⁻ b : ℝ, ENNReal.ofReal
        ((unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b -
          unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b) ^ 2)).toReal := by
      ext ω
      have hlp : MemLp (fun b ↦ unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b -
          unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b) 2 volume :=
        (memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ (n + 1)).sub
          (memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ n)
      dsimp [D]; rw [← ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [heq]; exact hm_sq.lintegral_prod_right'.ennreal_toReal
  have hD_nn (n : ℕ) (ω : Ω_B) : 0 ≤ D n ω := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_int (n : ℕ) : Integrable (D n) P_B := by
    let M := 2 * (τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale (n + 1)))⁻¹) +
      2 * (τ ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale n))⁻¹)
    refine Integrable.of_bound (hm_D n).aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hD_nn n ω)]
    have h1 := memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ (n + 1)
    have h0 := memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ n
    have hmono : D n ω ≤ ∫ b : ℝ,
        (2 * unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b ^ 2 +
          2 * unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b ^ 2) :=
      integral_mono (h1.sub h0).integrable_sq
        ((h1.integrable_sq.const_mul 2).add (h0.integrable_sq.const_mul 2)) fun b ↦ by
        nlinarith [sq_nonneg (unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b +
          unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b)]
    rw [integral_add (h1.integrable_sq.const_mul 2) (h0.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono.trans (add_le_add
      (mul_le_mul_of_nonneg_left (unrefrMollifiedOcc_sq_integral_le
        (continuous_reflectedContMod B ω).measurable hτ (n + 1)) (by norm_num))
      (mul_le_mul_of_nonneg_left (unrefrMollifiedOcc_sq_integral_le
        (continuous_reflectedContMod B ω).measurable hτ n) (by norm_num)))
  let c (n : ℕ) := Real.sqrt (2 * τ) * (2 : ℝ)⁻¹ ^ n
  have hterm_le (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (Real.sqrt (D n ω)) ∂P_B) ≤ ENNReal.ofReal (c n) := by
    have hc_sq : c n ^ 2 = 2 * τ * (4 : ℝ)⁻¹ ^ n := by
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hD_le : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (D n ω) ^ 2) ∂P_B ≤ ENNReal.ofReal (c n ^ 2) := by
      simp_rw [Real.sq_sqrt (hD_nn n _)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_int n) (Eventually.of_forall (hD_nn n)), hc_sq]
      exact ENNReal.ofReal_le_ofReal (integral_unrefrMollifiedOcc_sub_sq_le hB hB_meas hτ n)
    simpa only [measure_univ, ENNReal.one_rpow, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)] using
      lintegral_ofReal_abs_le (hm_D n).sqrt.aemeasurable (by positivity) hD_le
  have htsum_c : Summable c := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_top : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.sqrt (D n ω)) ∂P_B) < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hm_D n).sqrt.ennreal_ofReal.aemeasurable]
    calc (∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.sqrt (D n ω)) ∂P_B)
        ≤ ∑' n : ℕ, ENNReal.ofReal (c n) := tsum_le_tsum hterm_le
      _ ≤ ENNReal.ofReal (∑' n : ℕ, c n) := by
          rw [tsum_eq_iSup_sum]
          exact iSup_le fun s ↦ by
            rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
            exact ENNReal.ofReal_le_ofReal (htsum_c.sum_le_tsum s fun n _ ↦ by positivity)
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n ↦ (hm_D n).sqrt.ennreal_ofReal)
    hsum_top.ne] with ω hω
  simp_rw [integral_unrefrMollifiedOcc_add_sub_sq_eq]
  exact (summable_iff_iSup_sum_range_ennreal_lt_top fun _ ↦ Real.sqrt_nonneg _).mpr
    ((iSup_le fun N ↦ sum_le_tsum (Finset.range N)).trans_lt hω)

/-- Almost-sure summability of `L²(ℝ)` increments of `unrefrMollifiedOcc` along
`reflectedContMod B`: for `IsBrownianReal B P_B` with measurable coordinates and `τ > 0`,
`∀ᵐ ω ∂P_B, Summable (fun n ↦ ‖h_{n+1} - h_n‖_{L²(ℝ)})`. -/
theorem ae_summable_unrefrMollifiedOcc_norm {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ ω ∂P_B, Summable (fun n : ℕ ↦ Real.sqrt (∫ b : ℝ,
      (unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n b) ^ 2)) := by
  filter_upwards [ae_summable_unrefrMollifiedOcc_norm_aux hB hB_meas hτ 0] with ω hω
  simpa only [zero_add] using hω

/-- Shifted version of `ae_summable_unrefrMollifiedOcc_norm` for
`s ↦ x + reflectedContMod B s ω`. -/
theorem ae_summable_unrefrMollifiedOcc_add_norm {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∀ᵐ ω ∂P_B, Summable (fun n : ℕ ↦ Real.sqrt (∫ b : ℝ,
      (unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω) τ n b) ^ 2)) :=
  ae_summable_unrefrMollifiedOcc_norm_aux hB hB_meas hτ x

private lemma brownianHeatKernel_tendsto_zero_of_ne_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ brownianHeatKernel (localTimeScale n) δ) atTop (𝓝 0) := by
  have hbd (n : ℕ) : brownianHeatKernel (localTimeScale n) δ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (2 / δ ^ 2) * Real.sqrt (localTimeScale n) := by
    have hε := localTimeScale_pos n
    have h_exp : Real.exp (-δ ^ 2 / (2 * localTimeScale n)) ≤ 2 * localTimeScale n / δ ^ 2 := by
      calc Real.exp (-δ ^ 2 / (2 * localTimeScale n))
          = (Real.exp (δ ^ 2 / (2 * localTimeScale n)))⁻¹ := by rw [neg_div, Real.exp_neg]
        _ ≤ (δ ^ 2 / (2 * localTimeScale n))⁻¹ :=
            inv_anti₀ (by positivity)
              (by linarith [Real.add_one_le_exp (δ ^ 2 / (2 * localTimeScale n))])
        _ = 2 * localTimeScale n / δ ^ 2 := by rw [inv_div]
    have hrt : (Real.sqrt (localTimeScale n))⁻¹ * localTimeScale n =
        Real.sqrt (localTimeScale n) := by
      calc (Real.sqrt (localTimeScale n))⁻¹ * localTimeScale n
          = (Real.sqrt (localTimeScale n))⁻¹ *
              (Real.sqrt (localTimeScale n) * Real.sqrt (localTimeScale n)) := by
            rw [Real.mul_self_sqrt hε.le]
        _ = Real.sqrt (localTimeScale n) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
    rw [brownianHeatKernel_eq_of_pos hε]
    calc (Real.sqrt (2 * Real.pi * localTimeScale n))⁻¹ *
          Real.exp (-δ ^ 2 / (2 * localTimeScale n))
        ≤ (Real.sqrt (2 * Real.pi * localTimeScale n))⁻¹ * (2 * localTimeScale n / δ ^ 2) :=
          mul_le_mul_of_nonneg_left h_exp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 / δ ^ 2) *
            ((Real.sqrt (localTimeScale n))⁻¹ * localTimeScale n) := by
          rw [Real.sqrt_mul (by positivity), mul_inv]; ring
      _ = _ := by rw [hrt]
  have hlim : Tendsto (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (2 / δ ^ 2) *
      Real.sqrt (localTimeScale n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp tendsto_localTimeScale).const_mul
        ((Real.sqrt (2 * Real.pi))⁻¹ * (2 / δ ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ brownianHeatKernel_nonneg _ _) hbd

private lemma exists_dist_le_of_notMem_Icc_range {Y : ℝ≥0 → ℝ} (hY : Continuous Y) {t b : ℝ}
    (hb : b ∉ Set.Icc (sInf ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
      (sSup ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioc 0 t, δ ≤ |Y s.toNNReal - b| := by
  have hcomp : IsCompact ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t) :=
    isCompact_Icc.image (hY.comp continuous_real_toNNReal)
  have hmem (s : ℝ) (hs : s ∈ Set.Ioc 0 t) :
      Y s.toNNReal ∈ Set.Icc (sInf ((fun r : ℝ ↦ Y r.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun r : ℝ ↦ Y r.toNNReal) '' Set.Icc 0 t)) :=
    ⟨csInf_le hcomp.bddBelow ⟨s, Ioc_subset_Icc_self hs, rfl⟩,
     le_csSup hcomp.bddAbove ⟨s, Ioc_subset_Icc_self hs, rfl⟩⟩
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
  rcases hb with hm | hM
  · exact ⟨_ - b, sub_pos.mpr hm, fun s hs ↦ by
      have := (hmem s hs).1; rw [abs_of_nonneg (by linarith)]; linarith⟩
  · exact ⟨b - _, sub_pos.mpr hM, fun s hs ↦ by
      have := (hmem s hs).2; rw [abs_of_nonpos (by linarith)]; linarith⟩

private lemma tendsto_toLp_of_summable_norm_diff {μ : Measure ℝ}
    {f : ℕ → ℝ → ℝ} {L : ℝ → ℝ} (S Ω_dom : Set ℝ)
    (hf_lp : ∀ n, MemLp (f n) 2 μ) (hf_nn : ∀ n x, 0 ≤ f n x) (hL_lp : MemLp L 2 μ)
    (hsum : Summable (fun n ↦ ‖(hf_lp (n + 1)).toLp (f (n + 1)) - (hf_lp n).toLp (f n)‖))
    (hL_mem : ∀ x ∈ S, L x = (Filter.liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop).toReal)
    (hL_not : ∀ x ∉ S, L x = 0)
    (hf_not : ∀ x ∈ Ω_dom \ S, Tendsto (fun n ↦ f n x) atTop (𝓝 0))
    (hΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω_dom) (hμ_cov : ∀ k : ℕ, μ (Set.Icc (-(k : ℝ)) k) < ⊤) :
    Tendsto (fun n ↦ (hf_lp n).toLp (f n)) atTop (𝓝 (hL_lp.toLp L)) := by
  let u : ℕ → Lp ℝ 2 μ := fun n ↦ (hf_lp n).toLp (f n)
  have hcs : CauchySeq u :=
    cauchySeq_of_summable_dist (f := u) (hsum.congr fun n ↦ by rw [dist_comm, dist_eq_norm])
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcs
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (f := u) hg_lim).exists_seq_tendsto_ae
  have hsub_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 ((g : ℝ → ℝ) x)) := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun n ↦ (hf_lp n).coeFn_toLp] with x hx1 hx2
    exact hx1.congr fun k ↦ hx2 (ns k)
  have hpt_sum_k (k : ℕ) : ∀ᵐ x ∂(μ.restrict (Set.Icc (-(k : ℝ)) k)),
      Summable (fun n ↦ |f (n + 1) x - f n x|) := by
    let R := Set.Icc (-(k : ℝ)) k; let ν := μ.restrict R
    let c (n : ℕ) := ‖u (n + 1) - u n‖
    have hterm (n : ℕ) : (∫⁻ x in R, ENNReal.ofReal |f (n + 1) x - f n x| ∂μ) ≤
        ENNReal.ofReal (c n) * (ν Set.univ) ^ (1 / 2 : ℝ) := by
      have hsub_lp : MemLp (fun x ↦ f (n + 1) x - f n x) 2 μ := (hf_lp (n + 1)).sub (hf_lp n)
      have heq_norm : c n ^ 2 = ∫ x, (f (n + 1) x - f n x) ^ 2 ∂μ := by
        have hto : u (n + 1) - u n = hsub_lp.toLp (fun x ↦ f (n + 1) x - f n x) := by
          dsimp [u]; rw [← MemLp.toLp_sub]
          exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ ↦ rfl)
        dsimp [c]; rw [hto, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_; filter_upwards [hsub_lp.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx, sq]
      have hD_int :
          ∫⁻ x, ENNReal.ofReal ((f (n + 1) x - f n x) ^ 2) ∂ν ≤ ENNReal.ofReal (c n ^ 2) := by
        rw [heq_norm, ofReal_integral_eq_lintegral_ofReal hsub_lp.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      exact lintegral_ofReal_abs_le
        (hsub_lp.aestronglyMeasurable.aemeasurable.mono_measure Measure.restrict_le_self)
        (norm_nonneg _) hD_int
    have hm_d (n : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal |f (n + 1) x - f n x|) ν :=
      (continuous_abs.comp_aestronglyMeasurable
        ((hf_lp (n + 1)).aestronglyMeasurable.sub
          (hf_lp n).aestronglyMeasurable)).aemeasurable.ennreal_ofReal.mono_measure
        Measure.restrict_le_self
    have htsum_c := hsum.mul_right ((ν Set.univ) ^ (1 / 2 : ℝ)).toReal
    have htop : (∫⁻ x in R, ∑' n, ENNReal.ofReal |f (n + 1) x - f n x| ∂μ) < ⊤ := by
      rw [lintegral_tsum hm_d]
      have hν_top : (ν Set.univ) ^ (1 / 2 : ℝ) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (by rw [Measure.restrict_apply_univ]; exact (hμ_cov k).ne)
      calc (∑' n, ∫⁻ x in R, ENNReal.ofReal |f (n + 1) x - f n x| ∂μ)
          ≤ ∑' n, ENNReal.ofReal (c n * ((ν Set.univ) ^ (1 / 2 : ℝ)).toReal) :=
            tsum_le_tsum fun n ↦ (hterm n).trans_eq (by
              rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hν_top.ne])
        _ ≤ ENNReal.ofReal (∑' n, c n * ((ν Set.univ) ^ (1 / 2 : ℝ)).toReal) := by
            rw [tsum_eq_iSup_sum]; exact iSup_le fun s ↦ by
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              exact ENNReal.ofReal_le_ofReal (htsum_c.sum_le_tsum s fun _ _ ↦ by positivity)
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm_d) htop.ne] with x hx
    exact (summable_iff_iSup_sum_range_ennreal_lt_top fun _ ↦ abs_nonneg _).mpr
      ((iSup_le fun N ↦ sum_le_tsum (Finset.range N)).trans_lt hx)
  have hpt_sum : ∀ᵐ x ∂μ, Summable (fun n ↦ |f (n + 1) x - f n x|) := by
    have hcov : (⋃ k : ℕ, Set.Icc (-(k : ℝ)) k) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      exact ⟨k, by linarith [(abs_le.mp hk).1], by linarith [(abs_le.mp hk).2]⟩
    rw [ae_iff, ← Set.inter_univ {x | ¬ Summable fun n ↦ |f (n + 1) x - f n x|}, ← hcov,
      Set.inter_iUnion, measure_iUnion_null_iff]
    intro k; have h := hpt_sum_k k; rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h
  have hL_ae : L =ᵐ[μ] (g : ℝ → ℝ) := by
    filter_upwards [hpt_sum, hsub_ae, hΩ_ae] with x hsum_x hsub_x hdom_x
    have hlim_x : Tendsto (fun n ↦ f n x) atTop (𝓝 ((g : ℝ → ℝ) x)) := by
      have htel := hsum_x.of_abs.hasSum.tendsto_sum_nat
      simp_rw [Finset.sum_range_sub (fun n ↦ f n x)] at htel
      have hconv :
          Tendsto (fun N ↦ f N x) atTop (𝓝 ((∑' n, (f (n + 1) x - f n x)) + f 0 x)) := by
        simpa only [sub_add_cancel] using htel.add_const (f 0 x)
      rwa [tendsto_nhds_unique (hconv.comp hns_mono.tendsto_atTop) hsub_x] at hconv
    by_cases hxS : x ∈ S
    · rw [hL_mem x hxS]
      have hg_nn : 0 ≤ (g : ℝ → ℝ) x :=
        ge_of_tendsto hlim_x (Eventually.of_forall fun n ↦ hf_nn n x)
      have hlim_e : Tendsto (fun n ↦ ENNReal.ofReal (f n x)) atTop
          (𝓝 (ENNReal.ofReal ((g : ℝ → ℝ) x))) := (ENNReal.continuous_ofReal.tendsto _).comp hlim_x
      rw [hlim_e.liminf_eq, ENNReal.toReal_ofReal hg_nn]
    · rw [hL_not x hxS]; exact (tendsto_nhds_unique hlim_x (hf_not x ⟨hdom_x, hxS⟩)).symm
  have hg_eq : g = hL_lp.toLp L := by
    rw [← Lp.toLp_coeFn g]; exact (MemLp.toLp_eq_toLp_iff (Lp.memLp g) hL_lp).mpr hL_ae.symm
  rwa [← hg_eq]

/-- Deterministic `L²(ℝ)` convergence of `unrefrMollifiedOcc Y t n` to `pathUnrefrLocalTime Y t`
whenever `Y` is continuous, `0 < t`, and the `L²(ℝ)` increments are summable. -/
theorem tendsto_unrefrMollifiedOcc_path_L2 {Y : ℝ≥0 → ℝ} (hY_cont : Continuous Y)
    {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun n : ℕ ↦ Real.sqrt (∫ b : ℝ,
      (unrefrMollifiedOcc Y t (n + 1) b - unrefrMollifiedOcc Y t n b) ^ 2))) :
    Tendsto (fun n : ℕ ↦ (memLp_unrefrMollifiedOcc hY_cont.measurable t n).toLp
        (unrefrMollifiedOcc Y t n))
      atTop (𝓝 ((memLp_pathUnrefrLocalTime Y t).toLp (pathUnrefrLocalTime Y t))) := by
  classical
  let S := Set.Icc (sInf ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
    (sSup ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
  have hsum_norm : Summable (fun n ↦
      ‖(memLp_unrefrMollifiedOcc hY_cont.measurable t (n + 1)).toLp
          (unrefrMollifiedOcc Y t (n + 1)) -
        (memLp_unrefrMollifiedOcc hY_cont.measurable t n).toLp (unrefrMollifiedOcc Y t n)‖) := by
    refine hsum.congr fun n ↦ ?_
    have hsub := (memLp_unrefrMollifiedOcc hY_cont.measurable t (n + 1)).sub
      (memLp_unrefrMollifiedOcc hY_cont.measurable t n)
    rw [← Real.sqrt_sq (norm_nonneg _), ← MemLp.toLp_sub, norm_toLp_sq_volume hsub]; rfl
  have hL_mem (b : ℝ) (hbS : b ∈ S) : pathUnrefrLocalTime Y t b =
      (Filter.liminf (fun n ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b)) atTop).toReal := by
    rw [pathUnrefrLocalTime_def]
    split_ifs with h <;> [rfl; exact absurd ⟨ht, hY_cont, hbS, hsum⟩ h]
  have hL_not (b : ℝ) (hbS : b ∉ S) : pathUnrefrLocalTime Y t b = 0 := by
    rw [pathUnrefrLocalTime_def]; split_ifs with h <;> [exact absurd h.2.2.1 hbS; rfl]
  have hf_not (b : ℝ) (hb : b ∈ Set.univ \ S) :
      Tendsto (fun n ↦ unrefrMollifiedOcc Y t n b) atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_dist_le_of_notMem_Icc_range hY_cont hb.2
    have hocc_le (n : ℕ) :
        unrefrMollifiedOcc Y t n b ≤ t * brownianHeatKernel (localTimeScale n) δ := by
      rw [unrefrMollifiedOcc_def]; have hε := localTimeScale_pos n; have _ := isFiniteMeasure_Ioc t
      calc (∫ s in Set.Ioc 0 t, brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b))
          ≤ ∫ _ in Set.Ioc 0 t, brownianHeatKernel (localTimeScale n) δ := by
            refine setIntegral_mono_on (integrable_brownianHeatKernel_comp hε
                ((hY_cont.measurable.comp measurable_real_toNNReal).sub measurable_const))
              (integrable_const _) measurableSet_Ioc fun s hs ↦ ?_
            have hsq : δ ^ 2 ≤ (Y s.toNNReal - b) ^ 2 := by
              rw [← sq_abs (Y s.toNNReal - b), ← sq_abs δ, abs_of_pos hδ_pos]
              exact pow_le_pow_left₀ hδ_pos.le (hδ_le s hs) 2
            rw [brownianHeatKernel_eq_of_pos hε, brownianHeatKernel_eq_of_pos hε]; gcongr
        _ = t * brownianHeatKernel (localTimeScale n) δ := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht.le, smul_eq_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (brownianHeatKernel_tendsto_zero_of_ne_zero hδ_pos).const_mul t)
      (unrefrMollifiedOcc_nonneg Y t · b) hocc_le
  exact tendsto_toLp_of_summable_norm_diff S Set.univ
    (fun n ↦ memLp_unrefrMollifiedOcc hY_cont.measurable t n)
    (fun n b ↦ unrefrMollifiedOcc_nonneg Y t n b)
    (memLp_pathUnrefrLocalTime Y t) hsum_norm hL_mem hL_not hf_not
    (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (fun k ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Almost-sure `L²(ℝ)` convergence of `unrefrMollifiedOcc (reflectedContMod B · ω) τ n` to
`pathUnrefrLocalTime (reflectedContMod B · ω) τ` for `τ > 0` and any `IsBrownianReal B P_B` with
measurable coordinates. -/
theorem tendsto_unrefrMollifiedOcc_L2_ae {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ ω ∂P_B, Tendsto (fun n : ℕ ↦
      (memLp_unrefrMollifiedOcc (continuous_reflectedContMod B ω).measurable τ n).toLp
        (unrefrMollifiedOcc (fun s ↦ reflectedContMod B s ω) τ n))
      atTop (𝓝 ((memLp_pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω) τ).toLp
        (pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω) τ))) := by
  filter_upwards [ae_summable_unrefrMollifiedOcc_norm hB hB_meas hτ] with ω hsum
  exact tendsto_unrefrMollifiedOcc_path_L2 (continuous_reflectedContMod B ω) hτ hsum

/-- Shifted almost-sure `L²(ℝ)` convergence for `s ↦ x + reflectedContMod B s ω`. -/
theorem tendsto_unrefrMollifiedOcc_add_L2_ae {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∀ᵐ ω ∂P_B, Tendsto (fun n : ℕ ↦
      (memLp_unrefrMollifiedOcc ((continuous_const.add
          (continuous_reflectedContMod B ω)).measurable) τ n).toLp
        (unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω) τ n))
      atTop (𝓝 ((memLp_pathUnrefrLocalTime (fun s ↦ x + reflectedContMod B s ω) τ).toLp
        (pathUnrefrLocalTime (fun s ↦ x + reflectedContMod B s ω) τ))) := by
  filter_upwards [ae_summable_unrefrMollifiedOcc_add_norm hB hB_meas hτ x] with ω hsum
  exact tendsto_unrefrMollifiedOcc_path_L2 (continuous_const.add (continuous_reflectedContMod B ω))
    hτ hsum

/-- Deterministic `L²((0, ∞))` convergence of `reflectedMollifiedOcc X t n` to
`pathReflectedLocalTime X t` whenever `X` is continuous, nonnegative, `0 < t`, and the
`L²((0, ∞))` increments are summable. -/
theorem tendsto_reflectedMollifiedOcc_path_L2 {X : ℝ≥0 → ℝ} (hX_cont : Continuous X)
    (hX_nn : ∀ s, 0 ≤ X s) {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun n : ℕ ↦ halfLineL2Norm
      (fun a ↦ reflectedMollifiedOcc X t (n + 1) a - reflectedMollifiedOcc X t n a))) :
    Tendsto (fun n : ℕ ↦ (memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp
        (reflectedMollifiedOcc X t n))
      atTop (𝓝 ((memLp_pathReflectedLocalTime X t).toLp (pathReflectedLocalTime X t))) := by
  classical
  let S := Set.Ioi 0 ∩ Set.Icc (sInf ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
    (sSup ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
  have hsum_norm : Summable (fun n ↦
      ‖(memLp_reflectedMollifiedOcc hX_cont.measurable t (n + 1)).toLp
          (reflectedMollifiedOcc X t (n + 1)) -
        (memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp
          (reflectedMollifiedOcc X t n)‖) := by
    refine hsum.congr fun n ↦ ?_
    have hsub := (memLp_reflectedMollifiedOcc hX_cont.measurable t (n + 1)).sub
      (memLp_reflectedMollifiedOcc hX_cont.measurable t n)
    rw [← MemLp.toLp_sub, norm_toLp_eq_halfLineL2Norm hsub]
    exact (congrArg halfLineL2Norm (funext fun _ ↦ rfl)).symm
  have hL_mem (a : ℝ) (haS : a ∈ S) : pathReflectedLocalTime X t a =
      (Filter.liminf (fun n ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a)) atTop).toReal := by
    rw [pathReflectedLocalTime_def]
    split_ifs with h <;> [rfl; exact absurd ⟨ht, hX_cont, hX_nn, haS.1, haS.2, hsum⟩ h]
  have hL_not (a : ℝ) (haS : a ∉ S) : pathReflectedLocalTime X t a = 0 := by
    rw [pathReflectedLocalTime_def]
    split_ifs with h <;> [exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1⟩ haS; rfl]
  have hf_not (a : ℝ) (ha : a ∈ Set.Ioi (0 : ℝ) \ S) :
      Tendsto (fun n ↦ reflectedMollifiedOcc X t n a) atTop (𝓝 0) := by
    have ha_pos : 0 < a := ha.1
    obtain ⟨δ, hδ_pos, hδ_le⟩ :=
      exists_dist_le_of_notMem_Icc_range hX_cont fun h ↦ ha.2 ⟨ha_pos, h⟩
    have hocc_le (n : ℕ) : reflectedMollifiedOcc X t n a ≤
        t * (brownianHeatKernel (localTimeScale n) δ +
          brownianHeatKernel (localTimeScale n) a) := by
      rw [reflectedMollifiedOcc_def]
      have hε := localTimeScale_pos n; have _ := isFiniteMeasure_Ioc t
      calc (∫ s in Set.Ioc 0 t, reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a)
          ≤ ∫ _ in Set.Ioc 0 t, (brownianHeatKernel (localTimeScale n) δ +
              brownianHeatKernel (localTimeScale n) a) := by
            refine setIntegral_mono_on (Integrable.of_bound
                ((measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
                  ((hX_cont.measurable.comp measurable_real_toNNReal).prodMk
                    measurable_const))).aestronglyMeasurable)
                (2 / Real.sqrt (2 * Real.pi * localTimeScale n)) (Eventually.of_forall fun _ ↦ by
                  rw [Real.norm_of_nonneg (reflectedHeatKernel_nonneg _ _ _)]
                  exact reflectedHeatKernel_le hε _ _))
              (integrable_const _) measurableSet_Ioc fun s hs ↦ ?_
            have hsq1 : δ ^ 2 ≤ (X s.toNNReal - a) ^ 2 := by
              rw [← sq_abs (X s.toNNReal - a), ← sq_abs δ, abs_of_pos hδ_pos]
              exact pow_le_pow_left₀ hδ_pos.le (hδ_le s hs) 2
            have hsq2 : a ^ 2 ≤ (X s.toNNReal + a) ^ 2 := by nlinarith [hX_nn s.toNNReal, ha_pos]
            rw [reflectedHeatKernel_def, brownianHeatKernel_eq_of_pos hε,
              brownianHeatKernel_eq_of_pos hε, brownianHeatKernel_eq_of_pos hε,
              brownianHeatKernel_eq_of_pos hε]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (by positivity))
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (by positivity))
        _ = t * (brownianHeatKernel (localTimeScale n) δ +
              brownianHeatKernel (localTimeScale n) a) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ht.le, smul_eq_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, mul_zero] using
        ((brownianHeatKernel_tendsto_zero_of_ne_zero hδ_pos).add
          (brownianHeatKernel_tendsto_zero_of_ne_zero ha_pos)).const_mul t)
      (reflectedMollifiedOcc_nonneg X t · a) hocc_le
  exact tendsto_toLp_of_summable_norm_diff S (Set.Ioi 0)
    (fun n ↦ memLp_reflectedMollifiedOcc hX_cont.measurable t n)
    (fun n a ↦ reflectedMollifiedOcc_nonneg X t n a)
    (memLp_pathReflectedLocalTime X t) hsum_norm hL_mem hL_not hf_not
    (ae_restrict_mem measurableSet_Ioi)
    (fun k ↦ (Measure.restrict_le_self _).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))

private def riemannReflected (τ : ℝ) (n m : ℕ) (γ : ℝ≥0 → ℝ) (a : ℝ) : ℝ :=
  (τ / ((m : ℝ) + 1)) * ∑ j : Fin (m + 1), reflectedHeatKernel (localTimeScale n)
    (γ (((((j : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) * τ).toNNReal) a

private def riemannTruncSq (τ : ℝ) (n R m : ℕ) (γ : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal
    ((riemannReflected τ (n + 1) m γ a - riemannReflected τ n m γ a) ^ 2)

private def riemannFullNorm (τ : ℝ) (n : ℕ) (γ : ℝ≥0 → ℝ) : ℝ :=
  Real.sqrt (⨆ R : ℕ, Filter.liminf (fun m : ℕ ↦ riemannTruncSq τ n R m γ) atTop).toReal

private def badLocalTimePath (τ : ℝ) (γ : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Summable (fun n : ℕ ↦ riemannFullNorm τ n γ)) (Classical.propDecidable _) 0 1

private lemma measurable_riemannReflected (τ : ℝ) (n m : ℕ) :
    Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ riemannReflected τ n m p.1 p.2) := by
  have hm_term (j : Fin (m + 1)) : Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦
      reflectedHeatKernel (localTimeScale n)
        (p.1 (((((j : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) * τ).toNNReal) p.2) := by
    let s : ℝ≥0 := (((((j : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) * τ).toNNReal
    have hm_x : Measurable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ p.1 s) :=
      (measurable_pi_apply s).comp measurable_fst
    exact measurable_uncurry_reflectedHeatKernel.comp
      ((measurable_const (a := localTimeScale n)).prodMk (hm_x.prodMk measurable_snd))
  have heq : (fun p : (ℝ≥0 → ℝ) × ℝ ↦ riemannReflected τ n m p.1 p.2) =
      fun p ↦ (τ / ((m : ℝ) + 1)) * ∑ j : Fin (m + 1),
        reflectedHeatKernel (localTimeScale n)
          (p.1 (((((j : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) * τ).toNNReal) p.2 := rfl
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ hm_term j)

private lemma measurable_badLocalTimePath (τ : ℝ) : Measurable (badLocalTimePath τ) := by
  classical
  have hm_tr (n R m : ℕ) : Measurable (riemannTruncSq τ n R m) :=
    (((((measurable_riemannReflected τ (n + 1) m).sub
      (measurable_riemannReflected τ n m)).pow_const 2).ennreal_ofReal)).lintegral_prod_right'
  have hm_full (n : ℕ) : Measurable (riemannFullNorm τ n) :=
    Real.continuous_sqrt.measurable.comp
      ((Measurable.iSup fun R ↦ Measurable.liminf fun m ↦ hm_tr n R m).ennreal_toReal)
  exact Measurable.ite (measurableSet_summable_of_nonneg hm_full fun _ _ ↦ Real.sqrt_nonneg _)
    measurable_const measurable_const

private lemma tendsto_riemannReflected_pt {τ : ℝ} (hτ : 0 < τ) (n : ℕ)
    {γ : ℝ≥0 → ℝ} (hγ : Continuous γ) (a : ℝ) :
    Tendsto (fun m : ℕ ↦ riemannReflected τ n m γ a) atTop (𝓝 (reflectedMollifiedOcc γ τ n a)) := by
  let f (s : ℝ) := reflectedHeatKernel (localTimeScale n) (γ s.toNNReal) a
  have hf_cont : Continuous f := by
    have hfun : f = fun s ↦ (Real.exp (-(γ s.toNNReal - a) ^ 2 / (2 * localTimeScale n)) +
        Real.exp (-(γ s.toNNReal + a) ^ 2 / (2 * localTimeScale n))) /
          Real.sqrt (2 * Real.pi * localTimeScale n) :=
      funext fun _ ↦ reflectedHeatKernel_eq_div_sqrt_of_pos (localTimeScale_pos n) _ _
    rw [hfun]; have := hγ.comp continuous_real_toNNReal; fun_prop
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn)
    (ε / (2 * τ)) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ_pos hτ)
  filter_upwards [eventually_ge_atTop M] with m hm
  let h := τ / ((m : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    calc h = τ * (1 / ((m : ℝ) + 1)) := by ring
      _ ≤ τ * (1 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hτ.le
      _ < τ * (δ / τ) := mul_lt_mul_of_pos_left hM hτ
      _ = δ := mul_div_cancel₀ _ hτ.ne'
  have hpart (k : ℕ) : (∫ s in Set.Ioc 0 ((k : ℝ) * h), f s) =
      ∑ j ∈ Finset.range k, ∫ s in Set.Ioc ((j : ℝ) * h) (((j : ℝ) + 1) * h), f s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Ioc_union_Ioc_eq_Ioc (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
        (by push_cast; nlinarith [hh_pos]), setIntegral_union (disjoint_left.mpr
          fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioc _ _) ↦ h1.2.not_gt h2.1)
        measurableSet_Ioc (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self), ih,
        Finset.sum_range_succ]
      push_cast; rfl
  have hτ_eq : ((m + 1 : ℕ) : ℝ) * h = τ := by
    dsimp [h]; push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have hfull : reflectedMollifiedOcc γ τ n a =
      ∑ j : Fin (m + 1), ∫ s in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h), f s := by
    rw [reflectedMollifiedOcc_def, ← hτ_eq, hpart (m + 1), ← Fin.sum_univ_eq_sum_range]
  have hriem : riemannReflected τ n m γ a =
      ∑ j : Fin (m + 1), ∫ _ in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h),
        f ((((j : ℕ) : ℝ) + 1) * h) := by
    dsimp [riemannReflected]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      show (((j : ℕ) : ℝ) + 1) * h - ((j : ℕ) : ℝ) * h = h by ring,
      ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul,
      show (((((j : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) * τ) = (((j : ℕ) : ℝ) + 1) * h by
        dsimp [h]; ring]
  have hterm (j : Fin (m + 1)) :
      ‖(∫ _ in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h), f ((((j : ℕ) : ℝ) + 1) * h)) -
        (∫ s in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h), f s)‖ ≤
        h * (ε / (2 * τ)) := by
    have hj_le : (((j : ℕ) : ℝ) + 1) * h ≤ τ := by
      rw [← hτ_eq]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) hh_pos.le
    rw [← integral_sub (integrable_const _)
      (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm1 : (∫ s in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h),
        ‖f ((((j : ℕ) : ℝ) + 1) * h) - f s‖) ≤
        ∫ _ in Set.Ioc (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h), (ε / (2 * τ)) :=
      setIntegral_mono_on ((integrable_const _).sub
          (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).norm
        (integrable_const _) measurableSet_Ioc fun s hs ↦ (hδ _ ⟨by positivity, hj_le⟩ _
          ⟨(mul_nonneg (Nat.cast_nonneg _) hh_pos.le).trans hs.1.le, hs.2.trans hj_le⟩
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1])).le
    rwa [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      show (((j : ℕ) : ℝ) + 1) * h - ((j : ℕ) : ℝ) * h = h by ring,
      ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul] at hm1
  rw [Real.dist_eq, hriem, hfull, ← Finset.sum_sub_distrib]
  calc ‖∑ j : Fin (m + 1), _‖ ≤ ∑ j : Fin (m + 1), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (m + 1), (h * (ε / (2 * τ))) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast
        dsimp [h]; field_simp [hτ.ne']
    _ < ε := half_lt_self hε

private lemma riemannFullNorm_eq_of_continuous {τ : ℝ} (hτ : 0 < τ) (n : ℕ)
    {γ : ℝ≥0 → ℝ} (hγ : Continuous γ) :
    riemannFullNorm τ n γ = halfLineL2Norm
      (fun a ↦ reflectedMollifiedOcc γ τ (n + 1) a - reflectedMollifiedOcc γ τ n a) := by
  let d (a : ℝ) := reflectedMollifiedOcc γ τ (n + 1) a - reflectedMollifiedOcc γ τ n a
  have hm_r (k m : ℕ) : Measurable (fun a ↦ riemannReflected τ k m γ a) :=
    (measurable_riemannReflected τ k m).comp (measurable_const.prodMk measurable_id)
  have hm_occ (k : ℕ) : Measurable (reflectedMollifiedOcc γ τ k) :=
    (measurable_reflectedMollifiedOcc_joint (Y := fun (_ : Unit) s ↦ γ s)
      (hγ.measurable.comp measurable_snd) τ k).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hm_d : Measurable d := (hm_occ (n + 1)).sub (hm_occ n)
  have hd_lp : MemLp d 2 saoHalfLineMeasure :=
    (memLp_reflectedMollifiedOcc hγ.measurable τ (n + 1)).sub
      (memLp_reflectedMollifiedOcc hγ.measurable τ n)
  have hbd_r (k m : ℕ) (a : ℝ) : 0 ≤ riemannReflected τ k m γ a ∧
      riemannReflected τ k m γ a ≤ τ * (2 / Real.sqrt (2 * Real.pi * localTimeScale k)) := by
    refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ reflectedHeatKernel_nonneg _ _ _), ?_⟩
    calc riemannReflected τ k m γ a
        ≤ (τ / ((m : ℝ) + 1)) * ∑ _j : Fin (m + 1),
            (2 / Real.sqrt (2 * Real.pi * localTimeScale k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
            reflectedHeatKernel_le (localTimeScale_pos k) _ _) (by positivity)
      _ = τ * (2 / Real.sqrt (2 * Real.pi * localTimeScale k)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  let M := (τ * (2 / Real.sqrt (2 * Real.pi * localTimeScale (n + 1))) +
    τ * (2 / Real.sqrt (2 * Real.pi * localTimeScale n))) ^ 2
  have htrunc_lim (R : ℕ) : Filter.liminf (fun m : ℕ ↦ riemannTruncSq τ n R m γ) atTop =
      ∫⁻ a in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (d a ^ 2) := by
    let μR := volume.restrict (Set.Ioc (0 : ℝ) (R : ℝ))
    have _ := isFiniteMeasure_Ioc (R : ℝ)
    have hbound (m : ℕ) : ∀ᵐ a ∂μR,
        ‖(riemannReflected τ (n + 1) m γ a - riemannReflected τ n m γ a) ^ 2‖ ≤ M :=
      Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
          rw [abs_of_nonneg (hbd_r (n + 1) m a).1, abs_of_nonneg (hbd_r n m a).1]
          exact add_le_add (hbd_r (n + 1) m a).2 (hbd_r n m a).2)) 2
    have hm_r_int (m : ℕ) : Integrable (fun a ↦
        (riemannReflected τ (n + 1) m γ a - riemannReflected τ n m γ a) ^ 2) μR :=
      Integrable.of_bound
        ((((hm_r (n + 1) m).sub (hm_r n m)).pow_const 2).aestronglyMeasurable) M (hbound m)
    have hdct : Tendsto (fun m ↦ ∫ a, (riemannReflected τ (n + 1) m γ a -
        riemannReflected τ n m γ a) ^ 2 ∂μR) atTop (𝓝 (∫ a, d a ^ 2 ∂μR)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun m ↦ (((hm_r (n + 1) m).sub (hm_r n m)).pow_const 2).aestronglyMeasurable)
        (integrable_const _) hbound (Eventually.of_forall fun a ↦
          ((tendsto_riemannReflected_pt hτ (n + 1) hγ a).sub
            (tendsto_riemannReflected_pt hτ n hγ a)).pow 2)
    have hlim_eq : Tendsto (fun m ↦ riemannTruncSq τ n R m γ) atTop
        (𝓝 (∫⁻ a in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (d a ^ 2))) := by
      have hr_eq (m : ℕ) : riemannTruncSq τ n R m γ =
          ENNReal.ofReal (∫ a, (riemannReflected τ (n + 1) m γ a -
            riemannReflected τ n m γ a) ^ 2 ∂μR) :=
        (ofReal_integral_eq_lintegral_ofReal (hm_r_int m)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      have hd_eq : (∫⁻ a in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (d a ^ 2)) =
          ENNReal.ofReal (∫ a, d a ^ 2 ∂μR) :=
        (ofReal_integral_eq_lintegral_ofReal
          (hd_lp.integrable_sq.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      simp_rw [hr_eq, hd_eq]; exact (ENNReal.continuous_ofReal.tendsto _).comp hdct
    exact hlim_eq.liminf_eq
  let g (R : ℕ) := (Set.Ioc (0 : ℝ) (R : ℝ)).indicator fun a ↦ ENNReal.ofReal (d a ^ 2)
  have hg_mono : Monotone g := fun _ _ hR a ↦
    Set.indicator_le_indicator_of_subset (Set.Ioc_subset_Ioc_right (by exact_mod_cast hR))
      (fun _ ↦ bot_le) a
  have hg_sup : (⨆ R : ℕ, g R) =
      (Set.Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (d a ^ 2)) := by
    ext a; simp only [iSup_apply, g]
    by_cases ha : 0 < a
    · obtain ⟨R, hR⟩ := exists_nat_gt a
      rw [Set.indicator_of_mem ha]
      have haR : a ∈ Set.Ioc (0 : ℝ) (R : ℝ) := ⟨ha, hR.le⟩
      exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) _)
        (le_iSup_of_le R (by rw [Set.indicator_of_mem haR]))
    · rw [Set.indicator_of_notMem ha]
      refine le_antisymm (iSup_le fun R ↦ ?_) bot_le
      have hna : a ∉ Set.Ioc (0 : ℝ) (R : ℝ) := fun h ↦ ha h.1
      rw [Set.indicator_of_notMem hna]
  have hfull_eq : (⨆ R : ℕ, Filter.liminf (fun m : ℕ ↦ riemannTruncSq τ n R m γ) atTop) =
      ENNReal.ofReal (∫ a in Set.Ioi (0 : ℝ), d a ^ 2) := by
    have hl (R : ℕ) : (∫⁻ a in Set.Ioc (0 : ℝ) (R : ℝ), ENNReal.ofReal (d a ^ 2)) =
        ∫⁻ a, g R a := by rw [← lintegral_indicator measurableSet_Ioc]
    have hsup_int : (⨆ R : ℕ, ∫⁻ a, g R a) = ∫⁻ a, ⨆ R : ℕ, g R a :=
      (lintegral_iSup (fun R ↦ ((hm_d.pow_const 2).ennreal_ofReal.indicator
        measurableSet_Ioc)) hg_mono).symm
    have hg_sup_pt (a : ℝ) : (⨆ R : ℕ, g R a) =
        (Set.Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (d a ^ 2)) a := by
      simpa only [iSup_apply] using congrFun hg_sup a
    simp_rw [htrunc_lim, hl]
    rw [hsup_int]
    simp_rw [hg_sup_pt]
    rw [lintegral_indicator measurableSet_Ioi]
    exact (ofReal_integral_eq_lintegral_ofReal hd_lp.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [riemannFullNorm, hfull_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    halfLineL2Norm_def, halfLineL2NormSq_def]

private lemma reflectedMollifiedOcc_split_half {X : ℝ≥0 → ℝ} (hX : Continuous X)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℝ) :
    reflectedMollifiedOcc X t n a =
      reflectedMollifiedOcc (fun s ↦ X (min s (t / 2).toNNReal)) (t / 2) n a +
      reflectedMollifiedOcc (fun s ↦ X (t.toNNReal - min s (t / 2).toNNReal)) (t / 2) n a := by
  have ht2 : 0 < t / 2 := half_pos ht
  let f (s : ℝ) := reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a
  have hf_cont : Continuous f := by
    have hfun : f = fun s ↦ (Real.exp (-(X s.toNNReal - a) ^ 2 / (2 * localTimeScale n)) +
        Real.exp (-(X s.toNNReal + a) ^ 2 / (2 * localTimeScale n))) /
          Real.sqrt (2 * Real.pi * localTimeScale n) :=
      funext fun _ ↦ reflectedHeatKernel_eq_div_sqrt_of_pos (localTimeScale_pos n) _ _
    rw [hfun]; have := hX.comp continuous_real_toNNReal; fun_prop
  have hint (c d : ℝ) : IntegrableOn f (Set.Ioc c d) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [reflectedMollifiedOcc_def, ← Ioc_union_Ioc_eq_Ioc ht2.le (by linarith),
    setIntegral_union (disjoint_left.mpr
      fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioc _ _) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hint 0 (t / 2)) (hint (t / 2) t),
    reflectedMollifiedOcc_def, reflectedMollifiedOcc_def]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp [f]; congr 2; rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
  · rw [← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      ← intervalIntegral.integral_of_le ht2.le]
    have hcomp := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t / 2)
    rw [sub_zero, show t - t / 2 = t / 2 by ring] at hcomp
    rw [← hcomp]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht2.le] at hu; dsimp [f]; congr 2; apply NNReal.eq
    rw [Real.coe_toNNReal _ (by linarith [hu.2]),
      NNReal.coe_sub ((min_le_right _ _).trans (Real.toNNReal_le_toNNReal (by linarith [hu.2]))),
      min_eq_left (Real.toNNReal_le_toNNReal hu.2), Real.coe_toNNReal _ ht.le,
      Real.coe_toNNReal _ hu.1]

/-- Almost-sure summability of `L²((0, ∞))` increments of `reflectedMollifiedOcc` along the
diagonal reflected Brownian bridge `reflectedBrownianBridge t x B` under
`reflectedBridgeMeasure P_B` for `0 < t` and `0 < x`. -/
theorem ae_summable_reflectedMollifiedOcc {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂(reflectedBridgeMeasure P_B), Summable (fun n : ℕ ↦ halfLineL2Norm
      (fun a ↦ reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t (n + 1) a -
        reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a)) := by
  classical
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let τ := t / 2; have hτ : 0 < τ := half_pos ht
  let F := badLocalTimePath τ; have hF_meas : Measurable F := measurable_badLocalTimePath τ
  have hbad_zero {γ : ℝ≥0 → ℝ} (hγ : Continuous γ) (hF0 : F γ = 0) :
      Summable (fun n ↦ halfLineL2Norm
        (fun a ↦ reflectedMollifiedOcc γ τ (n + 1) a - reflectedMollifiedOcc γ τ n a)) := by
    simp_rw [← riemannFullNorm_eq_of_continuous hτ _ hγ]
    by_contra hnot; dsimp [F, badLocalTimePath] at hF0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hF0; exact one_ne_zero hF0
  have hpb_zero : (∫⁻ ω_B, F (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B|
      else |x + B τ.toNNReal ω_B|) ∂P_B) = 0 := by
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
    filter_upwards [ae_forall_reflectedContMod_eq hB,
      ae_summable_unrefrMollifiedOcc_add_norm hB hB_meas hτ x] with ω_B hmod hsum_u
    let Y : ℝ≥0 → ℝ := fun s ↦ |x + reflectedContMod B (min s τ.toNNReal) ω_B|
    have hY_cont : Continuous Y := continuous_abs.comp (continuous_const.add
      ((continuous_reflectedContMod B ω_B).comp (continuous_id.min continuous_const)))
    have hY_eq :
        (fun s ↦ if s ≤ τ.toNNReal then |x + B s ω_B| else |x + B τ.toNNReal ω_B|) = Y := by
      ext s; dsimp [Y]; rw [← hmod s, ← hmod τ.toNNReal]
      by_cases hs : s ≤ τ.toNNReal
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, min_eq_left hs]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, min_eq_right (le_of_not_ge hs)]
    have hnorm_le (n : ℕ) : halfLineL2Norm
        (fun a ↦ reflectedMollifiedOcc Y τ (n + 1) a - reflectedMollifiedOcc Y τ n a) ≤
        2 * Real.sqrt (∫ b : ℝ,
          (unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ (n + 1) b -
            unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ n b) ^ 2) := by
      let d (b : ℝ) := unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ (n + 1) b -
        unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ n b
      have hm_xB : Measurable (fun s ↦ x + reflectedContMod B s ω_B) :=
        measurable_const.add (continuous_reflectedContMod B ω_B).measurable
      have hd_lp : MemLp d 2 volume :=
        (memLp_unrefrMollifiedOcc hm_xB τ (n + 1)).sub (memLp_unrefrMollifiedOcc hm_xB τ n)
      have hd_pos : MemLp d 2 saoHalfLineMeasure := hd_lp.mono_measure Measure.restrict_le_self
      have hd_neg : MemLp (fun a ↦ d (-a)) 2 saoHalfLineMeasure :=
        (hd_lp.comp_measurePreserving (Measure.measurePreserving_neg volume)).mono_measure
          Measure.restrict_le_self
      have hocc_eq (k : ℕ) (a : ℝ) : reflectedMollifiedOcc Y τ k a =
          unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ k a +
          unrefrMollifiedOcc (fun s ↦ x + reflectedContMod B s ω_B) τ k (-a) := by
        have h1 : reflectedMollifiedOcc Y τ k a =
            reflectedMollifiedOcc (fun s ↦ |x + reflectedContMod B s ω_B|) τ k a := by
          rw [reflectedMollifiedOcc_def, reflectedMollifiedOcc_def]
          exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            dsimp [Y]; rw [min_eq_left (Real.toNNReal_le_toNNReal hs.2)]
        rw [h1, reflectedMollifiedOcc_abs_eq hm_xB τ k a]
      have heq_f : (fun a ↦ reflectedMollifiedOcc Y τ (n + 1) a - reflectedMollifiedOcc Y τ n a) =
          fun a ↦ d a + d (-a) :=
        funext fun a ↦ by rw [hocc_eq (n + 1) a, hocc_eq n a]; dsimp [d]; ring
      have hn1 : halfLineL2Norm d ≤ Real.sqrt (∫ b : ℝ, d b ^ 2) := by
        rw [halfLineL2Norm_def, halfLineL2NormSq_def]
        exact Real.sqrt_le_sqrt (setIntegral_le_integral hd_lp.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _))
      have hn2 : halfLineL2Norm (fun a ↦ d (-a)) ≤ Real.sqrt (∫ b : ℝ, d b ^ 2) := by
        rw [halfLineL2Norm_def, halfLineL2NormSq_def]
        exact Real.sqrt_le_sqrt ((setIntegral_le_integral
          ((hd_lp.comp_measurePreserving (Measure.measurePreserving_neg volume)).integrable_sq)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
          (MeasureTheory.integral_neg_eq_self (μ := volume) fun b ↦ d b ^ 2))
      rw [heq_f]; linarith [halfLineL2Norm_add_le hd_pos hd_neg]
    have hsum_Y : Summable (fun n ↦ riemannFullNorm τ n Y) := by
      simp_rw [riemannFullNorm_eq_of_continuous hτ _ hY_cont]
      exact Summable.of_nonneg_of_le (fun _ ↦ halfLineL2Norm_nonneg _) hnorm_le (hsum_u.mul_left 2)
    rw [hY_eq]; dsimp [F, badLocalTimePath]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hsum_Y h
  have hmid_zero := (lintegral_Ioi_reflectedHeatKernel_mul_reflectedBrownianBridgeEndpoints
    hB hB_meas hτ x hF_meas).trans hpb_zero
  have hy_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω)
        ∂(reflectedBridgeMeasure P_B) = 0 := by
    have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (reflectedHeatKernel τ x y) *
        ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s ω)
          ∂(reflectedBridgeMeasure P_B)) :=
      ((measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal).mul
        ((hF_meas.comp (measurable_pi_iff.mpr fun s ↦
          (measurable_uncurry_reflectedBrownianBridgeEndpoints hB_meas).comp
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_fst.prodMk
                (measurable_const.prodMk measurable_snd)))))).lintegral_prod_right')
    filter_upwards [(lintegral_eq_zero_iff hm_y).mp hmid_zero,
      ae_restrict_mem measurableSet_Ioi] with y hy _
    exact (mul_eq_zero.mp hy).resolve_left
      (ENNReal.ofReal_pos.mpr (reflectedHeatKernel_pos hτ x y)).ne'
  let G (p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := F p.1 + F p.2
  have hG_meas : Measurable G := (hF_meas.comp measurable_fst).add (hF_meas.comp measurable_snd)
  have hfull_zero : (∫⁻ ω, G (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω,
      fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω)
      ∂(reflectedBridgeMeasure P_B)) = 0 := by
    rw [lintegral_reflectedBrownianBridge_midpoint hB hB_meas ht hx hG_meas]
    have hae0 : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (reflectedHeatKernel τ x y * reflectedHeatKernel τ y x /
          reflectedHeatKernel t x x) *
        ∫⁻ p, G (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1,
          fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) = 0 := by
      filter_upwards [hy_ae] with y hy
      have hm_ep := measurable_path_reflectedBrownianBridgeEndpoints hB_meas τ x y
      let f1 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
        fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.1)
      let f2 : (Ω_B × ℝ) × (Ω_B × ℝ) → ℝ≥0∞ :=
        fun p ↦ F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y B s p.2)
      have hm1 : Measurable f1 := hF_meas.comp (hm_ep.comp measurable_fst)
      have hm2 : Measurable f2 := hF_meas.comp (hm_ep.comp measurable_snd)
      have h1 : (∫⁻ p, f1 p
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) = 0 := by
        rw [lintegral_prod f1 hm1.aemeasurable]; simp [f1, hy]
      have h2 : (∫⁻ p, f2 p
          ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B))) = 0 := by
        rw [lintegral_prod_symm f2 hm2.aemeasurable]; simp [f2, hy]
      change ENNReal.ofReal (reflectedHeatKernel τ x y * reflectedHeatKernel τ y x /
          reflectedHeatKernel t x x) *
        ∫⁻ p, (f1 p + f2 p) ∂((reflectedBridgeMeasure P_B).prod (reflectedBridgeMeasure P_B)) = 0
      rw [lintegral_add_left hm1, h1, h2, add_zero, mul_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hm_split : Measurable (fun ω : Ω_B × ℝ ↦
      G (fun s ↦ reflectedBrownianBridge t x B (min s τ.toNNReal) ω,
        fun s ↦ reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω)) :=
    hG_meas.comp ((measurable_pi_iff.mpr fun s ↦
      measurable_reflectedBrownianBridge hB_meas t x (min s τ.toNNReal)).prodMk
      (measurable_pi_iff.mpr fun s ↦
        measurable_reflectedBrownianBridge hB_meas t x (t.toNNReal - min s τ.toNNReal)))
  filter_upwards [(lintegral_eq_zero_iff hm_split).mp hfull_zero] with ω hω
  change _ = (0 : ℝ≥0∞) at hω
  let γ₁ (s : ℝ≥0) := reflectedBrownianBridge t x B (min s τ.toNNReal) ω
  let γ₂ (s : ℝ≥0) := reflectedBrownianBridge t x B (t.toNNReal - min s τ.toNNReal) ω
  have hγ₁ : Continuous γ₁ :=
    (continuous_reflectedBrownianBridge t x B ω).comp (continuous_id.min continuous_const)
  have hγ₂ : Continuous γ₂ :=
    (continuous_reflectedBrownianBridge t x B ω).comp
      (continuous_const.sub (continuous_id.min continuous_const))
  have hs1 := hbad_zero hγ₁ (nonpos_iff_eq_zero.mp ((le_add_right le_rfl).trans hω.le))
  have hs2 := hbad_zero hγ₂ (nonpos_iff_eq_zero.mp ((le_add_left le_rfl).trans hω.le))
  have hnorm_split (n : ℕ) : halfLineL2Norm
      (fun a ↦ reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t (n + 1) a -
        reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a) ≤
      halfLineL2Norm (fun a ↦
        reflectedMollifiedOcc γ₁ τ (n + 1) a - reflectedMollifiedOcc γ₁ τ n a) +
      halfLineL2Norm (fun a ↦
        reflectedMollifiedOcc γ₂ τ (n + 1) a - reflectedMollifiedOcc γ₂ τ n a) := by
    have hlp1 := (memLp_reflectedMollifiedOcc hγ₁.measurable τ (n + 1)).sub
      (memLp_reflectedMollifiedOcc hγ₁.measurable τ n)
    have hlp2 := (memLp_reflectedMollifiedOcc hγ₂.measurable τ (n + 1)).sub
      (memLp_reflectedMollifiedOcc hγ₂.measurable τ n)
    have heq_s : (fun a ↦
          reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t (n + 1) a -
          reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n a) =
        (fun a ↦ (reflectedMollifiedOcc γ₁ τ (n + 1) a - reflectedMollifiedOcc γ₁ τ n a) +
          (reflectedMollifiedOcc γ₂ τ (n + 1) a - reflectedMollifiedOcc γ₂ τ n a)) := by
      ext a; rw [reflectedMollifiedOcc_split_half (continuous_reflectedBrownianBridge t x B ω)
        ht (n + 1) a, reflectedMollifiedOcc_split_half (continuous_reflectedBrownianBridge t x B ω)
        ht n a]; ring
    rw [heq_s]
    exact halfLineL2Norm_add_le hlp1 hlp2
  exact Summable.of_nonneg_of_le (fun _ ↦ halfLineL2Norm_nonneg _) hnorm_split (hs1.add hs2)

/-- Almost-sure `L²((0, ∞))` convergence of `reflectedMollifiedOcc` to `reflectedLocalTime t x B`
under `reflectedBridgeMeasure P_B` for every `t > 0` and `x > 0`. -/
theorem tendsto_reflectedMollifiedOcc_L2_ae {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {B : ℝ≥0 → Ω_B → ℝ} (hB : IsBrownianReal B P_B)
    (hB_meas : ∀ s : ℝ≥0, Measurable (B s)) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂(reflectedBridgeMeasure P_B), Tendsto (fun n : ℕ ↦
      (memLp_reflectedMollifiedOcc (continuous_reflectedBrownianBridge t x B ω).measurable t n).toLp
        (reflectedMollifiedOcc (fun s ↦ reflectedBrownianBridge t x B s ω) t n))
      atTop (𝓝 ((memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω))) := by
  filter_upwards [ae_summable_reflectedMollifiedOcc hB hB_meas ht hx] with ω hsum
  have hlim := tendsto_reflectedMollifiedOcc_path_L2 (continuous_reflectedBrownianBridge t x B ω)
    (fun s ↦ reflectedBrownianBridge_nonneg t x B s ω) ht hsum
  have hL_eq : (memLp_pathReflectedLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t).toLp
        (pathReflectedLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t) =
      (memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω) :=
    (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall fun a ↦
      (reflectedLocalTime_def t x B ω a).symm)
  rwa [← hL_eq]

end L2Convergence

end ProbabilityTheory
