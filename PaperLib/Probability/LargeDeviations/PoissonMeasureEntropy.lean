module

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Finite-Measure Entropy Geometry, Scaled Poisson Empirical Laws, and Exponential Tilting

This module establishes the finite-measure Prokhorov converse, compactness of Kullback–Leibler
divergence sublevel sets, dense approximation in the weak topology and relative entropy by bounded
continuous log-densities, the scaled Poisson empirical measure law `poissonEmpiricalLaw`, its
exact exponential moment-generating functional, and its Esscher / Girsanov tilting theorem on
Polish Borel spaces:

1. **Finite-measure Prokhorov converse & KL goodness**:
   `isTightMeasureSet_of_isCompact_closure_finiteMeasure` and
   `isGoodRateFunction_klDiv_finiteMeasure` via `PolishFiniteMeasure`
   (`toMassAugmentedProbability`) and `TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le`.
2. **Bounded continuous log-density approximation**
   (`exists_boundedContinuous_exp_withDensity_klDiv_lt`): any finite measure `ω` with
   `klDiv ω ν < ∞` is simultaneously approximated in weak convergence and in relative entropy by
   `ν.withDensity (exp ∘ f)` with `f : E →ᵇ ℝ`.
3. **Scaled Poisson empirical laws, MGF, and Esscher tilting**:
   `empiricalFiniteMeasureOfTuple`, `poissonTupleSampleLaw`, `poissonEmpiricalLaw`,
   `map_toMeasure_poissonEmpiricalLaw`, `integral_exp_poissonEmpiricalLaw`,
   `integral_exp_inv_mul_poissonEmpiricalLaw`, `poissonEmpiricalLaw_withDensity_exp`,
   and exponential tail bounds `poissonEmpiricalLaw_integral_gt_le` and
   `poissonEmpiricalLaw_measureReal_gt_le`.

## Main declarations

- `ProbabilityTheory.isTightMeasureSet_of_isCompact_closure_finiteMeasure`
- `ProbabilityTheory.isGoodRateFunction_klDiv_finiteMeasure`
- `ProbabilityTheory.isFiniteMeasure_withDensity_ofReal_exp`
- `ProbabilityTheory.klDiv_withDensity_ofReal_eq_lintegral`
- `ProbabilityTheory.exists_boundedContinuous_exp_withDensity_klDiv_lt`
- `ProbabilityTheory.empiricalFiniteMeasureOfTuple`,
  `ProbabilityTheory.poissonTupleSampleLaw`,
  `ProbabilityTheory.poissonEmpiricalLaw`
- `ProbabilityTheory.map_toMeasure_poissonEmpiricalLaw`,
  `ProbabilityTheory.lintegral_ofReal_exp_poissonEmpiricalLaw`,
  `ProbabilityTheory.integral_exp_poissonEmpiricalLaw`,
  `ProbabilityTheory.integral_exp_inv_mul_poissonEmpiricalLaw`,
  `ProbabilityTheory.poissonEmpiricalLaw_withDensity_exp`,
  `ProbabilityTheory.poissonEmpiricalLaw_integral_gt_le`,
  `ProbabilityTheory.poissonEmpiricalLaw_measureReal_gt_le`
-/

public section

noncomputable section

open TauCeti.Probability MeasureTheory InformationTheory Filter Topology Set Function
  BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### 1. Finite-Measure Prokhorov Converse, KL Goodness, and Dense Log-Density Approximation -/

section FiniteMeasureEntropy

variable {E : Type*}

private lemma isFiniteMeasure_withDensity_of_integrable [MeasurableSpace E] (ν : FiniteMeasure E)
    {g : E → ℝ} (hg : Integrable g (ν : Measure E)) :
    IsFiniteMeasure ((ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  refine isFiniteMeasure_withDensity ((lintegral_mono fun x ↦ ?_).trans_lt hg.2).ne
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private def mkWithDensityFiniteMeasure [MeasurableSpace E] (ν : FiniteMeasure E) {g : E → ℝ}
    (hg : Integrable g (ν : Measure E)) : FiniteMeasure E :=
  ⟨(ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (g x),
    isFiniteMeasure_withDensity_of_integrable ν hg⟩

@[simp]
private lemma mkWithDensityFiniteMeasure_toMeasure [MeasurableSpace E] (ν : FiniteMeasure E)
    {g : E → ℝ} (hg : Integrable g (ν : Measure E)) :
    (mkWithDensityFiniteMeasure ν hg : Measure E) =
      (ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (g x) :=
  rfl

/-- Relative entropy identity `klDiv (ν.withDensity g) ν = ∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂ν`
for a nonnegative `ν`-integrable measurable density `g : E → ℝ`. -/
theorem klDiv_withDensity_ofReal_eq_lintegral [MeasurableSpace E] (ν : FiniteMeasure E)
    {g : E → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (ν : Measure E)) :
    klDiv ((ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (g x)) (ν : Measure E) =
      ∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂(ν : Measure E) := by
  let _ : IsFiniteMeasure ((ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_of_integrable ν hgi
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [(ν : Measure E).rnDeriv_withDensity hgm.ennreal_ofReal] with x hx
  rw [hx, ENNReal.toReal_ofReal (hg0 x)]

/-- Exponentially tilting a finite measure `ν` by `x ↦ ENNReal.ofReal (Real.exp (f x))` for a
bounded continuous function `f : E →ᵇ ℝ` yields a finite measure. -/
theorem isFiniteMeasure_withDensity_ofReal_exp [TopologicalSpace E] [MeasurableSpace E]
    (ν : FiniteMeasure E) (f : E →ᵇ ℝ) :
    IsFiniteMeasure ((ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) := by
  refine isFiniteMeasure_withDensity (?_ : _ < ∞).ne
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂(ν : Measure E)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp ‖f‖) ∂(ν : Measure E) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x)))
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

section PolishEntropy

variable [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Prokhorov's converse for `FiniteMeasure E` on Polish Borel spaces**: every subset of
`FiniteMeasure E` with compact closure is uniformly tight. -/
theorem isTightMeasureSet_of_isCompact_closure_finiteMeasure {S : Set (FiniteMeasure E)}
    (hS : IsCompact (closure S)) :
    IsTightMeasureSet {(μ : Measure E) | μ ∈ S} := by
  let _ : MetricSpace (E ⊕ Unit) := TopologicalSpace.completelyMetrizableMetric (E ⊕ Unit)
  have _ : CompleteSpace (E ⊕ Unit) :=
    TopologicalSpace.complete_completelyMetrizableMetric (E ⊕ Unit)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ μ ∈ closure S, μ.mass ≤ C := by
    obtain ⟨C, hC⟩ := (hS.image FiniteMeasure.continuous_mass).isBounded.bddAbove
    exact ⟨C, fun μ hμ ↦ hC ⟨μ, hμ, rfl⟩⟩
  let Pset : Set (ProbabilityMeasure (E ⊕ Unit)) :=
    FiniteMeasure.augmentedProbability '' closure S
  have hP_comp : IsCompact Pset := hS.image FiniteMeasure.continuous_augmentedProbability
  have hP_tight : IsTightMeasureSet
      {((P : ProbabilityMeasure (E ⊕ Unit)) : Measure (E ⊕ Unit)) | P ∈ Pset} :=
    MeasureTheory.isTightMeasureSet_of_isCompact_closure (by rwa [hP_comp.isClosed.closure_eq])
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hP_tight ⊢
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  obtain ⟨K', hK', htail⟩ := hP_tight _ (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
  have hinl_closed : Topology.IsClosedEmbedding (Sum.inl : E → E ⊕ Unit) :=
    ⟨Topology.IsEmbedding.inl, isClosed_range_inl⟩
  have hK_E : IsCompact ((Sum.inl : E → E ⊕ Unit) ⁻¹' K') := hinl_closed.isCompact_preimage hK'
  refine ⟨Sum.inl ⁻¹' K', hK_E, ?_⟩
  rintro _ ⟨μ, hμS, rfl⟩
  have hsub : Sum.inl '' (Sum.inl ⁻¹' K')ᶜ ⊆ K'ᶜ := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  rw [μ.toMeasure_apply_eq_of_augmentedProbability hK_E.isClosed.measurableSet.compl]
  calc ((1 + μ.mass : ℝ≥0) : ℝ≥0∞) *
          (μ.augmentedProbability : Measure (E ⊕ Unit)) (Sum.inl '' (Sum.inl ⁻¹' K')ᶜ)
      ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) * (μ.augmentedProbability : Measure (E ⊕ Unit)) K'ᶜ :=
        mul_le_mul (ENNReal.coe_le_coe.2 (add_le_add_right (hC μ (subset_closure hμS)) 1))
          (measure_mono hsub) bot_le bot_le
    _ ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) * (ε / ((1 + C : ℝ≥0) : ℝ≥0∞)) :=
        mul_le_mul_of_nonneg_left
          (htail _ ⟨μ.augmentedProbability, ⟨μ, subset_closure hμS, rfl⟩, rfl⟩) bot_le
    _ = ε := ENNReal.mul_div_cancel (by positivity) ENNReal.coe_ne_top

/-- **Goodness of the Kullback–Leibler divergence on `FiniteMeasure E`.** For every reference
finite measure `ν` on a Polish Borel space `E`, `ω ↦ klDiv ω ν` is weakly lower semicontinuous
and has compact finite sublevel sets `{ω : FiniteMeasure E | klDiv ω ν ≤ α}` (`α ≠ ∞`). -/
theorem isGoodRateFunction_klDiv_finiteMeasure (ν : FiniteMeasure E) :
    IsGoodRateFunction (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) where
  lowerSemicontinuous :=
    (TauCeti.lowerSemicontinuous_klDiv_finiteMeasure (α := E)).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : FiniteMeasure E ↦ ν))
  isCompact_sublevel α hα := by
    have hlsc : LowerSemicontinuous
        (fun ω : FiniteMeasure E ↦ klDiv (ω : Measure E) (ν : Measure E)) :=
      (TauCeti.lowerSemicontinuous_klDiv_finiteMeasure (α := E)).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : FiniteMeasure E ↦ ν))
    have hclosed : IsClosed {ω : FiniteMeasure E | klDiv (ω : Measure E) (ν : Measure E) ≤ α} :=
      hlsc.isClosed_preimage α
    have htight : IsTightMeasureSet
        {(ω : Measure E) | ω ∈ {ω : FiniteMeasure E | klDiv (ω : Measure E) (ν : Measure E) ≤ α}} :=
      (TauCeti.isTightMeasureSet_setOf_klDiv_le (ν := (ν : Measure E))
        isTightMeasureSet_singleton hα).subset fun _ ⟨ω, hω, hEq⟩ ↦ hEq ▸ ⟨inferInstance, hω⟩
    let C : ℝ≥0 := Real.toNNReal (α.toReal + (Real.exp 1 - 1) * (ν : Measure E).real univ)
    have hmass : ∀ ω ∈ {ω : FiniteMeasure E | klDiv (ω : Measure E) (ν : Measure E) ≤ α},
        ω.mass ≤ C := fun ω hω ↦ by
      have hbound := (ENNReal.ofReal_le_iff_le_toReal hα).1
        ((TauCeti.ofReal_mul_measureReal_sub_le_klDiv (μ := (ω : Measure E))
          (ν := (ν : Measure E)) (s := univ) 1).trans hω)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by
        have : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one); positivity)]
      have hcoe : (ω.mass : ℝ) = (ω : Measure E).real univ := by
        rw [Measure.real, ← ω.ennreal_mass, ENNReal.coe_toReal]
      linarith
    simpa only [hclosed.closure_eq] using
      TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le htight hmass

omit [PolishSpace E] in
private lemma tendsto_withDensity_finiteMeasure_of_tendsto_l1 (ν : FiniteMeasure E)
    {g : ℕ → E → ℝ} {r : E → ℝ} (hgm : ∀ n, Measurable (g n)) (hg0 : ∀ n x, 0 ≤ g n x)
    (hgi : ∀ n, Integrable (g n) (ν : Measure E)) (hrm : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (hri : Integrable r (ν : Measure E))
    (hl1 : Tendsto (fun n ↦ ∫ x, |g n x - r x| ∂(ν : Measure E)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ mkWithDensityFiniteMeasure ν (hgi n)) atTop
      (𝓝 (mkWithDensityFiniteMeasure ν hri)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  have h_eq : ∀ (q : E → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x),
      ∫ x, φ x ∂((ν : Measure E).withDensity fun x ↦ ENNReal.ofReal (q x)) =
        ∫ x, q x * φ x ∂(ν : Measure E) := fun q hqm hq0 ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [ENNReal.toReal_ofReal (hq0 x), smul_eq_mul])
  simp_rw [mkWithDensityFiniteMeasure_toMeasure, h_eq _ (hgm _) (hg0 _), h_eq r hrm hr0]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim : Tendsto (fun n ↦ ‖φ‖ * ∫ x, |g n x - r x| ∂(ν : Measure E)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl1.const_mul ‖φ‖
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hmul_int : ∀ {q : E → ℝ}, Measurable q → Integrable q (ν : Measure E) →
      Integrable (fun x ↦ q x * φ x) (ν : Measure E) := fun hqm hqi ↦
    (hqi.abs.mul_const ‖φ‖).mono' (hqm.mul φ.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x) (abs_nonneg _))
  calc |∫ x, g n x * φ x ∂(ν : Measure E) - ∫ x, r x * φ x ∂(ν : Measure E)|
      = |∫ x, (g n x - r x) * φ x ∂(ν : Measure E)| := by
        rw [← integral_sub (hmul_int (hgm n) (hgi n)) (hmul_int hrm hri)]
        exact congrArg abs (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only; ring))
    _ ≤ ∫ x, |(g n x - r x) * φ x| ∂(ν : Measure E) := abs_integral_le_integral_abs
    _ ≤ ∫ x, |g n x - r x| * ‖φ‖ ∂(ν : Measure E) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((hgi n).sub hri).abs.mul_const ‖φ‖) (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x)
              (abs_nonneg _))
    _ = ‖φ‖ * ∫ x, |g n x - r x| ∂(ν : Measure E) := by rw [integral_mul_const, mul_comm]
    _ ≤ |‖φ‖ * ∫ x, |g n x - r x| ∂(ν : Measure E) - 0| := by rw [sub_zero]; exact le_abs_self _
    _ < ε := hn

private lemma klFun_min_le_of_one_le {y M : ℝ} (hy : 0 ≤ y) (hM : 1 ≤ M) :
    klFun (min y M) ≤ klFun y := by
  rcases le_or_gt y M with hyM | hMy
  · rw [min_eq_left hyM]
  · rw [min_eq_right hMy.le]
    have hy1 : 1 < y := hM.trans_lt hMy
    set θ : ℝ := (y - M) / (y - 1)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : 0 ≤ 1 - θ := by
      rw [show 1 - θ = (M - 1) / (y - 1) by dsimp [θ]; field_simp; ring]
      exact div_nonneg (by linarith) (by linarith)
    have hconv := convexOn_klFun.2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hy) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul, klFun_one, mul_zero, zero_add] at hconv
    rw [show θ * 1 + (1 - θ) * y = M by
      have : y - 1 ≠ 0 := by linarith
      dsimp [θ]; field_simp; ring] at hconv
    exact hconv.trans (mul_le_of_le_one_left (klFun_nonneg hy) (by linarith))

private lemma abs_exp_sub_exp_le_of_le {a b M : ℝ} (hM1 : 1 ≤ M) (ha : a ≤ Real.log M)
    (hb : b ≤ Real.log M) : |Real.exp a - Real.exp b| ≤ M * |a - b| := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Iic (Real.log M)).norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
      (fun _ _ ↦ Real.differentiableAt_exp)
      (fun x hx ↦ by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact (Real.exp_le_exp.2 hx).trans_eq (Real.exp_log hMpos)) hb ha

private lemma abs_klFun_exp_sub_le {a b t M : ℝ} (hM1 : 1 ≤ M)
    (ha : a ∈ Icc (Real.log t) (Real.log M)) (hb : b ∈ Icc (Real.log t) (Real.log M)) :
    |klFun (Real.exp a) - klFun (Real.exp b)| ≤
      (M * max |Real.log t| |Real.log M|) * |a - b| := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let ψ : ℝ → ℝ := fun z ↦ Real.exp z * z + 1 - Real.exp z
  have hψ_eq : ∀ z, klFun (Real.exp z) = ψ z := fun z ↦ by simp [ψ, klFun_apply, Real.log_exp]
  rw [hψ_eq a, hψ_eq b]
  have hderiv : ∀ z, HasDerivAt ψ (Real.exp z * z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w ↦ Real.exp w * w + 1 - Real.exp w)
        ((Real.exp z * z + Real.exp z * 1) - Real.exp z) z :=
      (((Real.hasDerivAt_exp z).mul (hasDerivAt_id z)).add_const 1).sub (Real.hasDerivAt_exp z)
    convert h1 using 1; ring
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Icc (Real.log t) (Real.log M)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hderiv z).differentiableAt)
      (fun z hz ↦ by
        rw [(hderiv z).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos z)]
        have hexp : Real.exp z ≤ M := (Real.exp_le_exp.2 hz.2).trans_eq (Real.exp_log hMpos)
        have habs : |z| ≤ max |Real.log t| |Real.log M| := abs_le.2
          ⟨by linarith [neg_le_neg (le_max_left |Real.log t| |Real.log M|),
                neg_abs_le (Real.log t), hz.1],
            hz.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
        exact mul_le_mul hexp habs (abs_nonneg z) hMpos.le) hb ha

/-- **Dense approximation in weak topology and relative entropy by bounded continuous
log-densities.** For any finite measures `ν, ω : FiniteMeasure E` on a Polish Borel space `E` with
`klDiv ω ν ≠ ∞`, any weak open neighborhood `G` of `ω`, and any `δ > 0`, there exists `f : E →ᵇ ℝ`
such that `ν.withDensity (exp ∘ f)` lies in `G` and has relative entropy at most
`klDiv ω ν + ENNReal.ofReal δ`. -/
theorem exists_boundedContinuous_exp_withDensity_klDiv_lt (ν ω : FiniteMeasure E)
    (hkl : klDiv (ω : Measure E) (ν : Measure E) ≠ ∞) {G : Set (FiniteMeasure E)}
    (hG : IsOpen G) (hωG : ω ∈ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : E →ᵇ ℝ,
      (⟨(ν : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))),
        isFiniteMeasure_withDensity_ofReal_exp ν f⟩ : FiniteMeasure E) ∈ G ∧
      klDiv ((ν : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))))
        (ν : Measure E) ≤ klDiv (ω : Measure E) (ν : Measure E) + ENNReal.ofReal δ := by
  have hac : (ω : Measure E) ≪ (ν : Measure E) := (klDiv_ne_top_iff.1 hkl).1
  let r : E → ℝ := fun x ↦ ((ω : Measure E).rnDeriv (ν : Measure E) x).toReal
  have hrm : Measurable r := ((ω : Measure E).measurable_rnDeriv (ν : Measure E)).ennreal_toReal
  have hr0 : ∀ x, 0 ≤ r x := fun _ ↦ ENNReal.toReal_nonneg
  have hri : Integrable r (ν : Measure E) := Measure.integrable_toReal_rnDeriv
  have hω_eq : mkWithDensityFiniteMeasure ν hri = ω := FiniteMeasure.toMeasure_injective <| by
    rw [mkWithDensityFiniteMeasure_toMeasure]
    refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ hac)
    filter_upwards [(ω : Measure E).rnDeriv_lt_top (ν : Measure E)] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hkl_r : ∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂(ν : Measure E) =
      klDiv (ω : Measure E) (ν : Measure E) := by
    rw [← klDiv_withDensity_ofReal_eq_lintegral ν hrm hr0 hri,
      ← mkWithDensityFiniteMeasure_toMeasure ν hri, hω_eq]
  let tSeq : ℕ → ℝ := fun k ↦ ((k + 2 : ℝ))⁻¹
  let h₁ : ℕ → E → ℝ := fun k x ↦ (1 - tSeq k) * r x + tSeq k
  have ht_pos : ∀ k, 0 < tSeq k := fun k ↦ inv_pos.2 (by positivity)
  have ht_lt_one : ∀ k, tSeq k < 1 := fun k ↦ inv_lt_one_of_one_lt₀ (by linarith)
  have hh₁m : ∀ k, Measurable (h₁ k) := fun _ ↦ (hrm.const_mul _).add measurable_const
  have hh₁0 : ∀ k x, 0 ≤ h₁ k x := fun k x ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 (ht_lt_one k).le) (hr0 x)) (ht_pos k).le
  have hh₁i : ∀ k, Integrable (h₁ k) (ν : Measure E) := fun _ ↦
    (hri.const_mul _).add (integrable_const _)
  have hl1_step1 : Tendsto (fun k ↦ ∫ x, |h₁ k x - r x| ∂(ν : Measure E)) atTop (𝓝 0) := by
    have h_eq : ∀ k, (∫ x, |h₁ k x - r x| ∂(ν : Measure E)) =
        tSeq k * ∫ x, |1 - r x| ∂(ν : Measure E) := fun k ↦ by
      have hcongr : ∀ x, |h₁ k x - r x| = tSeq k * |1 - r x| := fun x ↦ by
        rw [show h₁ k x - r x = tSeq k * (1 - r x) by dsimp [h₁]; ring, abs_mul,
          abs_of_pos (ht_pos k)]
      simp_rw [hcongr, integral_const_mul]
    simp_rw [h_eq]
    have ht0 : Tendsto tSeq atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp [tSeq, Function.comp_def]; push_cast; ring
    simpa only [zero_mul] using ht0.mul_const (∫ x, |1 - r x| ∂(ν : Measure E))
  have htend1 := tendsto_withDensity_finiteMeasure_of_tendsto_l1 ν hh₁m hh₁0 hh₁i hrm hr0 hri
    hl1_step1
  rw [hω_eq] at htend1
  obtain ⟨k₀, hk₀⟩ := (htend1.eventually (hG.mem_nhds hωG)).exists
  set t : ℝ := tSeq k₀
  set ht_fn : E → ℝ := h₁ k₀
  have ht0 : 0 < t := ht_pos k₀
  have ht1 : t < 1 := ht_lt_one k₀
  have hht_ge : ∀ x, t ≤ ht_fn x := fun x ↦
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 ht1.le) (hr0 x))
  have hkl_ht : ∀ x, klFun (ht_fn x) ≤ klFun (r x) := fun x ↦ by
    have hconv := convexOn_klFun.2 (mem_Ici.2 (hr0 x)) (mem_Ici.2 zero_le_one)
      (sub_nonneg.2 ht1.le) ht0.le (by ring)
    rw [show (1 - t) • r x + t • (1 : ℝ) = ht_fn x by simp [ht_fn, h₁, t, smul_eq_mul]] at hconv
    simp only [smul_eq_mul, klFun_one, mul_zero, add_zero] at hconv
    exact hconv.trans (mul_le_of_le_one_left (klFun_nonneg (hr0 x)) (by linarith))
  let h₂ : ℕ → E → ℝ := fun m x ↦ min (ht_fn x) (m + 1 : ℝ)
  have hh₂m : ∀ m, Measurable (h₂ m) := fun _ ↦ (hh₁m k₀).min measurable_const
  have hh₂0 : ∀ m x, 0 ≤ h₂ m x := fun _ x ↦ le_min (hh₁0 k₀ x) (by positivity)
  have hh₂i : ∀ m, Integrable (h₂ m) (ν : Measure E) := fun m ↦
    (integrable_const (m + 1 : ℝ)).mono' (hh₂m m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh₂0 m x)]; exact min_le_right _ _)
  have hl1_step2 : Tendsto (fun m ↦ ∫ x, |h₂ m x - ht_fn x| ∂(ν : Measure E)) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (F := fun m x ↦ |h₂ m x - ht_fn x|)
        (f := fun _ ↦ 0) ht_fn
        (fun m ↦ (continuous_abs.measurable.comp ((hh₂m m).sub (hh₁m k₀))).aestronglyMeasurable)
        (hh₁i k₀)
        (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          dsimp only [h₂]; rw [Real.norm_eq_abs, abs_abs]
          rcases le_or_gt (ht_fn x) (m + 1 : ℝ) with hle | hgt
          · rw [min_eq_left hle, sub_self, abs_zero]; exact hh₁0 k₀ x
          · rw [min_eq_right hgt.le, abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith [(by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))])
        (Filter.Eventually.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge (ht_fn x)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with m hm
          have hNm : (N : ℝ) ≤ (m + 1 : ℝ) := mod_cast Nat.le_succ_of_le hm
          dsimp only [h₂]; rw [min_eq_left (hN.trans hNm), sub_self, abs_zero])
  have htend2 := tendsto_withDensity_finiteMeasure_of_tendsto_l1 ν hh₂m hh₂0 hh₂i
    (hh₁m k₀) (hh₁0 k₀) (hh₁i k₀) hl1_step2
  obtain ⟨m₀, hm₀⟩ := (htend2.eventually (hG.mem_nhds hk₀)).exists
  set M : ℝ := (m₀ + 1 : ℝ)
  set hM_fn : E → ℝ := h₂ m₀
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hhM_bounds : ∀ x, t ≤ hM_fn x ∧ hM_fn x ≤ M := fun x ↦
    ⟨le_min (hht_ge x) (ht1.le.trans hM1), min_le_right _ _⟩
  have hkl_hM : ∫⁻ x, ENNReal.ofReal (klFun (hM_fn x)) ∂(ν : Measure E) ≤
      klDiv (ω : Measure E) (ν : Measure E) := by
    rw [← hkl_r]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      ((klFun_min_le_of_one_le (hh₁0 k₀ x) hM1).trans (hkl_ht x))
  let u : E → ℝ := fun x ↦ Real.log (hM_fn x)
  have hum : Measurable u := (hh₂m m₀).log
  have hu_mem : ∀ x, u x ∈ Icc (Real.log t) (Real.log M) := fun x ↦
    ⟨Real.log_le_log ht0 (hhM_bounds x).1,
      Real.log_le_log (ht0.trans_le (hhM_bounds x).1) (hhM_bounds x).2⟩
  let B : ℝ := max |Real.log t| |Real.log M|
  have hu_bdd : ∀ x, |u x| ≤ B := fun x ↦ abs_le.2
    ⟨by linarith [neg_abs_le (Real.log t), le_max_left |Real.log t| |Real.log M|, (hu_mem x).1],
      (hu_mem x).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hui : Integrable u (ν : Measure E) := (integrable_const B).mono' hum.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hu_bdd x)
  have hex_bcf : ∀ n : ℕ, ∃ f : E →ᵇ ℝ, (∀ x, f x ∈ Icc (Real.log t) (Real.log M)) ∧
      (∫ x, |f x - u x| ∂(ν : Measure E)) ≤ ((n + 1 : ℝ))⁻¹ := fun n ↦ by
    obtain ⟨g, hg_int, hg_i⟩ := hui.exists_boundedContinuous_integral_sub_le
      (show (0 : ℝ) < ((n + 1 : ℝ))⁻¹ from inv_pos.2 (by positivity))
    let f : E →ᵇ ℝ := (g ⊓ BoundedContinuousFunction.const E (Real.log M)) ⊔
      BoundedContinuousFunction.const E (Real.log t)
    have hf_mem : ∀ x, f x ∈ Icc (Real.log t) (Real.log M) := fun x ↦
      ⟨le_max_right _ _, max_le (min_le_right _ _) (Real.log_le_log ht0 (ht1.le.trans hM1))⟩
    have hf_clamp : ∀ x, |f x - u x| ≤ ‖u x - g x‖ := fun x ↦ by
      change |max (min (g x) (Real.log M)) (Real.log t) - u x| ≤ _
      rw [Real.norm_eq_abs, abs_sub_comm (u x) (g x), abs_sub_le_iff]
      have hu1 := (hu_mem x).1; have hu2 := (hu_mem x).2
      have hle_abs := le_abs_self (g x - u x); have hneg_abs := neg_abs_le (g x - u x)
      exact ⟨sub_le_iff_le_add.2 (max_le ((min_le_left _ _).trans (by linarith)) (by linarith)),
        sub_le_comm.1 (le_max_of_le_left (le_min (by linarith) (by linarith)))⟩
    exact ⟨f, hf_mem, (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hui.sub hg_i).norm (Filter.Eventually.of_forall hf_clamp)).trans hg_int⟩
  choose fSeq hf_mem hf_l1 using hex_bcf
  have hexp_u : ∀ x, Real.exp (u x) = hM_fn x := fun x ↦
    Real.exp_log (ht0.trans_le (hhM_bounds x).1)
  have hl1_u : Tendsto (fun n ↦ ∫ x, |fSeq n x - u x| ∂(ν : Measure E)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hf_l1
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.congr fun _ ↦ one_div _)
  have hfSeq_int : ∀ n, Integrable (fSeq n) (ν : Measure E) := fun n ↦ (fSeq n).integrable _
  have hl1_exp : Tendsto (fun n ↦ ∫ x, |Real.exp (fSeq n x) - hM_fn x| ∂(ν : Measure E))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hl1_u.const_mul M)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (((hfSeq_int n).sub hui).abs.const_mul M) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← hexp_u x]; exact abs_exp_sub_exp_le_of_le hM1 (hf_mem n x).2 (hu_mem x).2
  have hexp_int : ∀ n, Integrable (fun x ↦ Real.exp (fSeq n x)) (ν : Measure E) := fun n ↦
    (integrable_const (Real.exp ‖fSeq n‖)).mono'
      (fSeq n).continuous.measurable.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans
          (Real.norm_eq_abs _ ▸ (fSeq n).norm_coe_le_norm x)))
  have htend3 := tendsto_withDensity_finiteMeasure_of_tendsto_l1 ν
    (fun n ↦ (fSeq n).continuous.measurable.exp) (fun _ _ ↦ (Real.exp_pos _).le)
    hexp_int (hh₂m m₀) (hh₂0 m₀) (hh₂i m₀) hl1_exp
  have hkl_int_hM : Integrable (fun x ↦ klFun (hM_fn x)) (ν : Measure E) := by
    refine (integrable_const (M * B + 1 + M)).mono'
      (measurable_klFun.comp (hh₂m m₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg (hh₂0 m₀ x))]
    change klFun (hM_fn x) ≤ M * B + 1 + M
    rw [← hexp_u x, klFun_apply, Real.log_exp]
    have hexp_le : Real.exp (u x) ≤ M := (hexp_u x).trans_le (hhM_bounds x).2
    have hmul_le : Real.exp (u x) * u x ≤ M * B := (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (by rw [abs_of_pos (Real.exp_pos _)]; exact hexp_le) (hu_bdd x)
        (abs_nonneg _) (zero_le_one.trans hM1)))
    linarith [Real.exp_pos (u x)]
  have hkl_int_f : ∀ n, Integrable (fun x ↦ klFun (Real.exp (fSeq n x))) (ν : Measure E) :=
    fun n ↦ (integrable_const (Real.exp ‖fSeq n‖ * ‖fSeq n‖ + 1)).mono'
      (measurable_klFun.comp (fSeq n).continuous.measurable.exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg (Real.exp_pos _).le), klFun_apply,
          Real.log_exp]
        have h1 : Real.exp (fSeq n x) ≤ Real.exp ‖fSeq n‖ := Real.exp_le_exp.2
          ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ (fSeq n).norm_coe_le_norm x))
        have h2 : fSeq n x ≤ ‖fSeq n‖ :=
          (le_abs_self _).trans (Real.norm_eq_abs _ ▸ (fSeq n).norm_coe_le_norm x)
        have hmul : Real.exp (fSeq n x) * fSeq n x ≤ Real.exp ‖fSeq n‖ * ‖fSeq n‖ := by
          rcases le_or_gt 0 (fSeq n x) with hfx | hfx
          · exact mul_le_mul h1 h2 hfx (Real.exp_pos _).le
          · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hfx.le).trans
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        linarith [Real.exp_pos (fSeq n x)])
  have htend_kl : Tendsto (fun n ↦ |(∫ x, klFun (Real.exp (fSeq n x)) ∂(ν : Measure E)) -
      ∫ x, klFun (hM_fn x) ∂(ν : Measure E)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hl1_u.const_mul (M * B))
    rw [← integral_sub (hkl_int_f n) hkl_int_hM]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (((hfSeq_int n).sub hui).abs.const_mul (M * B)) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← hexp_u x]; exact abs_klFun_exp_sub_le hM1 (hf_mem n x) (hu_mem x)
  obtain ⟨n₀, hnG, hnkl⟩ :=
    ((htend3.eventually (hG.mem_nhds hm₀)).and ((Metric.tendsto_nhds.1 htend_kl) δ hδ)).exists
  have hmk_eq : (⟨(ν : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (fSeq n₀ x))),
      isFiniteMeasure_withDensity_ofReal_exp ν (fSeq n₀)⟩ : FiniteMeasure E) =
      mkWithDensityFiniteMeasure ν (hexp_int n₀) := FiniteMeasure.toMeasure_injective rfl
  refine ⟨fSeq n₀, hmk_eq.symm ▸ hnG, ?_⟩
  rw [klDiv_withDensity_ofReal_eq_lintegral ν (fSeq n₀).continuous.measurable.exp
    (fun _ ↦ (Real.exp_pos _).le) (hexp_int n₀),
    ← ofReal_integral_eq_lintegral_ofReal (hkl_int_f n₀)
      (Filter.Eventually.of_forall fun _ ↦ klFun_nonneg (Real.exp_pos _).le)]
  rw [Real.dist_eq, sub_zero, abs_abs] at hnkl
  calc ENNReal.ofReal (∫ x, klFun (Real.exp (fSeq n₀ x)) ∂(ν : Measure E))
      ≤ ENNReal.ofReal ((∫ x, klFun (hM_fn x) ∂(ν : Measure E)) + δ) :=
        ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hnkl.le).2])
    _ ≤ ENNReal.ofReal (∫ x, klFun (hM_fn x) ∂(ν : Measure E)) + ENNReal.ofReal δ :=
        ENNReal.ofReal_add_le
    _ = (∫⁻ x, ENNReal.ofReal (klFun (hM_fn x)) ∂(ν : Measure E)) + ENNReal.ofReal δ := by
        rw [ofReal_integral_eq_lintegral_ofReal hkl_int_hM
          (Filter.Eventually.of_forall fun _ ↦ klFun_nonneg (hh₂0 m₀ _))]
    _ ≤ klDiv (ω : Measure E) (ν : Measure E) + ENNReal.ofReal δ := by gcongr

end PolishEntropy

end FiniteMeasureEntropy

/-! ### 2. Scaled Poisson Empirical Measure Law, MGF, and Exponential Tilting -/

section PoissonEmpiricalLaw

variable {E : Type*} [MeasurableSpace E]

private lemma toMeasure_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → FiniteMeasure E) :
    ((∑ i ∈ s, μ i : FiniteMeasure E) : Measure E) = ∑ i ∈ s, (μ i : Measure E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FiniteMeasure.toMeasure_add, ih, Finset.sum_insert ha]

private lemma measure_finset_sum_apply {ι : Type*} (I : Finset ι) (μ : ι → Measure E) (s : Set E) :
    (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Scaled empirical `FiniteMeasure E` formed from the first `k` coordinates of `z : ℕ → E`
with per-point weight `s : ℝ≥0`. -/
def empiricalFiniteMeasureOfTuple (s : ℝ≥0) (k : ℕ) (z : ℕ → E) : FiniteMeasure E :=
  s • ∑ i ∈ Finset.range k, (Measure.dirac (z i)).toProbabilityMeasure.toFiniteMeasure

/-- Definitional unfolding of `empiricalFiniteMeasureOfTuple`. -/
theorem empiricalFiniteMeasureOfTuple_def (s : ℝ≥0) (k : ℕ) (z : ℕ → E) :
    empiricalFiniteMeasureOfTuple s k z =
      s • ∑ i ∈ Finset.range k, (Measure.dirac (z i)).toProbabilityMeasure.toFiniteMeasure := by
  rw [empiricalFiniteMeasureOfTuple]

@[simp]
theorem empiricalFiniteMeasureOfTuple_toMeasure (s : ℝ≥0) (k : ℕ) (z : ℕ → E) :
    (empiricalFiniteMeasureOfTuple s k z : Measure E) =
      (s : ℝ≥0∞) • ∑ i ∈ Finset.range k, Measure.dirac (z i) := by
  rw [empiricalFiniteMeasureOfTuple, FiniteMeasure.toMeasure_smul, toMeasure_finset_sum]
  ext A _
  rw [smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  simp

@[simp]
theorem empiricalFiniteMeasureOfTuple_zero_left (k : ℕ) (z : ℕ → E) :
    empiricalFiniteMeasureOfTuple 0 k z = 0 := by
  rw [empiricalFiniteMeasureOfTuple, zero_smul]

@[simp]
theorem empiricalFiniteMeasureOfTuple_zero_mid (s : ℝ≥0) (z : ℕ → E) :
    empiricalFiniteMeasureOfTuple s 0 z = 0 := by
  rw [empiricalFiniteMeasureOfTuple, Finset.range_zero, Finset.sum_empty, smul_zero]

@[simp]
theorem empiricalFiniteMeasureOfTuple_mass (s : ℝ≥0) (k : ℕ) (z : ℕ → E) :
    (empiricalFiniteMeasureOfTuple s k z).mass = s * k := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, empiricalFiniteMeasureOfTuple_toMeasure, smul_apply,
    measure_finset_sum_apply, Finset.sum_congr rfl fun i _ ↦ by
      rw [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENNReal.coe_mul,
    ENNReal.coe_natCast, smul_eq_mul]

/-- Joint measurability of `(k, z) ↦ empiricalFiniteMeasureOfTuple s k z`. -/
theorem measurable_empiricalFiniteMeasureOfTuple (s : ℝ≥0) :
    Measurable (fun p : ℕ × (ℕ → E) ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) := by
  refine measurable_from_prod_countable_right fun k ↦ ?_
  dsimp only
  refine (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_).subtype_mk
  simp_rw [toMeasure_finset_sum, smul_apply, measure_finset_sum_apply, ENNReal.smul_def,
    smul_eq_mul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.coe_toProbabilityMeasure]
  exact (Finset.measurable_sum _ fun i _ ↦
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))
      |>.const_mul (s : ℝ≥0∞)

private lemma integral_finset_sum_dirac {ι : Type*} (I : Finset ι) (z : ι → E) {g : E → ℝ}
    (hg : Measurable g) :
    Integrable g (∑ i ∈ I, Measure.dirac (z i)) ∧
      ∫ x, g x ∂(∑ i ∈ I, Measure.dirac (z i)) = ∑ i ∈ I, g (z i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hd : Integrable g (Measure.dirac (z a)) :=
      ⟨hg.aestronglyMeasurable, by
        rw [hasFiniteIntegral_def, lintegral_dirac' _ hg.eNorm]
        exact eNorm_lt_top⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hd.add_measure ih.1, by
      rw [integral_add_measure hd ih.1, integral_dirac' g (z a) hg.stronglyMeasurable, ih.2]⟩

private lemma integral_empiricalFiniteMeasureOfTuple (s : ℝ≥0) (k : ℕ) (z : ℕ → E)
    {g : E → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(empiricalFiniteMeasureOfTuple s k z : Measure E) =
      (s : ℝ) * ∑ i ∈ Finset.range k, g (z i) := by
  rw [empiricalFiniteMeasureOfTuple_toMeasure, integral_smul_measure, ENNReal.coe_toReal,
    smul_eq_mul, (integral_finset_sum_dirac (Finset.range k) z hg).2]

private lemma measurable_integral_of_bdd {g : E → ℝ} (hgm : Measurable g) {C : ℝ}
    (hgC : ∀ x, |g x| ≤ C) :
    Measurable (fun ω : FiniteMeasure E ↦ ∫ x, g x ∂(ω : Measure E)) := by
  have hshift_nn : ∀ x, 0 ≤ g x + |C| := fun x ↦ by
    linarith [neg_abs_le (g x), hgC x, le_abs_self C]
  have h_eq : ∀ ω : FiniteMeasure E, ∫ x, g x ∂(ω : Measure E) =
      (∫⁻ x, ENNReal.ofReal (g x + |C|) ∂(ω : Measure E)).toReal - |C| * (ω.mass : ℝ) := fun ω ↦ by
    have hint_g : Integrable g (ω : Measure E) :=
      (integrable_const |C|).mono' hgm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦
          (Real.norm_eq_abs _).trans_le ((hgC x).trans (le_abs_self C)))
    have hint_sh : Integrable (fun x ↦ g x + |C|) (ω : Measure E) :=
      hint_g.add (integrable_const |C|)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sh (Filter.Eventually.of_forall hshift_nn),
      ENNReal.toReal_ofReal (integral_nonneg hshift_nn),
      integral_add hint_g (integrable_const |C|), integral_const, smul_eq_mul,
      Measure.real, ← ω.ennreal_mass, ENNReal.coe_toReal]
    ring
  simp_rw [h_eq]
  have hm1 : Measurable (fun ω : FiniteMeasure E ↦
      (∫⁻ x, ENNReal.ofReal (g x + |C|) ∂(ω : Measure E)).toReal) :=
    ((Measure.measurable_lintegral (hgm.add_const |C|).ennreal_ofReal).comp
      measurable_subtype_coe).ennreal_toReal
  have hm2 : Measurable (fun ω : FiniteMeasure E ↦ |C| * (ω.mass : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp
      (((Measure.measurable_coe MeasurableSet.univ).comp
        measurable_subtype_coe).ennreal_toNNReal)).const_mul |C|
  exact hm1.sub hm2

/-- Product sampling law `(poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))` on
`ℕ × (ℕ → E)` generating a Poisson count and an independent location sequence. -/
def poissonTupleSampleLaw (r : ℝ≥0) (Q : Measure E) : Measure (ℕ × (ℕ → E)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)

/-- Definitional unfolding of `poissonTupleSampleLaw`. -/
theorem poissonTupleSampleLaw_def (r : ℝ≥0) (Q : Measure E) :
    poissonTupleSampleLaw r Q = (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  rw [poissonTupleSampleLaw]

instance instIsProbabilityMeasurePoissonTupleSampleLaw (r : ℝ≥0) (Q : Measure E)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (poissonTupleSampleLaw r Q) := by
  rw [poissonTupleSampleLaw]
  infer_instance

private lemma isProbabilityMeasure_inv_mass_smul {Λ : FiniteMeasure E} (hΛ : Λ ≠ 0) :
    IsProbabilityMeasure (Λ.mass⁻¹ • (Λ : Measure E)) := by
  refine ⟨?_⟩
  have hm : Λ.mass ≠ 0 := Λ.mass_ne_zero_iff.2 hΛ
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ← Λ.ennreal_mass, ← ENNReal.coe_mul,
    inv_mul_cancel₀ hm, ENNReal.coe_one]

/-- Law on `FiniteMeasure E` of the `s`-scaled Poisson empirical measure with finite intensity
measure `Λ : FiniteMeasure E`. -/
def poissonEmpiricalLaw (s : ℝ≥0) (Λ : FiniteMeasure E) : Measure (FiniteMeasure E) := by
  classical
  exact if Λ = 0 then Measure.dirac 0
    else (poissonTupleSampleLaw Λ.mass (Λ.mass⁻¹ • (Λ : Measure E))).map
      (fun p ↦ empiricalFiniteMeasureOfTuple s p.1 p.2)

/-- Definitional unfolding of `poissonEmpiricalLaw` with an explicit decidability instance. -/
theorem poissonEmpiricalLaw_def (s : ℝ≥0) (Λ : FiniteMeasure E) [Decidable (Λ = 0)] :
    poissonEmpiricalLaw s Λ =
      if Λ = 0 then Measure.dirac 0
      else (poissonTupleSampleLaw Λ.mass (Λ.mass⁻¹ • (Λ : Measure E))).map
        (fun p ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) := by
  rw [poissonEmpiricalLaw]
  congr

/-- Sampling representation of `poissonEmpiricalLaw s Λ` for nonzero intensity `Λ ≠ 0`. -/
theorem poissonEmpiricalLaw_of_ne_zero (s : ℝ≥0) {Λ : FiniteMeasure E} (hΛ : Λ ≠ 0) :
    poissonEmpiricalLaw s Λ =
      (poissonTupleSampleLaw Λ.mass (Λ.mass⁻¹ • (Λ : Measure E))).map
        (fun p ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) := by
  classical
  rw [poissonEmpiricalLaw_def, ite_eq_right_iff.2 fun h ↦ absurd h hΛ]

instance instIsProbabilityMeasurePoissonEmpiricalLaw (s : ℝ≥0) (Λ : FiniteMeasure E) :
    IsProbabilityMeasure (poissonEmpiricalLaw s Λ) := by
  classical
  rw [poissonEmpiricalLaw_def]
  split_ifs with hΛ
  · infer_instance
  · let _ : IsProbabilityMeasure (Λ.mass⁻¹ • (Λ : Measure E)) :=
      isProbabilityMeasure_inv_mass_smul hΛ
    refine ⟨?_⟩
    rw [Measure.map_apply (measurable_empiricalFiniteMeasureOfTuple s) MeasurableSet.univ,
      preimage_univ, measure_univ]

@[simp]
theorem poissonEmpiricalLaw_zero_right (s : ℝ≥0) :
    poissonEmpiricalLaw s (0 : FiniteMeasure E) = Measure.dirac 0 := by
  classical
  rw [poissonEmpiricalLaw_def, ite_eq_left_iff.2 fun h ↦ absurd rfl h]

@[simp]
theorem poissonEmpiricalLaw_zero_left (Λ : FiniteMeasure E) :
    poissonEmpiricalLaw 0 Λ = Measure.dirac 0 := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · exact poissonEmpiricalLaw_zero_right 0
  · let _ : IsProbabilityMeasure (Λ.mass⁻¹ • (Λ : Measure E)) :=
      isProbabilityMeasure_inv_mass_smul hΛ
    rw [poissonEmpiricalLaw_of_ne_zero 0 hΛ]
    simp_rw [empiricalFiniteMeasureOfTuple_zero_left]
    rw [Measure.map_const, measure_univ, one_smul]

/-- For `Λ = r • Q.toProbabilityMeasure.toFiniteMeasure` with `[IsProbabilityMeasure Q]`,
`poissonEmpiricalLaw s Λ` coincides unconditionally with the pushforward of
`poissonTupleSampleLaw r Q`. -/
theorem poissonEmpiricalLaw_eq_map_poissonTupleSampleLaw (s r : ℝ≥0) (Q : Measure E)
    [IsProbabilityMeasure Q] :
    poissonEmpiricalLaw s (r • Q.toProbabilityMeasure.toFiniteMeasure) =
      (poissonTupleSampleLaw r Q).map (fun p ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) := by
  classical
  set Λ : FiniteMeasure E := r • Q.toProbabilityMeasure.toFiniteMeasure
  have hΛ_coe : (Λ : Measure E) = r • Q := by
    simp [Λ, FiniteMeasure.toMeasure_smul]
  have hmass : Λ.mass = r := by
    apply ENNReal.coe_injective
    rw [Λ.ennreal_mass, hΛ_coe, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rcases eq_or_ne r 0 with rfl | hr
  · have hΛ0 : Λ = 0 := by simp [Λ]
    rw [hΛ0, poissonEmpiricalLaw_zero_right]
    ext A hA
    rw [Measure.map_apply (measurable_empiricalFiniteMeasureOfTuple s) hA,
      poissonTupleSampleLaw_def, poissonMeasure_zero,
      Measure.prod_apply (hA.preimage (measurable_empiricalFiniteMeasureOfTuple s)),
      lintegral_dirac]
    have hpre : Prod.mk 0 ⁻¹'
        ((fun p : ℕ × (ℕ → E) ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) ⁻¹' A) =
        if (0 : FiniteMeasure E) ∈ A then univ else ∅ := by
      ext z; simp
    rw [hpre]
    split_ifs with h0 <;> simp [Measure.dirac_apply' _ hA, h0]
  · have hΛ : Λ ≠ 0 := fun h ↦ hr (by simpa [h] using hmass.symm)
    rw [poissonEmpiricalLaw_of_ne_zero s hΛ, hmass]
    have hQ : r⁻¹ • (Λ : Measure E) = Q := by
      rw [hΛ_coe, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [hQ]

/-- Pushing `poissonEmpiricalLaw s Λ` forward to `Measure E` agrees with scaling
`Λ.finitePoissonLawOf` by `s`. -/
theorem map_toMeasure_poissonEmpiricalLaw (s : ℝ≥0) (Λ : FiniteMeasure E) :
    (poissonEmpiricalLaw s Λ).map (fun ω : FiniteMeasure E ↦ (ω : Measure E)) =
      (Λ : Measure E).finitePoissonLawOf.map (fun ξ ↦ (s : ℝ≥0∞) • ξ) := by
  have hm_val : Measurable (fun ω : FiniteMeasure E ↦ (ω : Measure E)) := measurable_subtype_coe
  have hm_smul : Measurable (fun ξ : Measure E ↦ (s : ℝ≥0∞) • ξ) :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦
      (Measure.measurable_coe hA).const_mul (s : ℝ≥0∞)
  rcases eq_or_ne Λ 0 with hΛ | hΛ
  · rw [hΛ, poissonEmpiricalLaw_zero_right, Measure.map_dirac' hm_val,
      FiniteMeasure.toMeasure_zero, Measure.finitePoissonLawOf_zero, Measure.map_dirac' hm_smul,
      smul_zero]
  · set Q : Measure E := Λ.mass⁻¹ • (Λ : Measure E)
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_inv_mass_smul hΛ
    rw [poissonEmpiricalLaw_of_ne_zero s hΛ,
      Measure.map_map hm_val (measurable_empiricalFiniteMeasureOfTuple s),
      Measure.finitePoissonLawOf_def]
    have hmass_eq : ((Λ : Measure E) univ).toNNReal = Λ.mass := rfl
    have hQ_eq : ((Λ : Measure E) univ)⁻¹ • (Λ : Measure E) = Q := by
      rw [← Λ.ennreal_mass, ← ENNReal.coe_inv (Λ.mass_ne_zero_iff.2 hΛ)]
      rfl
    have hm_sum : Measurable (fun p : ℕ × (ℕ → E) ↦
        ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) :=
      measurable_from_prod_countable_right fun n ↦ by
        dsimp only
        exact Finset.measurable_sum _ fun i _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply i)
    rw [hmass_eq, hQ_eq, finitePoissonLaw_eq_map_prod_infinitePi,
      Measure.map_map hm_smul hm_sum, poissonTupleSampleLaw_def]
    congr 1
    funext p
    exact empiricalFiniteMeasureOfTuple_toMeasure s p.1 p.2

private lemma lintegral_ofReal_exp_poissonEmpiricalLaw_of_bdd (s : ℝ≥0) (Λ : FiniteMeasure E)
    {g : E → ℝ} (hgm : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, g x ∂(ω : Measure E))) ∂poissonEmpiricalLaw s Λ =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp ((s : ℝ) * g x) - 1) ∂(Λ : Measure E))) := by
  classical
  have hm_int : Measurable (fun ω : FiniteMeasure E ↦ ∫ x, g x ∂(ω : Measure E)) :=
    measurable_integral_of_bdd hgm hgC
  have hm_exp : Measurable (fun ω : FiniteMeasure E ↦
      ENNReal.ofReal (Real.exp (∫ x, g x ∂(ω : Measure E)))) :=
    hm_int.exp.ennreal_ofReal
  rcases eq_or_ne Λ 0 with hΛ | hΛ
  · rw [hΛ, poissonEmpiricalLaw_zero_right, lintegral_dirac' _ hm_exp]
    simp
  · set r : ℝ≥0 := Λ.mass
    have hr : r ≠ 0 := Λ.mass_ne_zero_iff.2 hΛ
    set Q : Measure E := r⁻¹ • (Λ : Measure E)
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_inv_mass_smul hΛ
    let F : ℕ × (ℕ → E) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (∫ x, g x ∂(empiricalFiniteMeasureOfTuple s p.1 p.2 : Measure E)))
    have hFm : Measurable F := hm_exp.comp (measurable_empiricalFiniteMeasureOfTuple s)
    rw [poissonEmpiricalLaw_def, ite_eq_right_iff.2 fun h ↦ absurd h hΛ,
      lintegral_map hm_exp (measurable_empiricalFiniteMeasureOfTuple s),
      poissonTupleSampleLaw_def, show Λ.mass = r from rfl, show r⁻¹ • (Λ : Measure E) = Q from rfl,
      lintegral_prod F hFm.aemeasurable]
    let h : E → ℝ := fun x ↦ (s : ℝ) * g x
    have hhm : Measurable h := hgm.const_mul (s : ℝ)
    have hexp_int_Q : Integrable (fun x ↦ Real.exp (h x)) Q :=
      (integrable_const (Real.exp ((s : ℝ) * |C|))).mono' hhm.exp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 (by
            dsimp [h]
            calc (s : ℝ) * g x ≤ (s : ℝ) * |g x| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) s.2
              _ ≤ (s : ℝ) * |C| :=
                  mul_le_mul_of_nonneg_left ((hgC x).trans (le_abs_self C)) s.2))
    set Z : ℝ := ∫ x, Real.exp (h x) ∂Q
    have hZ_nn : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hZ_enn : ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) ∂Q = ENNReal.ofReal Z :=
      (ofReal_integral_eq_lintegral_ofReal hexp_int_Q
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    have hinner : ∀ k : ℕ,
        (∫⁻ z, F (k, z) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) = ENNReal.ofReal (Z ^ k) := fun k ↦ by
      have hcongr : ∀ z : ℕ → E,
          F (k, z) = ∏ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (h (z i))) := fun z ↦ by
        dsimp only [F]
        rw [integral_empiricalFiniteMeasureOfTuple s k z hgm, Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      simp_rw [hcongr]
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k) _
        (iIndepFun_infinitePi fun _ ↦ hhm.exp.ennreal_ofReal)
        (fun i ↦ hhm.exp.ennreal_ofReal.comp (measurable_pi_apply i))]
      have heval : ∀ i : ℕ,
          (∫⁻ z, ENNReal.ofReal (Real.exp (h (z i))) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
            ENNReal.ofReal Z := fun i ↦ by
        rw [← hZ_enn]
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).lintegral_comp
          hhm.exp.ennreal_ofReal
      simp_rw [heval]
      rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow hZ_nn]
    simp_rw [hinner]
    rw [lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg hZ_nn k) r
      (hasSum_pow_poissonMeasure r Z)]
    congr 2
    have hΛ_eq : (Λ : Measure E) = (r : ℝ≥0∞) • Q := by
      change (Λ : Measure E) = r • (r⁻¹ • (Λ : Measure E))
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [hΛ_eq, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      integral_sub hexp_int_Q (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    dsimp [Z, h]
    ring

section OpensMeasurableMGF

variable [TopologicalSpace E] [OpensMeasurableSpace E]

/-- Lower-integral exponential moment identity for `poissonEmpiricalLaw s Λ` tested against a
bounded continuous observable `f : E →ᵇ ℝ`. -/
theorem lintegral_ofReal_exp_poissonEmpiricalLaw (s : ℝ≥0) (Λ : FiniteMeasure E) (c : ℝ)
    (f : E →ᵇ ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∫ x, f x ∂(ω : Measure E))) ∂poissonEmpiricalLaw s Λ =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (c * (s : ℝ) * f x) - 1) ∂(Λ : Measure E))) := by
  have hcongr : ∀ ω : FiniteMeasure E,
      c * ∫ x, f x ∂(ω : Measure E) = ∫ x, (c * f x) ∂(ω : Measure E) := fun ω ↦
    (integral_const_mul c _).symm
  simp_rw [hcongr]
  have hmul_assoc : ∀ x : E, (s : ℝ) * (c * f x) = c * (s : ℝ) * f x := fun _ ↦ by ring
  simpa only [hmul_assoc] using lintegral_ofReal_exp_poissonEmpiricalLaw_of_bdd s Λ
    (f.continuous.measurable.const_mul c) (C := |c| * ‖f‖) fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x) (abs_nonneg c)

/-- **Exact real moment-generating functional of `poissonEmpiricalLaw s Λ`.** -/
theorem integral_exp_poissonEmpiricalLaw (s : ℝ≥0) (Λ : FiniteMeasure E) (c : ℝ) (f : E →ᵇ ℝ) :
    ∫ ω, Real.exp (c * ∫ x, f x ∂(ω : Measure E)) ∂poissonEmpiricalLaw s Λ =
      Real.exp (∫ x, (Real.exp (c * (s : ℝ) * f x) - 1) ∂(Λ : Measure E)) := by
  have hm_int : Measurable (fun ω : FiniteMeasure E ↦ c * ∫ x, f x ∂(ω : Measure E)) :=
    (measurable_integral_of_bdd f.continuous.measurable (C := ‖f‖) fun x ↦
      Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x).const_mul c
  have hlin := lintegral_ofReal_exp_poissonEmpiricalLaw s Λ c f
  have hint : Integrable (fun ω : FiniteMeasure E ↦ Real.exp (c * ∫ x, f x ∂(ω : Measure E)))
      (poissonEmpiricalLaw s Λ) := by
    refine ⟨hm_int.exp.aestronglyMeasurable, ?_⟩
    have h_enorm : ∀ ω : FiniteMeasure E,
        ‖Real.exp (c * ∫ x, f x ∂(ω : Measure E))‖ₑ =
          ENNReal.ofReal (Real.exp (c * ∫ x, f x ∂(ω : Measure E))) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    simp_rw [hasFiniteIntegral_def, h_enorm, hlin]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hlin

/-- Specialization of `integral_exp_poissonEmpiricalLaw` at `c = (s : ℝ)⁻¹` (`0 < s`). -/
theorem integral_exp_inv_mul_poissonEmpiricalLaw {s : ℝ≥0} (hs : 0 < s) (Λ : FiniteMeasure E)
    (f : E →ᵇ ℝ) :
    ∫ ω, Real.exp ((s : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E)) ∂poissonEmpiricalLaw s Λ =
      Real.exp (∫ x, (Real.exp (f x) - 1) ∂(Λ : Measure E)) := by
  rw [integral_exp_poissonEmpiricalLaw]
  have hs0 : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs.ne'
  congr 1; apply integral_congr_ae; refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only; rw [inv_mul_cancel₀ hs0, one_mul]

/-- **Exponential tilting (Esscher / Girsanov) identity for `poissonEmpiricalLaw`.**
Tilting the intensity `Λ` by `exp ∘ f` (`f : E →ᵇ ℝ`) tilts `poissonEmpiricalLaw s Λ` (`0 < s`)
by the Radon–Nikodym density `ω ↦ exp (s⁻¹ * ∫ f dω - ∫ (exp f - 1) dΛ)`. -/
theorem poissonEmpiricalLaw_withDensity_exp {s : ℝ≥0} (hs : 0 < s) (Λ : FiniteMeasure E)
    (f : E →ᵇ ℝ) :
    poissonEmpiricalLaw s ⟨(Λ : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))),
        isFiniteMeasure_withDensity_ofReal_exp Λ f⟩ =
      (poissonEmpiricalLaw s Λ).withDensity (fun ω ↦
        ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
          ∫ x, (Real.exp (f x) - 1) ∂(Λ : Measure E)))) := by
  classical
  set Λf : FiniteMeasure E :=
    ⟨(Λ : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))),
      isFiniteMeasure_withDensity_ofReal_exp Λ f⟩
  let W : FiniteMeasure E → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ * ∫ x, f x ∂(ω : Measure E) -
      ∫ x, (Real.exp (f x) - 1) ∂(Λ : Measure E)))
  have hWm : Measurable W :=
    (((measurable_integral_of_bdd f.continuous.measurable (C := ‖f‖) fun x ↦
      Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x).const_mul (s : ℝ)⁻¹).sub
      measurable_const).exp.ennreal_ofReal
  change poissonEmpiricalLaw s Λf = (poissonEmpiricalLaw s Λ).withDensity W
  rcases eq_or_ne Λ 0 with hΛ | hΛ
  · have hΛf0 : Λf = 0 := FiniteMeasure.toMeasure_injective (by simp [Λf, hΛ])
    ext A hA
    rw [hΛf0, hΛ, poissonEmpiricalLaw_zero_right, withDensity_apply _ hA,
      ← lintegral_indicator hA W, lintegral_dirac' _ (hWm.indicator hA),
      Measure.dirac_apply' _ hA]
    by_cases h0 : (0 : FiniteMeasure E) ∈ A <;> simp [h0, W, hΛ]
  · have hΛ_univ_pos : 0 < (Λ : Measure E) univ := pos_iff_ne_zero.2 fun h0 ↦
      hΛ (FiniteMeasure.toMeasure_injective (Measure.measure_univ_eq_zero.1 h0))
    have hΛf_univ_pos : 0 < (Λf : Measure E) univ := by
      change 0 < ((Λ : Measure E).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) univ
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos (-‖f‖))).ne'
        hΛ_univ_pos.ne').trans_le ?_
      rw [← lintegral_const]
      exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (by linarith [neg_abs_le (f x), Real.norm_eq_abs (f x), f.norm_coe_le_norm x]))
    have hΛf : Λf ≠ 0 := fun h ↦ by simp [h] at hΛf_univ_pos
    set r : ℝ≥0 := Λ.mass; have hr : 0 < r := pos_iff_ne_zero.2 (Λ.mass_ne_zero_iff.2 hΛ)
    set Q : Measure E := r⁻¹ • (Λ : Measure E)
    let _ : IsProbabilityMeasure Q := isProbabilityMeasure_inv_mass_smul hΛ
    set r' : ℝ≥0 := Λf.mass; have hr' : 0 < r' := pos_iff_ne_zero.2 (Λf.mass_ne_zero_iff.2 hΛf)
    set Q' : Measure E := (r')⁻¹ • (Λf : Measure E)
    let _ : IsProbabilityMeasure Q' := isProbabilityMeasure_inv_mass_smul hΛf
    have hΛ_eq : (Λ : Measure E) = (r : ℝ≥0∞) • Q := by
      change (Λ : Measure E) = r • (r⁻¹ • (Λ : Measure E)); rw [smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul]
    have hexp_int_Q : Integrable (fun x ↦ Real.exp (f x)) Q :=
      (integrable_const (Real.exp ‖f‖)).mono' f.continuous.measurable.exp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans
            (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x)))
    set Z : ℝ := ∫ x, Real.exp (f x) ∂Q
    have hZ_pos : 0 < Z := (Real.exp_pos (-‖f‖)).trans_le <| by
      rw [show Real.exp (-‖f‖) = ∫ _, Real.exp (-‖f‖) ∂Q by simp]
      exact integral_mono (integrable_const _) hexp_int_Q fun x ↦ Real.exp_le_exp.2
        (by linarith [neg_abs_le (f x), Real.norm_eq_abs (f x), f.norm_coe_le_norm x])
    have hr'_eq : (r' : ℝ) = (r : ℝ) * Z := by
      have h1 : ((r' : ℝ≥0) : ℝ≥0∞) = (Λf : Measure E) univ := Λf.ennreal_mass
      change ((r' : ℝ≥0) : ℝ≥0∞) =
        ((Λ : Measure E).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) univ at h1
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hΛ_eq,
        lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hexp_int_Q
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at h1
      simpa [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] using
        congrArg ENNReal.toReal h1
    have hQ'_eq : Q' = Q.withDensity (fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (f x))) := by
      ext B hB
      change ((r')⁻¹ • ((Λ : Measure E).withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x)))) B =
        (Q.withDensity fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (f x))) B
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, withDensity_apply _ hB,
        withDensity_apply _ hB, hΛ_eq, Measure.restrict_smul, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc]
      have hcoeff : (((r')⁻¹ : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) = ENNReal.ofReal Z⁻¹ := by
        rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_inv,
          hr'_eq]
        congr 1; field_simp [hr.ne', hZ_pos.ne']
      rw [hcoeff, ← lintegral_const_mul _ f.continuous.measurable.exp.ennreal_ofReal]
      exact setLIntegral_congr_fun hB fun x _ ↦
        (ENNReal.ofReal_mul (inv_nonneg.2 hZ_pos.le)).symm
    have hc_int : ∫ x, (Real.exp (f x) - 1) ∂(Λ : Measure E) = (r : ℝ) * Z - (r : ℝ) := by
      rw [hΛ_eq, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
        integral_sub hexp_int_Q (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      dsimp [Z]; ring
    ext A hA
    let Fw : ℕ × (ℕ → E) → ℝ≥0∞ := fun p ↦
      A.indicator W (empiricalFiniteMeasureOfTuple s p.1 p.2)
    have hFwm : Measurable Fw :=
      (hWm.indicator hA).comp (measurable_empiricalFiniteMeasureOfTuple s)
    rw [withDensity_apply _ hA, ← lintegral_indicator hA W,
      poissonEmpiricalLaw_of_ne_zero s hΛf, poissonEmpiricalLaw_of_ne_zero s hΛ,
      Measure.map_apply (measurable_empiricalFiniteMeasureOfTuple s) hA,
      lintegral_map (hWm.indicator hA) (measurable_empiricalFiniteMeasureOfTuple s),
      poissonTupleSampleLaw_def, poissonTupleSampleLaw_def,
      show Λf.mass = r' from rfl, show (r')⁻¹ • (Λf : Measure E) = Q' from rfl,
      show Λ.mass = r from rfl, show r⁻¹ • (Λ : Measure E) = Q from rfl,
      Measure.prod_apply (hA.preimage (measurable_empiricalFiniteMeasureOfTuple s)),
      lintegral_prod Fw hFwm.aemeasurable,
      lintegral_countable', lintegral_countable']
    refine tsum_congr fun k ↦ ?_
    let empR : (Finset.range k → E) → FiniteMeasure E := fun y ↦
      s • ∑ i : Finset.range k, (Measure.dirac (y i)).toProbabilityMeasure.toFiniteMeasure
    have hempR_m : Measurable empR := by
      refine (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_).subtype_mk
      simp_rw [toMeasure_finset_sum, smul_apply, measure_finset_sum_apply, ENNReal.smul_def,
        smul_eq_mul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Measure.coe_toProbabilityMeasure]
      exact (Finset.measurable_sum _ fun i _ ↦
        (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))
          |>.const_mul (s : ℝ≥0∞)
    have hemp_eq : ∀ z : ℕ → E,
        empiricalFiniteMeasureOfTuple s k z = empR ((Finset.range k).restrict z) := fun z ↦ by
      rw [empiricalFiniteMeasureOfTuple_def]
      dsimp [empR]
      rw [← Finset.sum_attach (Finset.range k)]
    have hpre_eq : Prod.mk k ⁻¹'
        ((fun p : ℕ × (ℕ → E) ↦ empiricalFiniteMeasureOfTuple s p.1 p.2) ⁻¹' A) =
        (Finset.range k).restrict ⁻¹' (empR ⁻¹' A) := by
      ext z; simp [hemp_eq z]
    have hAk : MeasurableSet (empR ⁻¹' A) := hA.preimage hempR_m
    have hrestr_m : Measurable ((Finset.range k).restrict : (ℕ → E) → (Finset.range k → E)) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    rw [hpre_eq, ← Measure.map_apply hrestr_m hAk,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ Q') (I := Finset.range k), hQ'_eq]
    have hg_m : Measurable (fun x : E ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (f x))) :=
      (f.continuous.measurable.exp.const_mul Z⁻¹).ennreal_ofReal
    let Pk : (Finset.range k → E) → ℝ≥0∞ := fun y ↦
      ∏ i : Finset.range k, ENNReal.ofReal (Z⁻¹ * Real.exp (f (y i)))
    have hPkm : Measurable Pk :=
      Finset.measurable_prod _ fun i _ ↦ hg_m.comp (measurable_pi_apply i)
    let _ : ∀ _ : Finset.range k,
        SigmaFinite (Q.withDensity fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (f x))) :=
      fun _ ↦ by rw [← hQ'_eq]; infer_instance
    have hmL : Measurable fun z : ℕ → E ↦ (empR ⁻¹' A).indicator Pk ((Finset.range k).restrict z) :=
      (hPkm.indicator hAk).comp hrestr_m
    have hmR : Measurable fun z : ℕ → E ↦ Fw (k, z) :=
      hFwm.comp (measurable_const.prodMk measurable_id)
    rw [TauCeti.pi_withDensity (fun _ : Finset.range k ↦ Q) (fun _ ↦ hg_m),
      withDensity_apply _ hAk, ← lintegral_indicator hAk Pk,
      ← Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ Q) (I := Finset.range k),
      lintegral_map (hPkm.indicator hAk) hrestr_m,
      mul_comm _ (poissonMeasure r' {k}), mul_comm _ (poissonMeasure r {k}),
      poissonMeasure_singleton, poissonMeasure_singleton,
      ← lintegral_const_mul _ hmL, ← lintegral_const_mul _ hmR]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [Fw, Pk]
    by_cases hz : empiricalFiniteMeasureOfTuple s k z ∈ A
    · have hz' : (Finset.range k).restrict z ∈ empR ⁻¹' A := by simpa [← hemp_eq z] using hz
      simp only [indicator_of_mem hz', indicator_of_mem hz]
      have hprod : (∏ i : Finset.range k, ENNReal.ofReal (Z⁻¹ * Real.exp (f (z i.1)))) =
          ENNReal.ofReal (Z⁻¹ ^ k * Real.exp (∑ i ∈ Finset.range k, f (z i))) := by
        rw [Finset.univ_eq_attach, Finset.prod_attach (Finset.range k)
          (fun j ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (f (z j)))),
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.2 hZ_pos.le)
            (Real.exp_pos _).le,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
      change ENNReal.ofReal (Real.exp (-(r' : ℝ)) * (r' : ℝ) ^ k / (Nat.factorial k : ℝ)) *
          (∏ i : Finset.range k, ENNReal.ofReal (Z⁻¹ * Real.exp (f (z i.1)))) =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ)) *
          W (empiricalFiniteMeasureOfTuple s k z)
      rw [hprod, ← ENNReal.ofReal_mul (by positivity)]
      dsimp only [W]
      rw [← ENNReal.ofReal_mul (by positivity),
        integral_empiricalFiniteMeasureOfTuple s k z f.continuous.measurable, hc_int]
      congr 1
      have hs0 : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs.ne'
      have hZ0 : Z ≠ 0 := hZ_pos.ne'
      rw [inv_mul_cancel_left₀ hs0, hr'_eq, mul_pow,
        show Real.exp (-((r : ℝ) * Z)) * ((r : ℝ) ^ k * Z ^ k) / (Nat.factorial k : ℝ) *
            (Z⁻¹ ^ k * Real.exp (∑ i ∈ Finset.range k, f (z i))) =
          (r : ℝ) ^ k / (Nat.factorial k : ℝ) * (Z ^ k * Z⁻¹ ^ k) *
            (Real.exp (-((r : ℝ) * Z)) * Real.exp (∑ i ∈ Finset.range k, f (z i))) by ring,
        ← mul_pow, mul_inv_cancel₀ hZ0, one_pow, mul_one, ← Real.exp_add,
        show Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) *
            Real.exp ((∑ i ∈ Finset.range k, f (z i)) - ((r : ℝ) * Z - (r : ℝ))) =
          (r : ℝ) ^ k / (Nat.factorial k : ℝ) *
            (Real.exp (-(r : ℝ)) *
              Real.exp ((∑ i ∈ Finset.range k, f (z i)) - ((r : ℝ) * Z - (r : ℝ)))) by ring,
        ← Real.exp_add]
      congr 2; ring
    · have hz' : (Finset.range k).restrict z ∉ empR ⁻¹' A := by simpa [← hemp_eq z] using hz
      simp [indicator_of_notMem hz', indicator_of_notMem hz]

end OpensMeasurableMGF

/-- Exponential Markov upper tail bound for linear functionals `∫ g dω` under
`poissonEmpiricalLaw s Λ` (`0 < s`). -/
theorem poissonEmpiricalLaw_integral_gt_le {s : ℝ≥0} (hs : 0 < s) (Λ : FiniteMeasure E)
    {g : E → ℝ} (hgm : Measurable g) {C : ℝ} (hgC : ∀ x, |g x| ≤ C) (u : ℝ) :
    poissonEmpiricalLaw s Λ {ω : FiniteMeasure E | u < ∫ x, g x ∂(ω : Measure E)} ≤
      ENNReal.ofReal (Real.exp (-(s : ℝ)⁻¹ *
        (u - ∫ x, (Real.exp (g x) - 1) ∂((s • Λ : FiniteMeasure E) : Measure E)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := mod_cast hs
  let g' : E → ℝ := fun x ↦ (s : ℝ)⁻¹ * g x
  have hg'm : Measurable g' := hgm.const_mul (s : ℝ)⁻¹
  have hg'C : ∀ x, |g' x| ≤ (s : ℝ)⁻¹ * |C| := fun x ↦ by
    dsimp only [g']; rw [abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
    exact mul_le_mul_of_nonneg_left ((hgC x).trans (le_abs_self C)) (inv_nonneg.2 hs_pos.le)
  let F : FiniteMeasure E → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (∫ x, g' x ∂(ω : Measure E)))
  have hFm : Measurable F := (measurable_integral_of_bdd hg'm hg'C).exp.ennreal_ofReal
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ * u))
  have hsub : {ω : FiniteMeasure E | u < ∫ x, g x ∂(ω : Measure E)} ⊆ {ω | c ≤ F ω} :=
    fun ω hω ↦ by
      rw [mem_ofPred_eq] at hω ⊢
      dsimp only [c, F, g']
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le (inv_nonneg.2 hs_pos.le)))
  have hmgf : ∫⁻ ω, F ω ∂poissonEmpiricalLaw s Λ =
      ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ *
        ∫ x, (Real.exp (g x) - 1) ∂((s • Λ : FiniteMeasure E) : Measure E))) := by
    dsimp only [F]
    rw [lintegral_ofReal_exp_poissonEmpiricalLaw_of_bdd s Λ hg'm hg'C]
    rw [FiniteMeasure.toMeasure_smul, ENNReal.smul_def, integral_smul_measure,
      ENNReal.coe_toReal, smul_eq_mul, inv_mul_cancel_left₀ hs_pos.ne']
    congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g']; rw [mul_inv_cancel_left₀ hs_pos.ne']
  have hmarkov : c * poissonEmpiricalLaw s Λ {ω | u < ∫ x, g x ∂(ω : Measure E)} ≤
      ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ *
        ∫ x, (Real.exp (g x) - 1) ∂((s • Λ : FiniteMeasure E) : Measure E))) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
      ((mul_meas_ge_le_lintegral₀ hFm.aemeasurable c).trans hmgf.le)
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((s : ℝ)⁻¹ * u)))
  have hdc : d * c = 1 := by
    dsimp only [d, c]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc poissonEmpiricalLaw s Λ {ω | u < ∫ x, g x ∂(ω : Measure E)}
      = d * (c * poissonEmpiricalLaw s Λ {ω | u < ∫ x, g x ∂(ω : Measure E)}) := by
        rw [← mul_assoc, hdc, one_mul]
    _ ≤ d * ENNReal.ofReal (Real.exp ((s : ℝ)⁻¹ *
          ∫ x, (Real.exp (g x) - 1) ∂((s • Λ : FiniteMeasure E) : Measure E))) :=
        mul_le_mul_of_nonneg_left hmarkov bot_le
    _ = ENNReal.ofReal (Real.exp (-(s : ℝ)⁻¹ *
          (u - ∫ x, (Real.exp (g x) - 1) ∂((s • Λ : FiniteMeasure E) : Measure E)))) := by
        dsimp only [d]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

/-- Exponential upper-tail bound for cell masses `(ω : Measure E).real A` under
`poissonEmpiricalLaw s Λ` (`0 < s`, `0 < t`). -/
theorem poissonEmpiricalLaw_measureReal_gt_le {s : ℝ≥0} (hs : 0 < s) (Λ : FiniteMeasure E)
    {A : Set E} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    poissonEmpiricalLaw s Λ {ω : FiniteMeasure E | u < (ω : Measure E).real A} ≤
      ENNReal.ofReal (Real.exp (-(s : ℝ)⁻¹ *
        (t * u - (Real.exp t - 1) * ((s • Λ : FiniteMeasure E) : Measure E).real A))) := by
  let g : E → ℝ := A.indicator fun _ ↦ t
  have hsub : {ω : FiniteMeasure E | u < (ω : Measure E).real A} ⊆
      {ω : FiniteMeasure E | t * u < ∫ x, g x ∂(ω : Measure E)} := fun ω hω ↦ by
    rw [mem_ofPred_eq] at hω ⊢
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hω ht
  refine (measure_mono hsub).trans ((poissonEmpiricalLaw_integral_gt_le hs Λ
    (measurable_const.indicator hA) (C := t)
    (fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, abs_of_pos ht, ht.le]) (t * u)).trans_eq ?_)
  have hpt : (fun x ↦ Real.exp (g x) - 1) = A.indicator fun _ ↦ Real.exp t - 1 := by
    ext x; by_cases hx : x ∈ A <;> simp [g, hx]
  rw [hpt, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm ((_ : Measure E).real A)]

end PoissonEmpiricalLaw

end ProbabilityTheory
