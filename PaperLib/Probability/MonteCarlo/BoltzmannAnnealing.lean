module

public import PaperLib.Probability.MonteCarlo.Ergodicity
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Simulated Annealing and Low-Temperature Boltzmann–Gibbs Concentration

Measure-theoretic Boltzmann–Gibbs target measures at temperature $T > 0$, Metropolis–Hastings and
prior-reversible detailed balance and ergodicity, quantitative low-temperature concentration on
sublevel sets, inhomogeneous simulated annealing Markov chains, and continuous/sharpness
witnesses.

## Main declarations

* **Boltzmann–Gibbs target measures**: `ProbabilityTheory.boltzmannUnnormDensity`,
  `ProbabilityTheory.boltzmannTempPartition`, `ProbabilityTheory.boltzmannTempMeasure`,
  `ProbabilityTheory.boltzmannTempMeasure_eq_gibbsPosterior`,
  `ProbabilityTheory.isProbabilityMeasure_boltzmannTempMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_boltzmannTempMeasure_of_bddBelow`,
  `ProbabilityTheory.boltzmannTempMeasure_add_const`.
* **Metropolis–Hastings reversibility and ergodicity**:
  `ProbabilityTheory.isReversible_mhKernel_boltzmannTempMeasure`,
  `ProbabilityTheory.invariant_mhKernel_boltzmannTempMeasure`,
  `ProbabilityTheory.isReversible_acceptRejectKernel_gibbsAcceptProb_boltzmannTempMeasure`,
  `ProbabilityTheory.invariant_acceptRejectKernel_gibbsAcceptProb_boltzmannTempMeasure`,
  `ProbabilityTheory.tendsto_tvDist_pow_mhKernel_boltzmannTempMeasure_zero`,
  `ProbabilityTheory.tendsto_tvDist_pow_mhKernel_boltzmannTempMeasure_apply_zero`.
* **Low-temperature sublevel concentration**: `ProbabilityTheory.boltzmannTempMeasure_sublevel_ge`,
  `ProbabilityTheory.boltzmannTempMeasure_compl_sublevel_le`,
  `ProbabilityTheory.tendsto_boltzmannTempMeasure_sublevel_one`,
  `ProbabilityTheory.tendsto_boltzmannTempMeasure_restrict_sublevel_one_of_isCompact`.
* **Inhomogeneous simulated annealing Markov chains**:
  `ProbabilityTheory.inhomogeneousMarkovKernel`,
  `ProbabilityTheory.isMarkovKernel_inhomogeneousMarkovKernel`,
  `ProbabilityTheory.saStageKernel`, `ProbabilityTheory.isMarkovKernel_saStageKernel`,
  `ProbabilityTheory.sublevel_prob_ge_of_tvDist_boltzmannTempMeasure`,
  `ProbabilityTheory.tendsto_sublevel_one_of_tendsto_tvDist_boltzmannTempMeasure`.
* **Non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.boltzmannTempMeasure_Icc_sq_concentration_witness`,
  `ProbabilityTheory.not_tendsto_boltzmannTempMeasure_dirac_sublevel_one`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Boltzmann–Gibbs Target Measures -/

section BoltzmannMeasure

section PureDefs

variable {Θ : Type*}

/-- The unnormalized Boltzmann–Gibbs density $\exp(-f(x) / T)$ at temperature $T \in \mathbb{R}$.
-/
def boltzmannUnnormDensity (f : Θ → ℝ) (T : ℝ) (x : Θ) : ℝ := Real.exp (-f x / T)

/-- Definitional unfolding of `ProbabilityTheory.boltzmannUnnormDensity`. -/
theorem boltzmannUnnormDensity_def (f : Θ → ℝ) (T : ℝ) :
    boltzmannUnnormDensity f T = fun x ↦ Real.exp (-f x / T) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.boltzmannUnnormDensity`. -/
@[simp, grind =]
theorem boltzmannUnnormDensity_apply (f : Θ → ℝ) (T : ℝ) (x : Θ) :
    boltzmannUnnormDensity f T x = Real.exp (-f x / T) := by rfl

/-- Strict positivity of `ProbabilityTheory.boltzmannUnnormDensity`. -/
theorem boltzmannUnnormDensity_pos (f : Θ → ℝ) (T : ℝ) (x : Θ) :
    0 < boltzmannUnnormDensity f T x := Real.exp_pos (-f x / T)

/-- Nonnegativity of `ProbabilityTheory.boltzmannUnnormDensity`. -/
theorem boltzmannUnnormDensity_nonneg (f : Θ → ℝ) (T : ℝ) (x : Θ) :
    0 ≤ boltzmannUnnormDensity f T x := (boltzmannUnnormDensity_pos f T x).le

/-- Shifting `f` by an additive constant `c` scales `boltzmannUnnormDensity f T` by
$\exp(-c / T)$. -/
theorem boltzmannUnnormDensity_add_const (f : Θ → ℝ) (c T : ℝ) (x : Θ) :
    boltzmannUnnormDensity (fun y ↦ f y + c) T x =
      Real.exp (-c / T) * boltzmannUnnormDensity f T x := by
  simp only [boltzmannUnnormDensity_apply, ← Real.exp_add]
  congr 1; ring

/-- Continuity of `ProbabilityTheory.boltzmannUnnormDensity` for continuous `f`. -/
@[fun_prop]
theorem continuous_boltzmannUnnormDensity [TopologicalSpace Θ] {f : Θ → ℝ} (hf : Continuous f)
    (T : ℝ) : Continuous (boltzmannUnnormDensity f T) := by
  rw [boltzmannUnnormDensity_def]
  exact Real.continuous_exp.comp (hf.neg.div_const T)

private lemma boltzmannUnnormDensity_le_of_le {f : Θ → ℝ} {a : ℝ} {T : ℝ} (hT : 0 < T)
    {x : Θ} (hx : a ≤ f x) :
    boltzmannUnnormDensity f T x ≤ Real.exp (-a / T) := by
  rw [boltzmannUnnormDensity_apply]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hT.le)

private lemma boltzmannUnnormDensity_ge_of_le {f : Θ → ℝ} {b : ℝ} {T : ℝ} (hT : 0 < T)
    {x : Θ} (hx : f x ≤ b) :
    Real.exp (-b / T) ≤ boltzmannUnnormDensity f T x := by
  rw [boltzmannUnnormDensity_apply]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) hT.le)

private lemma isOpen_inter_sublevel_of_continuousOn [TopologicalSpace Θ]
    {X : Set Θ} {f : Θ → ℝ} (hf : ContinuousOn f X) {xStar : Θ} (hxStar : xStar ∈ X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set Θ, IsOpen U ∧ xStar ∈ U ∧ U ∩ X ⊆ {x | f x ≤ f xStar + δ} := by
  have hlt : f xStar < f xStar + δ := lt_add_of_pos_right _ hδ
  have hcont := continuousOn_iff.mp hf xStar hxStar (Iio (f xStar + δ)) isOpen_Iio hlt
  obtain ⟨U, hU_open, hxU, hUX⟩ := hcont
  exact ⟨U, hU_open, hxU, fun x hx ↦ le_of_lt (hUX hx)⟩

end PureDefs

section MeasureDefs

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Measurability of `ProbabilityTheory.boltzmannUnnormDensity` for measurable `f`. -/
@[fun_prop]
theorem measurable_boltzmannUnnormDensity {f : Θ → ℝ} (hf : Measurable f) (T : ℝ) :
    Measurable (boltzmannUnnormDensity f T) := by
  rw [boltzmannUnnormDensity_def]
  exact Real.measurable_exp.comp (hf.neg.div_const T)

/-- The Boltzmann–Gibbs partition function
$Z_\mu(f, T) = \int_\Theta \exp(-f(x) / T)\,\mathrm{d}\mu(x)$. -/
def boltzmannTempPartition (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) : ℝ :=
  ∫ x, boltzmannUnnormDensity f T x ∂μ

/-- Definitional unfolding of `ProbabilityTheory.boltzmannTempPartition`. -/
theorem boltzmannTempPartition_def (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) :
    boltzmannTempPartition μ f T = ∫ x, boltzmannUnnormDensity f T x ∂μ := by rfl

/-- Pointwise/integral evaluation of `ProbabilityTheory.boltzmannTempPartition`. -/
@[simp, grind =]
theorem boltzmannTempPartition_apply (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) :
    boltzmannTempPartition μ f T = ∫ x, Real.exp (-f x / T) ∂μ := by rfl

/-- The normalized Boltzmann–Gibbs target measure
$\pi_{f, T} = \mathrm{normalizedDensityMeasure}(\mu, x \mapsto \mathrm{ofReal}(\exp(-f(x) / T)))$.
-/
def boltzmannTempMeasure (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) : Measure Θ :=
  normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x))

/-- Definitional unfolding of `ProbabilityTheory.boltzmannTempMeasure`. -/
theorem boltzmannTempMeasure_def (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) :
    boltzmannTempMeasure μ f T =
      normalizedDensityMeasure μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) := by rfl

/-- Evaluation of `ProbabilityTheory.boltzmannTempMeasure` on a measurable set $s$. -/
@[simp, grind =]
theorem boltzmannTempMeasure_apply (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) {s : Set Θ}
    (hs : MeasurableSet s) :
    boltzmannTempMeasure μ f T s =
      (∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ)⁻¹ *
        ∫⁻ x in s, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ := by
  rw [boltzmannTempMeasure_def, normalizedDensityMeasure_apply _ _ hs]

/-- Real-valued evaluation of `ProbabilityTheory.boltzmannTempMeasure` on a measurable set $s$. -/
theorem boltzmannTempMeasure_real_apply (μ : Measure Θ) (f : Θ → ℝ) (T : ℝ) {s : Set Θ}
    (hs : MeasurableSet s) :
    (boltzmannTempMeasure μ f T).real s =
      (∫⁻ x in s, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ).toReal /
        (∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ).toReal := by
  rw [boltzmannTempMeasure_def, normalizedDensityMeasure_real_apply _ _ hs]

private lemma lintegral_boltzmannUnnormDensity_eq_ofReal_partition {μ : Measure Θ} {f : Θ → ℝ}
    {T : ℝ} (hint : Integrable (boltzmannUnnormDensity f T) μ) :
    ∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ =
      ENNReal.ofReal (boltzmannTempPartition μ f T) := by
  rw [boltzmannTempPartition_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (boltzmannUnnormDensity_nonneg f T))]

private lemma lintegral_boltzmannUnnormDensity_ne_top {μ : Measure Θ} {f : Θ → ℝ} {T : ℝ}
    (hint : Integrable (boltzmannUnnormDensity f T) μ) :
    ∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ ≠ ⊤ := by
  rw [lintegral_boltzmannUnnormDensity_eq_ofReal_partition hint]
  exact ENNReal.ofReal_ne_top

private lemma boltzmannTempPartition_pos_of_neZero {μ : Measure Θ} (hμ : μ ≠ 0)
    {f : Θ → ℝ} {T : ℝ} (hint : Integrable (boltzmannUnnormDensity f T) μ) :
    0 < boltzmannTempPartition μ f T := by
  have : NeZero μ := ⟨hμ⟩
  rw [boltzmannTempPartition_def]
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (boltzmannUnnormDensity_nonneg f T)) hint).mpr ?_
  have hsupp : Function.support (boltzmannUnnormDensity f T) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (boltzmannUnnormDensity_pos f T x).ne'
  rw [hsupp]
  exact pos_iff_ne_zero.mpr (NeZero.ne (μ univ))

private lemma integrable_boltzmannUnnormDensity_of_bddBelow {μ : Measure Θ} [IsFiniteMeasure μ]
    {f : Θ → ℝ} {T c : ℝ} (hf : Measurable f) (hT : 0 < T) (hc : ∀ᵐ x ∂μ, c ≤ f x) :
    Integrable (boltzmannUnnormDensity f T) μ := by
  refine (integrable_const (Real.exp (-c / T))).mono'
    (measurable_boltzmannUnnormDensity hf T).aestronglyMeasurable ?_
  filter_upwards [hc] with x hcx
  rw [Real.norm_of_nonneg (boltzmannUnnormDensity_nonneg f T x), boltzmannUnnormDensity_apply]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hcx) hT.le)

/-- Bridge between `ProbabilityTheory.boltzmannTempMeasure` at temperature $T$ and
`ProbabilityTheory.gibbsPosterior` at inverse temperature $\beta = T^{-1}$. -/
theorem boltzmannTempMeasure_eq_gibbsPosterior (μ : Measure Θ) {f : Θ → ℝ}
    (hf : Measurable f) (T : ℝ)
    (hint : Integrable (boltzmannUnnormDensity f T) μ)
    (hZ : 0 < boltzmannTempPartition μ f T) :
    boltzmannTempMeasure μ f T = gibbsPosterior μ (fun x ↦ T⁻¹ * f x) := by
  have hexp_eq : (fun x ↦ Real.exp (-(T⁻¹ * f x))) = boltzmannUnnormDensity f T := by
    ext x
    rw [boltzmannUnnormDensity_apply]
    congr 1
    ring
  have hpart_eq : gibbsPartition μ (fun x ↦ T⁻¹ * f x) = boltzmannTempPartition μ f T := by
    rw [gibbsPartition_eq_integral, hexp_eq, boltzmannTempPartition_def]
  have hZ_lint : ∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ =
      ENNReal.ofReal (boltzmannTempPartition μ f T) :=
    lintegral_boltzmannUnnormDensity_eq_ofReal_partition hint
  rw [boltzmannTempMeasure_def, normalizedDensityMeasure_def, hZ_lint,
    ← ENNReal.ofReal_inv_of_pos hZ,
    gibbsPosterior_eq_smul_withDensity μ (hf.const_mul T⁻¹), hpart_eq]
  congr 1
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact congrArg ENNReal.ofReal (congrFun hexp_eq x).symm

/-- Corollary of `boltzmannTempMeasure_eq_gibbsPosterior` on finite nonzero measure spaces with
measurable bounded-below potential and positive temperature. -/
theorem boltzmannTempMeasure_eq_gibbsPosterior_of_bddBelow (μ : Measure Θ) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) {T c : ℝ} (hT : 0 < T)
    (hc : ∀ᵐ x ∂μ, c ≤ f x) :
    boltzmannTempMeasure μ f T = gibbsPosterior μ (fun x ↦ T⁻¹ * f x) := by
  have hint := integrable_boltzmannUnnormDensity_of_bddBelow hf hT hc
  exact boltzmannTempMeasure_eq_gibbsPosterior μ hf T hint
    (boltzmannTempPartition_pos_of_neZero hμ hint)

/-- `ProbabilityTheory.boltzmannTempMeasure` is a probability measure whenever the unnormalized
density is integrable and the partition function is strictly positive. -/
theorem isProbabilityMeasure_boltzmannTempMeasure {μ : Measure Θ} {f : Θ → ℝ} {T : ℝ}
    (hint : Integrable (boltzmannUnnormDensity f T) μ) (hZ : 0 < boltzmannTempPartition μ f T) :
    IsProbabilityMeasure (boltzmannTempMeasure μ f T) := by
  rw [boltzmannTempMeasure_def]
  refine isProbabilityMeasure_normalizedDensityMeasure ?_
    (lintegral_boltzmannUnnormDensity_ne_top hint)
  rw [lintegral_boltzmannUnnormDensity_eq_ofReal_partition hint]
  exact ENNReal.ofReal_pos.mpr hZ

/-- On a nonzero finite measure space, a measurable potential bounded below almost everywhere at
temperature $T > 0$ induces a probability measure `boltzmannTempMeasure μ f T`. -/
theorem isProbabilityMeasure_boltzmannTempMeasure_of_bddBelow {μ : Measure Θ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) {T c : ℝ} (hT : 0 < T)
    (hc : ∀ᵐ x ∂μ, c ≤ f x) :
    IsProbabilityMeasure (boltzmannTempMeasure μ f T) := by
  have hint := integrable_boltzmannUnnormDensity_of_bddBelow hf hT hc
  exact isProbabilityMeasure_boltzmannTempMeasure hint
    (boltzmannTempPartition_pos_of_neZero hμ hint)

/-- Shifting `f` by an additive constant `c` leaves `boltzmannTempMeasure μ f T` invariant. -/
theorem boltzmannTempMeasure_add_const (μ : Measure Θ) {f : Θ → ℝ} (hf : Measurable f) (c T : ℝ) :
    boltzmannTempMeasure μ (fun x ↦ f x + c) T = boltzmannTempMeasure μ f T := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c / T))
  have ha_pos : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have ha_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) :=
    (measurable_boltzmannUnnormDensity hf T).ennreal_ofReal
  have hshift : (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity (fun y ↦ f y + c) T x)) =
      a • (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, boltzmannUnnormDensity_add_const,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hlint_smul : ∫⁻ x, (a • fun y ↦ ENNReal.ofReal (boltzmannUnnormDensity f T y)) x ∂μ =
      a * ∫⁻ x, ENNReal.ofReal (boltzmannUnnormDensity f T x) ∂μ :=
    lintegral_const_mul _ hp_meas
  rw [boltzmannTempMeasure_def, boltzmannTempMeasure_def, hshift, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def, hlint_smul, ENNReal.mul_inv (Or.inl ha_pos) (Or.inl ha_top),
    mul_comm a⁻¹ _, withDensity_smul a hp_meas, smul_smul, mul_assoc,
    ENNReal.inv_mul_cancel ha_pos ha_top, mul_one]

end MeasureDefs

end BoltzmannMeasure

/-! ### 2. Metropolis–Hastings Reversibility, Prior-Reversible MH, and Ergodicity -/

section ReversibilityAndErgodicity

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Detailed balance of `ProbabilityTheory.mhKernel` with respect to
`ProbabilityTheory.boltzmannTempMeasure` for any $\sigma$-finite reference measure $\mu$ and
measurable potential `f`. -/
theorem isReversible_mhKernel_boltzmannTempMeasure (μ : Measure Θ) [SigmaFinite μ]
    {f : Θ → ℝ} (hf : Measurable f) (T : ℝ) {q : Θ → Θ → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ x y, q x y ≠ ⊤) :
    (mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) q).IsReversible
      (boltzmannTempMeasure μ f T) := by
  rw [boltzmannTempMeasure_def]
  exact isReversible_mhKernel_normalizedDensityMeasure μ
    (measurable_boltzmannUnnormDensity hf T).ennreal_ofReal hq
    (fun _ ↦ ENNReal.ofReal_ne_top) hq_top

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `ProbabilityTheory.boltzmannTempMeasure`
under `ProbabilityTheory.mhKernel`. -/
theorem invariant_mhKernel_boltzmannTempMeasure (μ : Measure Θ) [SigmaFinite μ]
    {f : Θ → ℝ} (hf : Measurable f) (T : ℝ) {q : Θ → Θ → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (hq_top : ∀ x y, q x y ≠ ⊤)
    (hprob : ∀ x, ∫⁻ y, q x y ∂μ = 1) :
    (mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) q).Invariant
      (boltzmannTempMeasure μ f T) := by
  rw [boltzmannTempMeasure_def]
  exact invariant_mhKernel_normalizedDensityMeasure μ
    (measurable_boltzmannUnnormDensity hf T).ennreal_ofReal hq
    (fun _ ↦ ENNReal.ofReal_ne_top) hq_top hprob

/-- Detailed balance of the prior-reversible accept–reject kernel
`acceptRejectKernel P (gibbsAcceptProb (fun x ↦ f x / T))` with respect to
`ProbabilityTheory.boltzmannTempMeasure` for any $\mu$-reversible finite proposal kernel `P`. -/
theorem isReversible_acceptRejectKernel_gibbsAcceptProb_boltzmannTempMeasure
    {P : Kernel Θ Θ} [IsFiniteKernel P] {μ : Measure Θ} [SigmaFinite μ]
    (hP_rev : P.IsReversible μ) {f : Θ → ℝ} (hf : Measurable f) (T : ℝ) :
    (acceptRejectKernel P (gibbsAcceptProb (fun x ↦ f x / T))).IsReversible
      (boltzmannTempMeasure μ f T) := by
  have hα : gibbsAcceptProb (fun x ↦ f x / T) =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) :=
    funext₂ fun x y ↦ by
      simpa [boltzmannUnnormDensity_apply, neg_div] using
        gibbsAcceptProb_eq_targetRatioAcceptProb (fun z ↦ f z / T) x y
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)) :=
    (measurable_boltzmannUnnormDensity hf T).ennreal_ofReal
  rw [hα, boltzmannTempMeasure_def, normalizedDensityMeasure_def]
  exact isReversible_smul_measure
    (isReversible_acceptRejectKernel_withDensity hP_rev hp_meas fun _ ↦ ENNReal.ofReal_ne_top) _

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `ProbabilityTheory.boltzmannTempMeasure`
under `acceptRejectKernel P (gibbsAcceptProb (fun x ↦ f x / T))` for any $\mu$-reversible Markov
proposal kernel `P`. -/
theorem invariant_acceptRejectKernel_gibbsAcceptProb_boltzmannTempMeasure
    {P : Kernel Θ Θ} [IsMarkovKernel P] {μ : Measure Θ} [SigmaFinite μ]
    (hP_rev : P.IsReversible μ) {f : Θ → ℝ} (hf : Measurable f) (T : ℝ) :
    (acceptRejectKernel P (gibbsAcceptProb (fun x ↦ f x / T))).Invariant
      (boltzmannTempMeasure μ f T) := by
  have : IsMarkovKernel (acceptRejectKernel P (gibbsAcceptProb (fun x ↦ f x / T))) :=
    isMarkovKernel_acceptRejectKernel P (measurable_uncurry_gibbsAcceptProb (hf.div_const T))
      (gibbsAcceptProb_le_one _)
  exact (isReversible_acceptRejectKernel_gibbsAcceptProb_boltzmannTempMeasure hP_rev hf T).invariant

/-- Total-variation ergodicity of `ProbabilityTheory.mhKernel` towards
`ProbabilityTheory.boltzmannTempMeasure` from an arbitrary initial probability distribution $\mu_0$
whenever the proposal density $q$ is everywhere strictly positive and normalized. -/
theorem tendsto_tvDist_pow_mhKernel_boltzmannTempMeasure_zero {μ : Measure Θ} [SigmaFinite μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) (T : ℝ)
    (hint : Integrable (boltzmannUnnormDensity f T) μ)
    {q : Θ → Θ → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_pos : ∀ x y, 0 < q x y) (hq_prob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (μ₀ : Measure Θ) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ tvDist
      ((mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x))
        (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel Θ Θ) ∘ₘ μ₀)
      (boltzmannTempMeasure μ f T)) atTop (𝓝 0) := by
  rw [boltzmannTempMeasure_def]
  exact tendsto_tvDist_pow_mhKernel_comp_zero hμ (measurable_boltzmannUnnormDensity hf T)
    (boltzmannUnnormDensity_pos f T) hint hq_meas hq_pos hq_prob μ₀

/-- Deterministic-start total-variation ergodicity of `ProbabilityTheory.mhKernel` towards
`ProbabilityTheory.boltzmannTempMeasure` from any initial state $x_0 \in \Theta$. -/
theorem tendsto_tvDist_pow_mhKernel_boltzmannTempMeasure_apply_zero {μ : Measure Θ} [SigmaFinite μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) (T : ℝ)
    (hint : Integrable (boltzmannUnnormDensity f T) μ)
    {q : Θ → Θ → ℝ} (hq_meas : Measurable (Function.uncurry q))
    (hq_pos : ∀ x y, 0 < q x y) (hq_prob : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂μ = 1)
    (x₀ : Θ) :
    Tendsto (fun n : ℕ ↦ tvDist
      ((mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x))
        (fun x y ↦ ENNReal.ofReal (q x y)) ^ n : Kernel Θ Θ) x₀)
      (boltzmannTempMeasure μ f T)) atTop (𝓝 0) := by
  rw [boltzmannTempMeasure_def]
  exact tendsto_tvDist_pow_mhKernel_apply_zero hμ (measurable_boltzmannUnnormDensity hf T)
    (boltzmannUnnormDensity_pos f T) hint hq_meas hq_pos hq_prob x₀

end ReversibilityAndErgodicity

/-! ### 3. Low-Temperature Boltzmann Concentration on Sublevel Sets -/

section SublevelConcentration

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma measurableSet_sublevel {f : Θ → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {x : Θ | f x ≤ c} :=
  measurableSet_le hf measurable_const

/-- Quantitative `ℝ≥0∞` upper bound on the complement of a sublevel set under
`ProbabilityTheory.boltzmannTempMeasure`: for $\varepsilon > 0$ and $T > 0$,
$\pi_{f, T}(\{x : f(x) > f_* + \varepsilon\}) \le
(\mu(\mathrm{univ}) / \mu(S_{\varepsilon / 2}))\,\mathrm{ofReal}(\exp(-\varepsilon / (2 T)))$. -/
theorem boltzmannTempMeasure_compl_sublevel_le_ennreal {μ : Measure Θ}
    {f : Θ → ℝ} (hf : Measurable f) {fStar T ε : ℝ} (hT : 0 < T) :
    boltzmannTempMeasure μ f T {x | f x ≤ fStar + ε}ᶜ ≤
      (μ univ / μ {x | f x ≤ fStar + ε / 2}) * ENNReal.ofReal (Real.exp (-ε / (2 * T))) := by
  let S_half : Set Θ := {x | f x ≤ fStar + ε / 2}
  let S : Set Θ := {x | f x ≤ fStar + ε}
  let p : Θ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f T x)
  have hS_half : MeasurableSet S_half := measurableSet_sublevel hf _
  have hS : MeasurableSet S := measurableSet_sublevel hf _
  have hZ_lower : ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) * μ S_half ≤
      ∫⁻ x, p x ∂μ := by
    calc ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) * μ S_half
      _ = ∫⁻ _ in S_half, ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) ∂μ := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S_half, p x ∂μ :=
        setLIntegral_mono' hS_half fun x hx ↦
          ENNReal.ofReal_le_ofReal (boltzmannUnnormDensity_ge_of_le hT hx)
      _ ≤ ∫⁻ x, p x ∂μ := setLIntegral_le_lintegral S_half p
  have hcompl_upper : ∫⁻ x in Sᶜ, p x ∂μ ≤
      ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) * μ Sᶜ := by
    calc ∫⁻ x in Sᶜ, p x ∂μ
      _ ≤ ∫⁻ _ in Sᶜ, ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) ∂μ := by
        refine setLIntegral_mono' hS.compl fun x hx ↦ ?_
        have hgt : fStar + ε ≤ f x := le_of_lt (not_le.mp hx)
        exact ENNReal.ofReal_le_ofReal (boltzmannUnnormDensity_le_of_le hT hgt)
      _ = ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) * μ Sᶜ := by
        rw [setLIntegral_const]
  have h_inv_le : (∫⁻ x, p x ∂μ)⁻¹ ≤
      (ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) * μ S_half)⁻¹ :=
    ENNReal.inv_le_inv' hZ_lower
  have h_ratio : ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) *
      (ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)))⁻¹ =
      ENNReal.ofReal (Real.exp (-ε / (2 * T))) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_neg, ← Real.exp_add]
    congr 2
    have hT0 : T ≠ 0 := hT.ne'
    field_simp [hT0]
    ring
  have ha_pos : ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  rw [boltzmannTempMeasure_apply μ f T hS.compl]
  calc (∫⁻ x, p x ∂μ)⁻¹ * ∫⁻ x in Sᶜ, p x ∂μ
    _ ≤ (ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) * μ S_half)⁻¹ *
        (ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) * μ Sᶜ) :=
      mul_le_mul' h_inv_le hcompl_upper
    _ ≤ (ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)) * μ S_half)⁻¹ *
        (ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) * μ univ) := by
      refine mul_le_mul_right (mul_le_mul_right (measure_mono (subset_univ _)) _) _
    _ = (μ univ / μ S_half) *
        (ENNReal.ofReal (Real.exp (-(fStar + ε) / T)) *
          (ENNReal.ofReal (Real.exp (-(fStar + ε / 2) / T)))⁻¹) := by
      rw [ENNReal.mul_inv (Or.inl ha_pos) (Or.inl ENNReal.ofReal_ne_top)]
      simp only [div_eq_mul_inv]
      ring
    _ = (μ univ / μ S_half) * ENNReal.ofReal (Real.exp (-ε / (2 * T))) := by
      rw [h_ratio]

/-- Quantitative real upper bound on the complement of a sublevel set under
`ProbabilityTheory.boltzmannTempMeasure`. -/
theorem boltzmannTempMeasure_compl_sublevel_le {μ : Measure Θ} [IsFiniteMeasure μ]
    {f : Θ → ℝ} (hf : Measurable f) {fStar T ε : ℝ}
    (hT : 0 < T) (hpos : 0 < μ {x | f x ≤ fStar + ε / 2}) :
    (boltzmannTempMeasure μ f T).real {x | f x ≤ fStar + ε}ᶜ ≤
      (μ univ).toReal / (μ {x | f x ≤ fStar + ε / 2}).toReal * Real.exp (-ε / (2 * T)) := by
  have h_enn := boltzmannTempMeasure_compl_sublevel_le_ennreal
    (μ := μ) hf hT (fStar := fStar) (ε := ε)
  have htop : (μ univ / μ {x | f x ≤ fStar + ε / 2}) *
      ENNReal.ofReal (Real.exp (-ε / (2 * T))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (measure_ne_top μ univ) hpos.ne') ENNReal.ofReal_ne_top
  have h_toReal := ENNReal.toReal_mono htop h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h_toReal
  exact h_toReal

/-- Quantitative lower bound on sublevel-set probability under
`ProbabilityTheory.boltzmannTempMeasure`:
$1 - \frac{\mu(\mathrm{univ})}{\mu(S_{\varepsilon / 2})} \exp(-\varepsilon / (2 T))
\le \pi_{f, T}(S_\varepsilon)$. -/
theorem boltzmannTempMeasure_sublevel_ge {μ : Measure Θ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) {fStar T ε : ℝ}
    (hT : 0 < T) (hmin : ∀ᵐ x ∂μ, fStar ≤ f x)
    (hpos : 0 < μ {x | f x ≤ fStar + ε / 2}) :
    1 - (μ univ).toReal / (μ {x | f x ≤ fStar + ε / 2}).toReal * Real.exp (-ε / (2 * T)) ≤
      (boltzmannTempMeasure μ f T).real {x | f x ≤ fStar + ε} := by
  have : IsProbabilityMeasure (boltzmannTempMeasure μ f T) :=
    isProbabilityMeasure_boltzmannTempMeasure_of_bddBelow hμ hf hT hmin
  have hS : MeasurableSet {x : Θ | f x ≤ fStar + ε} := measurableSet_sublevel hf _
  have hcompl : (boltzmannTempMeasure μ f T).real {x | f x ≤ fStar + ε}ᶜ =
      1 - (boltzmannTempMeasure μ f T).real {x | f x ≤ fStar + ε} := by
    rw [measureReal_compl hS, probReal_univ]
  linarith [boltzmannTempMeasure_compl_sublevel_le hf hT hpos]

/-- Low-temperature sublevel concentration: as $T \to 0^+$, the Boltzmann measure concentrates
all probability mass on $\{x : f(x) \le f_* + \varepsilon\}$ whenever every sublevel neighborhood
$\{x : f(x) \le f_* + \varepsilon / 2\}$ has strictly positive $\mu$-measure. -/
theorem tendsto_boltzmannTempMeasure_sublevel_one {μ : Measure Θ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f) {fStar ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ᵐ x ∂μ, fStar ≤ f x) (hpos : 0 < μ {x | f x ≤ fStar + ε / 2}) :
    Tendsto (fun T ↦ (boltzmannTempMeasure μ f T).real {x | f x ≤ fStar + ε}) (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := (μ univ).toReal / (μ {x | f x ≤ fStar + ε / 2}).toReal
  have h_inv : Tendsto (fun T : ℝ ↦ T⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h_arg : Tendsto (fun T : ℝ ↦ (-ε / 2) * T⁻¹) (𝓝[>] 0) atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith)).mpr h_inv
  have h_exp : Tendsto (fun T : ℝ ↦ Real.exp (-ε / (2 * T))) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp h_arg).congr fun T ↦ ?_
    change Real.exp ((-ε / 2) * T⁻¹) = Real.exp (-ε / (2 * T))
    congr 1; ring
  have h_lim : Tendsto (fun T : ℝ ↦ 1 - C * Real.exp (-ε / (2 * T))) (𝓝[>] 0) (𝓝 1) := by
    simpa [C] using tendsto_const_nhds.sub (h_exp.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    exact boltzmannTempMeasure_sublevel_ge hμ hf hT hmin hpos
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have : IsProbabilityMeasure (boltzmannTempMeasure μ f T) :=
      isProbabilityMeasure_boltzmannTempMeasure_of_bddBelow hμ hf hT hmin
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Compact topological specialization: for continuous `f` on a compact nonempty measurable set
$X \subseteq \Theta$ of finite $\mu$-measure such that $\mu(U \cap X) > 0$ for every open set
$U$ meeting $X$, there exists a global minimizer $x_* \in X$ and the restricted Boltzmann measure
$\pi_{f, T}^{\mu|_X}$ concentrates on $\{x : f(x) \le f(x_*) + \varepsilon\}$ as $T \to 0^+$. -/
theorem tendsto_boltzmannTempMeasure_restrict_sublevel_one_of_isCompact
    [TopologicalSpace Θ] {μ : Measure Θ} {X : Set Θ}
    (hXc : IsCompact X) (hXne : X.Nonempty) (hXm : MeasurableSet X) (hXfin : μ X < ⊤)
    (hXopen : ∀ U : Set Θ, IsOpen U → (U ∩ X).Nonempty → 0 < μ (U ∩ X))
    {f : Θ → ℝ} (hfc : ContinuousOn f X) (hfm : Measurable f) :
    ∃ xStar ∈ X, IsMinOn f X xStar ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun T ↦ (boltzmannTempMeasure (μ.restrict X) f T).real {x | f x ≤ f xStar + ε})
          (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨xStar, hxStar, hmin⟩ := hXc.exists_isMinOn hXne hfc
  refine ⟨xStar, hxStar, hmin, fun {ε} hε ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict X) := ⟨by simpa [Measure.restrict_apply'] using hXfin⟩
  have hμX_pos : 0 < μ X := by
    simpa [univ_inter] using hXopen univ isOpen_univ ⟨xStar, mem_univ xStar, hxStar⟩
  have hμ_ne : μ.restrict X ≠ 0 := by
    intro h0
    have hX0 : (μ.restrict X) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply' hXm, univ_inter] at hX0
    exact hμX_pos.ne' hX0
  have hmin_ae : ∀ᵐ x ∂(μ.restrict X), f xStar ≤ f x := by
    rw [ae_restrict_iff' hXm]
    exact ae_of_all μ fun x hx ↦ hmin hx
  obtain ⟨U, hU_open, hxU, hUX⟩ := isOpen_inter_sublevel_of_continuousOn hfc hxStar (half_pos hε)
  have hUX_ne : (U ∩ X).Nonempty := ⟨xStar, hxU, hxStar⟩
  have hpos_half : 0 < (μ.restrict X) {x | f x ≤ f xStar + ε / 2} := by
    have hsub : U ∩ X ⊆ {x | f x ≤ f xStar + ε / 2} ∩ X :=
      fun x hx ↦ ⟨hUX hx, hx.2⟩
    calc (0 : ℝ≥0∞) < μ (U ∩ X) := hXopen U hU_open hUX_ne
      _ ≤ μ ({x | f x ≤ f xStar + ε / 2} ∩ X) := measure_mono hsub
      _ = (μ.restrict X) {x | f x ≤ f xStar + ε / 2} := by
        rw [Measure.restrict_apply' hXm]
  exact tendsto_boltzmannTempMeasure_sublevel_one hμ_ne hfm hε hmin_ae hpos_half

end SublevelConcentration

/-! ### 4. Inhomogeneous Simulated Annealing Markov Chains -/

section InhomogeneousSA

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Inhomogeneous Markov transition kernel from time $0$ to time $n$ induced by a sequence of
transition kernels $K : \mathbb{N} \to \mathrm{Kernel}\,\Theta\,\Theta$:
$P_0 = \mathrm{id}$ and $P_{n+1} = K_n \circ_k P_n$. -/
def inhomogeneousMarkovKernel (K : ℕ → Kernel Θ Θ) : ℕ → Kernel Θ Θ
  | 0 => Kernel.id
  | n + 1 => K n ∘ₖ inhomogeneousMarkovKernel K n

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousMarkovKernel`. -/
theorem inhomogeneousMarkovKernel_def (K : ℕ → Kernel Θ Θ) :
    inhomogeneousMarkovKernel K = fun
      | 0 => Kernel.id
      | n + 1 => K n ∘ₖ inhomogeneousMarkovKernel K n := by
  ext n x s hs
  cases n <;> rfl

/-- Time-zero evaluation of `ProbabilityTheory.inhomogeneousMarkovKernel`. -/
@[simp, grind =]
theorem inhomogeneousMarkovKernel_zero (K : ℕ → Kernel Θ Θ) :
    inhomogeneousMarkovKernel K 0 = Kernel.id := by rfl

/-- Successor recurrence of `ProbabilityTheory.inhomogeneousMarkovKernel`. -/
@[simp, grind =]
theorem inhomogeneousMarkovKernel_succ (K : ℕ → Kernel Θ Θ) (n : ℕ) :
    inhomogeneousMarkovKernel K (n + 1) = K n ∘ₖ inhomogeneousMarkovKernel K n := by rfl

/-- Any sequence of Markov kernels generates a Markov inhomogeneous transition kernel at every
time $n \in \mathbb{N}$. -/
theorem isMarkovKernel_inhomogeneousMarkovKernel (K : ℕ → Kernel Θ Θ)
    [∀ k, IsMarkovKernel (K k)] (n : ℕ) :
    IsMarkovKernel (inhomogeneousMarkovKernel K n) := by
  induction n with
  | zero => rw [inhomogeneousMarkovKernel_zero]; infer_instance
  | succ n ih => rw [inhomogeneousMarkovKernel_succ]; infer_instance

/-- Stage-$k$ simulated annealing Markov kernel: $N(k)$ iterations of the Metropolis–Hastings
kernel at temperature $T(k)$ with proposal density $q(T(k))$. -/
def saStageKernel (μ : Measure Θ) [SFinite μ] (f : Θ → ℝ) (q : ℝ → Θ → Θ → ℝ≥0∞)
    (T : ℕ → ℝ) (N : ℕ → ℕ) (k : ℕ) : Kernel Θ Θ :=
  mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f (T k) x)) (q (T k)) ^ (N k)

/-- Definitional unfolding of `ProbabilityTheory.saStageKernel`. -/
theorem saStageKernel_def (μ : Measure Θ) [SFinite μ] (f : Θ → ℝ) (q : ℝ → Θ → Θ → ℝ≥0∞)
    (T : ℕ → ℝ) (N : ℕ → ℕ) (k : ℕ) :
    saStageKernel μ f q T N k =
      mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f (T k) x)) (q (T k)) ^ (N k) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.saStageKernel`. -/
@[simp, grind =]
theorem saStageKernel_apply (μ : Measure Θ) [SFinite μ] (f : Θ → ℝ) (q : ℝ → Θ → Θ → ℝ≥0∞)
    (T : ℕ → ℝ) (N : ℕ → ℕ) (k : ℕ) (x : Θ) :
    saStageKernel μ f q T N k x =
      (mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f (T k) x))
        (q (T k)) ^ (N k)) x := by rfl

/-- Each stage kernel `ProbabilityTheory.saStageKernel` is a Markov kernel whenever $f$ is
measurable and $q(T(k))$ is a jointly measurable normalized proposal density. -/
theorem isMarkovKernel_saStageKernel (μ : Measure Θ) [SFinite μ] {f : Θ → ℝ} (hf : Measurable f)
    {q : ℝ → Θ → Θ → ℝ≥0∞} (T : ℕ → ℝ) (N : ℕ → ℕ) (k : ℕ)
    (hq : Measurable (Function.uncurry (q (T k))))
    (hprob : ∀ x, ∫⁻ y, q (T k) x y ∂μ = 1) :
    IsMarkovKernel (saStageKernel μ f q T N k) := by
  have : IsMarkovKernel
      (mhKernel μ (fun x ↦ ENNReal.ofReal (boltzmannUnnormDensity f (T k) x)) (q (T k))) :=
    isMarkovKernel_mhKernel μ (measurable_boltzmannUnnormDensity hf (T k)).ennreal_ofReal hq hprob
  rw [saStageKernel_def]
  infer_instance

/-- Quantitative sublevel-probability lower bound transferred via total-variation distance to
`ProbabilityTheory.boltzmannTempMeasure`: if $\mathrm{tvDist}(\nu, \pi_{f, T}) \le \delta$, then
$\pi_{f, T}(S) - \delta \le \nu(S)$. -/
theorem sublevel_prob_ge_of_tvDist_boltzmannTempMeasure {μ ν : Measure Θ} {f : Θ → ℝ} {T δ : ℝ}
    [IsFiniteMeasure ν] [IsFiniteMeasure (boltzmannTempMeasure μ f T)] {S : Set Θ}
    (hS : MeasurableSet S) (htv : tvDist ν (boltzmannTempMeasure μ f T) ≤ δ) :
    (boltzmannTempMeasure μ f T).real S - δ ≤ ν.real S := by
  have h := abs_measureReal_sub_le_tvDist (μ := ν) (ν := boltzmannTempMeasure μ f T) hS
  have hsub := (abs_sub_le_iff.mp h).2
  linarith

/-- Simulated annealing convergence on sublevel sets: if $T(k) > 0$, $T(k) \to 0$, and the
annealed law $\nu_k$ tracks the instantaneous Boltzmann measure in total variation
($\mathrm{tvDist}(\nu_k, \pi_{f, T(k)}) \to 0$), then $\nu_k(\{x : f(x) \le f_* + \varepsilon\})
\to 1$. -/
theorem tendsto_sublevel_one_of_tendsto_tvDist_boltzmannTempMeasure {μ : Measure Θ}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {f : Θ → ℝ} (hf : Measurable f)
    {fStar ε : ℝ} (hε : 0 < ε) (hmin : ∀ᵐ x ∂μ, fStar ≤ f x)
    (hpos : 0 < μ {x | f x ≤ fStar + ε / 2})
    {ν : ℕ → Measure Θ} [∀ k, IsProbabilityMeasure (ν k)] {T : ℕ → ℝ}
    (hT_pos : ∀ k, 0 < T k) (hT_zero : Tendsto T atTop (𝓝 0))
    (htv : Tendsto (fun k ↦ tvDist (ν k) (boltzmannTempMeasure μ f (T k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (ν k).real {x | f x ≤ fStar + ε}) atTop (𝓝 1) := by
  have hT_gt : Tendsto T atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨hT_zero, tendsto_principal.mpr (Eventually.of_forall hT_pos)⟩
  have hboltz : Tendsto (fun k ↦ (boltzmannTempMeasure μ f (T k)).real {x | f x ≤ fStar + ε})
      atTop (𝓝 1) :=
    (tendsto_boltzmannTempMeasure_sublevel_one hμ hf hε hmin hpos).comp hT_gt
  have hlow : Tendsto (fun k ↦ (boltzmannTempMeasure μ f (T k)).real {x | f x ≤ fStar + ε} -
      tvDist (ν k) (boltzmannTempMeasure μ f (T k))) atTop (𝓝 1) := by
    simpa using hboltz.sub htv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have : IsProbabilityMeasure (boltzmannTempMeasure μ f (T k)) :=
      isProbabilityMeasure_boltzmannTempMeasure_of_bddBelow hμ hf (hT_pos k) hmin
    exact sublevel_prob_ge_of_tvDist_boltzmannTempMeasure (measurableSet_sublevel hf _) le_rfl
  · refine Eventually.of_forall fun k ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ

end InhomogeneousSA

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: on $[0, 1] \subseteq \mathbb{R}$ equipped with restricted Lebesgue
measure and potential $f(x) = x^2$, the global minimum occurs at $x_* = 0$ and the Boltzmann
measure concentrates on $\{x : x^2 \le \varepsilon\}$ as $T \to 0^+$. -/
theorem boltzmannTempMeasure_Icc_sq_concentration_witness :
    let μX : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    IsMinOn f (Icc 0 1) 0 ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun T ↦ (boltzmannTempMeasure μX f T).real {x | f x ≤ f 0 + ε})
          (𝓝[>] 0) (𝓝 1) := by
  intro μX f
  have hXm : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hXopen : ∀ U : Set ℝ, IsOpen U → (U ∩ Icc (0 : ℝ) 1).Nonempty →
      0 < volume (U ∩ Icc (0 : ℝ) 1) := fun U hU ⟨y, hyU, hy0, hy1⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    let δ : ℝ := min (1 / 2) (r / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hr)
    by_cases hy_half : y ≤ 1 / 2
    · have hsub : Ico y (y + δ) ⊆ U ∩ Icc (0 : ℝ) 1 := fun z ⟨hz1, hz2⟩ ↦ by
        refine ⟨hball ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz1)]
          linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
        · exact hy0.trans hz1
        · linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
      have hvol : 0 < volume (Ico y (y + δ)) := by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    · have hsub : Ioc (y - δ) y ⊆ U ∩ Icc (0 : ℝ) 1 := fun z ⟨hz1, hz2⟩ ↦ by
        refine ⟨hball ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz2), neg_sub]
          linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
        · linarith [not_le.mp hy_half, min_le_left (1 / 2 : ℝ) (r / 2)]
        · exact hz2.trans hy1
      have hvol : 0 < volume (Ioc (y - δ) y) := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hfc : ContinuousOn f (Icc 0 1) := (continuous_pow 2).continuousOn
  have hfm : Measurable f := measurable_id.pow_const 2
  have hmin : IsMinOn f (Icc 0 1) 0 := fun x _ ↦ by
    dsimp [f]; rw [zero_pow two_ne_zero]; exact sq_nonneg x
  refine ⟨hmin, fun {ε} hε ↦ ?_⟩
  have hmin_ae : ∀ᵐ x ∂μX, f 0 ≤ f x := by
    rw [ae_restrict_iff' hXm]
    exact ae_of_all volume fun x hx ↦ hmin hx
  have hμ_ne : μX ≠ 0 := by
    intro h0
    have h1 : μX univ = 0 := by simp [h0]
    rw [Measure.restrict_apply' hXm, univ_inter, Real.volume_Icc] at h1
    norm_num at h1
  have : IsFiniteMeasure μX := ⟨by simp [μX]⟩
  have hpos_half : 0 < μX {x | f x ≤ f 0 + ε / 2} := by
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨U, hU_open, hxU, hUX⟩ :=
      isOpen_inter_sublevel_of_continuousOn hfc h0mem (half_pos hε)
    have hsub : U ∩ Icc (0 : ℝ) 1 ⊆ {x | f x ≤ f 0 + ε / 2} ∩ Icc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨hUX hx, hx.2⟩
    calc (0 : ℝ≥0∞) < volume (U ∩ Icc (0 : ℝ) 1) :=
        hXopen U hU_open ⟨0, hxU, h0mem⟩
      _ ≤ volume ({x | f x ≤ f 0 + ε / 2} ∩ Icc (0 : ℝ) 1) := measure_mono hsub
      _ = μX {x | f x ≤ f 0 + ε / 2} := by rw [Measure.restrict_apply' hXm]
  exact tendsto_boltzmannTempMeasure_sublevel_one hμ_ne hfm hε hmin_ae hpos_half

/-- **Sharpness witness**: sublevel concentration fails when
$\mu(\{x : f(x) \le f_* + \varepsilon\}) = 0$; for $\mu = \delta_1$, $f(x) = x$, $f_* = 0$, and
$\varepsilon = 1/2$, we have $f_* \le f$ $\mu$-a.e., yet $\pi_{f, T}(\{x : f(x) \le 1/2\}) = 0$
for every $T > 0$. -/
theorem not_tendsto_boltzmannTempMeasure_dirac_sublevel_one :
    let μ : Measure ℝ := Measure.dirac 1
    let f : ℝ → ℝ := id
    (∀ᵐ x ∂μ, (0 : ℝ) ≤ f x) ∧
      (∀ T : ℝ, 0 < T → (boltzmannTempMeasure μ f T).real {x | f x ≤ (0 : ℝ) + 1 / 2} = 0) ∧
      ¬ Tendsto (fun T ↦ (boltzmannTempMeasure μ f T).real {x | f x ≤ (0 : ℝ) + 1 / 2})
        (𝓝[>] 0) (𝓝 1) := by
  intro μ f
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ f x := by
    rw [ae_dirac_iff (measurableSet_le measurable_const measurable_id)]
    norm_num [f]
  have hzero : ∀ T : ℝ, 0 < T →
      (boltzmannTempMeasure μ f T).real {x | f x ≤ (0 : ℝ) + 1 / 2} = 0 := fun T _ ↦ by
    have hS : MeasurableSet {x : ℝ | f x ≤ (0 : ℝ) + 1 / 2} :=
      measurableSet_le measurable_id measurable_const
    have hnot : ¬ (1 : ℝ) ∈ {x : ℝ | f x ≤ (0 : ℝ) + 1 / 2} := by norm_num [f]
    have hnot' : ¬ f 1 ≤ (2 : ℝ)⁻¹ := by simpa [f] using hnot
    rw [boltzmannTempMeasure_real_apply μ f T hS, setLIntegral_dirac _ _]
    simp [hnot']
  refine ⟨hae, hzero, fun htend ↦ ?_⟩
  have h0 : Tendsto (fun T : ℝ ↦ (boltzmannTempMeasure μ f T).real {x | f x ≤ (0 : ℝ) + 1 / 2})
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun T hT ↦
      (hzero T hT).symm))
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 htend
  norm_num at h01

end Witnesses

end ProbabilityTheory

end
