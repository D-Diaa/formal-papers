module

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.StochasticOrder

/-!
# Laplace Transform Order, MGF Order, Likelihood Ratio Bridges, and Single-Crossing Comparisons

Stochastic transform and density orderings for real-valued laws on `(ℝ, ℬ(ℝ))`, complementing
`PaperLib.Probability.Coupling.StochasticOrder`:

1. **Laplace transform order** (`ProbabilityTheory.LaplaceOrder`): `μ ≤_L ν` for almost surely
   nonnegative measures `μ, ν` when `∫ exp (-(γ * y)) ∂ν ≤ ∫ exp (-(γ * x)) ∂μ` for all
   `γ ≥ 0`, together with reflexivity, transitivity, antisymmetry via Laplace determinacy, closure
   under nonnegative shifts, nonnegative dilations, and convolution, and implication from
   first-order stochastic dominance (`IsStochasticallyDominated` / `∀ t, cdf ν t ≤ cdf μ t`).
2. **Moment generating function order** (`ProbabilityTheory.MgfOrder`): `μ ≤_mgf ν` when
   integrability of `y ↦ exp (γ * y)` under `ν` entails integrability under `μ` and
   `∫ exp (γ * x) ∂μ ≤ ∫ exp (γ * y) ∂ν` for all `γ ≥ 0`, its `ℝ≥0∞` lower-integral equivalence,
   reflexivity, transitivity, closure under translations, nonnegative dilations, and convolution,
   and implication from first-order stochastic dominance.
3. **Likelihood-ratio order bridges** (`ProbabilityTheory.IsLikelihoodRatioDominated`): ratio-
   monotonicity equivalences on supports, zero-compatibility transitivity, lower/upper-ray
   integral inequalities for equal-mass integrable densities, and lifting from `volume.withDensity`
   probability densities to `cdf` dominance, `LaplaceOrder`, and `MgfOrder`.
4. **Single-crossing density comparison** (`ProbabilityTheory.integral_mul_le_of_singleCrossing`,
   `ProbabilityTheory.setIntegral_Ioi_mul_le_of_singleCrossing`): if `f` and `g` have equal total
   integral and cross once at `c` (`g ≤ f` below `c`, `f ≤ g` above `c`), then integrating against
   any monotone (resp. antitone) observable preserves (resp. reverses) the integral inequality,
   both globally on `ℝ` and on the positive half-line `Ioi 0`.
5. **Hamdi's identity** (`Real.log_one_add_eq_integral`,
   `ProbabilityTheory.LaplaceOrder.integral_log_one_add_le`): the Frullani integral identity
   `log (1 + x) = ∫ t in Ioi 0, (1 - exp (-t * x)) * exp (-t) / t` for `x ≥ 0`, yielding
   `∫ log (1 + x) ∂μ ≤ ∫ log (1 + y) ∂ν` whenever `LaplaceOrder μ ν`.
6. **Exponential-law benchmarks**: `expMeasure r₁` precedes `expMeasure r₂` for `0 < r₂ ≤ r₁`
   (specifically `expMeasure 2` vs `expMeasure 1`) in likelihood-ratio dominance, CDF dominance,
   Laplace order, MGF order, and `log (1 + x)` expectation, with strict non-symmetry witnesses.

## Main declarations

* `ProbabilityTheory.LaplaceOrder`, `ProbabilityTheory.laplaceOrder_def`,
  `ProbabilityTheory.laplaceOrder_iff`, `ProbabilityTheory.LaplaceOrder.refl`,
  `ProbabilityTheory.LaplaceOrder.trans`, `ProbabilityTheory.LaplaceOrder.antisymm`,
  `ProbabilityTheory.LaplaceOrder.of_cdf_le`,
  `ProbabilityTheory.LaplaceOrder.of_isStochasticallyDominated`,
  `ProbabilityTheory.LaplaceOrder.conv`, `ProbabilityTheory.LaplaceOrder.map_add_const`,
  `ProbabilityTheory.LaplaceOrder.map_const_mul`.
* `ProbabilityTheory.MgfOrder`, `ProbabilityTheory.mgfOrder_def`, `ProbabilityTheory.mgfOrder_iff`,
  `ProbabilityTheory.mgfOrder_iff_forall_lintegral_le`, `ProbabilityTheory.MgfOrder.refl`,
  `ProbabilityTheory.MgfOrder.trans`, `ProbabilityTheory.MgfOrder.of_cdf_le`,
  `ProbabilityTheory.MgfOrder.of_isStochasticallyDominated`, `ProbabilityTheory.MgfOrder.conv`,
  `ProbabilityTheory.MgfOrder.map_add_const`, `ProbabilityTheory.MgfOrder.map_const_mul`.
* `ProbabilityTheory.IsLikelihoodRatioDominated.trans_of_zero_imp`,
  `ProbabilityTheory.isLikelihoodRatioDominated_iff_monotoneOn_div`,
  `ProbabilityTheory.isLikelihoodRatioDominated_iff_monotoneOn_div_common`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.setIntegral_Iic_le`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.setIntegral_Ioi_le`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.cdf_le_of_withDensity`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.laplaceOrder_of_withDensity`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.mgfOrder_of_withDensity`.
* `ProbabilityTheory.integral_mul_le_of_singleCrossing_on`,
  `ProbabilityTheory.integral_mul_le_of_singleCrossing`,
  `ProbabilityTheory.integral_mul_le_of_singleCrossing_antitone`,
  `ProbabilityTheory.setIntegral_Ioi_mul_le_of_singleCrossing`,
  `ProbabilityTheory.setIntegral_Ioi_mul_le_of_singleCrossing_antitone`.
* `Real.integrableOn_hamdiKernel_Ioi`, `Real.log_one_add_eq_integral`,
  `ProbabilityTheory.lintegral_ofReal_log_one_add_eq`,
  `ProbabilityTheory.LaplaceOrder.lintegral_ofReal_log_one_add_le`,
  `ProbabilityTheory.LaplaceOrder.integrable_log_one_add`,
  `ProbabilityTheory.LaplaceOrder.integral_log_one_add_le`.
* `ProbabilityTheory.isLikelihoodRatioDominated_exponentialPDFReal_of_le`,
  `ProbabilityTheory.cdf_expMeasure_le_of_le`, `ProbabilityTheory.laplaceOrder_expMeasure`,
  `ProbabilityTheory.mgfOrder_expMeasure`,
  `ProbabilityTheory.integrable_log_one_add_expMeasure`,
  `ProbabilityTheory.integral_log_one_add_expMeasure_le`,
  `ProbabilityTheory.cdf_expMeasure_one_le_two`,
  `ProbabilityTheory.laplaceOrder_expMeasure_two_one`,
  `ProbabilityTheory.mgfOrder_expMeasure_two_one`,
  `ProbabilityTheory.integral_log_one_add_expMeasure_two_le_one`,
  `ProbabilityTheory.not_laplaceOrder_expMeasure_one_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Laplace Transform Order on `Measure ℝ` -/

section LaplaceOrder

/-- A measure `μ` on `ℝ` precedes `ν` in the **Laplace transform order** (`μ ≤_L ν`) if both
measures are almost surely nonnegative and `∫ exp (-(γ * y)) ∂ν ≤ ∫ exp (-(γ * x)) ∂μ` for
every `γ ≥ 0`. -/
def LaplaceOrder (μ ν : Measure ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
    ∀ γ : ℝ, 0 ≤ γ → ∫ y, Real.exp (-(γ * y)) ∂ν ≤ ∫ x, Real.exp (-(γ * x)) ∂μ

/-- Definitional unfolding of `LaplaceOrder`. -/
theorem laplaceOrder_def (μ ν : Measure ℝ) :
    LaplaceOrder μ ν =
      ((∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
        ∀ γ : ℝ, 0 ≤ γ → ∫ y, Real.exp (-(γ * y)) ∂ν ≤ ∫ x, Real.exp (-(γ * x)) ∂μ) := by
  rfl

/-- Defining characterization of `LaplaceOrder`. -/
@[simp, grind =]
theorem laplaceOrder_iff {μ ν : Measure ℝ} :
    LaplaceOrder μ ν ↔
      (∀ᵐ x ∂μ, 0 ≤ x) ∧ (∀ᵐ y ∂ν, 0 ≤ y) ∧
        ∀ γ : ℝ, 0 ≤ γ → ∫ y, Real.exp (-(γ * y)) ∂ν ≤ ∫ x, Real.exp (-(γ * x)) ∂μ := by
  rfl

/-- Under `LaplaceOrder μ ν`, the left measure `μ` is almost surely nonnegative. -/
theorem LaplaceOrder.ae_nonneg_left {μ ν : Measure ℝ} (h : LaplaceOrder μ ν) :
    ∀ᵐ x ∂μ, 0 ≤ x := h.1

/-- Under `LaplaceOrder μ ν`, the right measure `ν` is almost surely nonnegative. -/
theorem LaplaceOrder.ae_nonneg_right {μ ν : Measure ℝ} (h : LaplaceOrder μ ν) :
    ∀ᵐ y ∂ν, 0 ≤ y := h.2.1

/-- Laplace transform comparison extracted from `LaplaceOrder μ ν`. -/
theorem LaplaceOrder.integral_exp_neg_mul_le {μ ν : Measure ℝ} (h : LaplaceOrder μ ν)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ y, Real.exp (-(γ * y)) ∂ν ≤ ∫ x, Real.exp (-(γ * x)) ∂μ :=
  h.2.2 γ hγ

/-- Laplace transform comparison in `exp (-γ * x)` form. -/
theorem LaplaceOrder.integral_exp_neg_le {μ ν : Measure ℝ} (h : LaplaceOrder μ ν)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ y, Real.exp (-γ * y) ∂ν ≤ ∫ x, Real.exp (-γ * x) ∂μ := by
  simpa only [neg_mul] using h.integral_exp_neg_mul_le hγ

/-- For any finite measure `μ` supported almost everywhere on `[0, ∞)` and any `γ ≥ 0`, the
Laplace kernel `x ↦ Real.exp (-(γ * x))` is `μ`-integrable. -/
theorem LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ Real.exp (-(γ * x))) μ := by
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
    1 ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hγ hx)

/-- Extended-real Laplace transform comparison under `LaplaceOrder μ ν` for finite measures. -/
theorem LaplaceOrder.lintegral_exp_neg_mul_le {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : LaplaceOrder μ ν) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(γ * y))) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(γ * x))) ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg h.ae_nonneg_right hγ)
      (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal
      (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg h.ae_nonneg_left hγ)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (h.integral_exp_neg_mul_le hγ)

/-- `LaplaceOrder` is reflexive on almost surely nonnegative measures. -/
protected theorem LaplaceOrder.refl {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    LaplaceOrder μ μ :=
  ⟨hμ, hμ, fun _ _ ↦ le_rfl⟩

/-- `LaplaceOrder` is transitive. -/
protected theorem LaplaceOrder.trans {μ ν ρ : Measure ℝ}
    (h₁ : LaplaceOrder μ ν) (h₂ : LaplaceOrder ν ρ) : LaplaceOrder μ ρ :=
  ⟨h₁.ae_nonneg_left, h₂.ae_nonneg_right,
    fun _ hγ ↦ (h₂.integral_exp_neg_mul_le hγ).trans (h₁.integral_exp_neg_mul_le hγ)⟩

/-- **Antisymmetry of `LaplaceOrder` on finite measures.** Two finite measures supported almost
everywhere on `[0, ∞)` that precede each other in `LaplaceOrder` are equal. -/
protected theorem LaplaceOrder.antisymm {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : LaplaceOrder μ ν) (h₂ : LaplaceOrder ν μ) : μ = ν := by
  have hpush_eq : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hint_eq : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 ≤ x) →
        ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(ρ.map Real.toNNReal) =
          ∫ x : ℝ, Real.exp (-(t * x)) ∂ρ := fun ρ hρ ↦ by
      rw [integral_map (f := fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)))
        measurable_real_toNNReal.aemeasurable
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable)]
      refine integral_congr_ae (hρ.mono fun x hx ↦ ?_)
      simp only [Real.coe_toNNReal x hx, neg_mul]
    rw [hint_eq μ h₁.ae_nonneg_left, hint_eq ν h₁.ae_nonneg_right]
    exact le_antisymm (h₂.integral_exp_neg_mul_le ht) (h₁.integral_exp_neg_mul_le ht)
  have hpull_eq : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 ≤ x) →
      (ρ.map Real.toNNReal).map (fun x : ℝ≥0 ↦ (x : ℝ)) = ρ := fun ρ hρ ↦ by
    have hcoe_meas : Measurable (fun x : ℝ≥0 ↦ (x : ℝ)) := measurable_subtype_coe
    rw [Measure.map_map hcoe_meas measurable_real_toNNReal]
    calc ρ.map ((fun x : ℝ≥0 ↦ (x : ℝ)) ∘ Real.toNNReal)
        = ρ.map id := Measure.map_congr (hρ.mono fun x hx ↦ Real.coe_toNNReal x hx)
      _ = ρ := Measure.map_id
  rw [← hpull_eq μ h₁.ae_nonneg_left, ← hpull_eq ν h₁.ae_nonneg_right, hpush_eq]

/-- **Stochastic dominance implies Laplace transform order.** If `μ` and `ν` are probability
measures supported almost everywhere on `[0, ∞)` satisfying `∀ t, cdf ν t ≤ cdf μ t`, then
`LaplaceOrder μ ν`. -/
theorem LaplaceOrder.of_cdf_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ y ∂ν, 0 ≤ y)
    (hcdf : ∀ t : ℝ, cdf ν t ≤ cdf μ t) : LaplaceOrder μ ν := by
  refine ⟨hμ, hν, fun γ hγ ↦ ?_⟩
  let π := μ.quantileCoupling ν
  have hπ : TauCeti.IsCoupling π μ ν := μ.isCoupling_quantileCoupling ν
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hle : ∀ᵐ z ∂π, z.1 ≤ z.2 := μ.ae_fst_le_snd_quantileCoupling ν hcdf
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(γ * z.1))) π :=
    hπ.measurePreserving_fst.integrable_comp_of_integrable
      (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hμ hγ)
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-(γ * z.2))) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable
      (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hν hγ)
  have haesm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(γ * x))) (π.map Prod.fst) := by
    rw [hπ.measurePreserving_fst.map_eq]
    exact (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hμ hγ).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(γ * y))) (π.map Prod.snd) := by
    rw [hπ.measurePreserving_snd.map_eq]
    exact (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hν hγ).aestronglyMeasurable
  have hmono_ae : (fun z : ℝ × ℝ ↦ Real.exp (-(γ * z.2))) ≤ᵐ[π]
      fun z : ℝ × ℝ ↦ Real.exp (-(γ * z.1)) := by
    filter_upwards [hle] with z hz
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hγ))
  calc ∫ y, Real.exp (-(γ * y)) ∂ν
      = ∫ y, Real.exp (-(γ * y)) ∂(π.map Prod.snd) := by rw [hπ.measurePreserving_snd.map_eq]
    _ = ∫ z : ℝ × ℝ, Real.exp (-(γ * z.2)) ∂π :=
        integral_map measurable_snd.aemeasurable haesm2
    _ ≤ ∫ z : ℝ × ℝ, Real.exp (-(γ * z.1)) ∂π :=
        integral_mono_ae hint_snd hint_fst hmono_ae
    _ = ∫ x, Real.exp (-(γ * x)) ∂(π.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable haesm).symm
    _ = ∫ x, Real.exp (-(γ * x)) ∂μ := by rw [hπ.measurePreserving_fst.map_eq]

/-- First-order stochastic dominance (`IsStochasticallyDominated μ ν`) for almost surely
nonnegative probability measures on `ℝ` implies `LaplaceOrder μ ν`. -/
theorem LaplaceOrder.of_isStochasticallyDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ y ∂ν, 0 ≤ y)
    (hst : IsStochasticallyDominated μ ν) : LaplaceOrder μ ν :=
  LaplaceOrder.of_cdf_le hμ hν ((isStochasticallyDominated_iff_cdf_le μ ν).1 hst)

/-- Nonnegative deterministic shifts preserve `LaplaceOrder`. -/
protected theorem LaplaceOrder.map_add_const {μ ν : Measure ℝ} (h : LaplaceOrder μ ν)
    {c : ℝ} (hc : 0 ≤ c) : LaplaceOrder (μ.map (· + c)) (ν.map (· + c)) := by
  have hae_add : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 ≤ x) → ∀ᵐ x ∂(ρ.map (· + c)), 0 ≤ x := by
    intro ρ hρ
    rw [ae_map_iff (measurable_add_const c).aemeasurable measurableSet_Ici]
    exact hρ.mono fun x hx ↦ add_nonneg hx hc
  refine ⟨hae_add μ h.ae_nonneg_left, hae_add ν h.ae_nonneg_right, fun γ hγ ↦ ?_⟩
  have hmeas : ∀ ρ : Measure ℝ,
      AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(γ * x))) (ρ.map (· + c)) := fun _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  rw [integral_map (measurable_add_const c).aemeasurable (hmeas ν),
    integral_map (measurable_add_const c).aemeasurable (hmeas μ)]
  have hfact : ∀ ρ : Measure ℝ,
      ∫ x, Real.exp (-(γ * (x + c))) ∂ρ = Real.exp (-(γ * c)) * ∫ x, Real.exp (-(γ * x)) ∂ρ :=
    fun ρ ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [← Real.exp_add]
      congr 1
      ring
  rw [hfact ν, hfact μ]
  exact mul_le_mul_of_nonneg_left (h.integral_exp_neg_mul_le hγ) (Real.exp_pos _).le

/-- Nonnegative dilations preserve `LaplaceOrder`. -/
protected theorem LaplaceOrder.map_const_mul {μ ν : Measure ℝ} (h : LaplaceOrder μ ν)
    {c : ℝ} (hc : 0 ≤ c) : LaplaceOrder (μ.map (c * ·)) (ν.map (c * ·)) := by
  have hae_mul : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 ≤ x) → ∀ᵐ x ∂(ρ.map (c * ·)), 0 ≤ x := by
    intro ρ hρ
    rw [ae_map_iff (measurable_const_mul c).aemeasurable measurableSet_Ici]
    exact hρ.mono fun x hx ↦ mul_nonneg hc hx
  refine ⟨hae_mul μ h.ae_nonneg_left, hae_mul ν h.ae_nonneg_right, fun γ hγ ↦ ?_⟩
  have hmeas : ∀ ρ : Measure ℝ,
      AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(γ * x))) (ρ.map (c * ·)) := fun _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  rw [integral_map (measurable_const_mul c).aemeasurable (hmeas ν),
    integral_map (measurable_const_mul c).aemeasurable (hmeas μ)]
  have hrewrite : ∀ x : ℝ, Real.exp (-(γ * (c * x))) = Real.exp (-((γ * c) * x)) := fun x ↦ by
    congr 1; ring
  simp_rw [hrewrite]
  exact h.integral_exp_neg_mul_le (mul_nonneg hγ hc)

private lemma ae_nonneg_conv {μ₁ μ₂ : Measure ℝ} [SFinite μ₂]
    (h₁ : ∀ᵐ x ∂μ₁, 0 ≤ x) (h₂ : ∀ᵐ y ∂μ₂, 0 ≤ y) : ∀ᵐ z ∂(μ₁ ∗ μ₂), 0 ≤ z := by
  rw [Measure.conv, ae_map_iff measurable_add.aemeasurable measurableSet_Ici,
    Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_add)]
  exact h₁.mono fun x hx ↦ h₂.mono fun y hy ↦ add_nonneg hx hy

/-- Independent convolution preserves `LaplaceOrder` for finite measures. -/
protected theorem LaplaceOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h₁ : LaplaceOrder μ₁ ν₁) (h₂ : LaplaceOrder μ₂ ν₂) :
    LaplaceOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  refine ⟨ae_nonneg_conv h₁.ae_nonneg_left h₂.ae_nonneg_left,
    ae_nonneg_conv h₁.ae_nonneg_right h₂.ae_nonneg_right, fun γ hγ ↦ ?_⟩
  have hconv_eq : ∀ ρ₁ ρ₂ : Measure ℝ, [IsFiniteMeasure ρ₁] → [IsFiniteMeasure ρ₂] →
      (∀ᵐ x ∂ρ₁, 0 ≤ x) → (∀ᵐ y ∂ρ₂, 0 ≤ y) →
      ∫ z, Real.exp (-(γ * z)) ∂(ρ₁ ∗ ρ₂) =
        (∫ x, Real.exp (-(γ * x)) ∂ρ₁) * (∫ y, Real.exp (-(γ * y)) ∂ρ₂) := by
    intro ρ₁ ρ₂ _ _ _ _
    have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (-(γ * z))) (ρ₁ ∗ ρ₂) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
    rw [Measure.conv, integral_map measurable_add.aemeasurable hmeas]
    have hprod_eq : (fun p : ℝ × ℝ ↦ Real.exp (-(γ * (p.1 + p.2)))) =
        fun p : ℝ × ℝ ↦ Real.exp (-(γ * p.1)) * Real.exp (-(γ * p.2)) := by
      ext p
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [hprod_eq]
    exact integral_prod_mul (fun x ↦ Real.exp (-(γ * x))) (fun y ↦ Real.exp (-(γ * y)))
  rw [hconv_eq ν₁ ν₂ h₁.ae_nonneg_right h₂.ae_nonneg_right,
    hconv_eq μ₁ μ₂ h₁.ae_nonneg_left h₂.ae_nonneg_left]
  exact mul_le_mul (h₁.integral_exp_neg_mul_le hγ) (h₂.integral_exp_neg_mul_le hγ)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- Ordered nonnegative points `0 ≤ a ≤ b` induce
`LaplaceOrder (Measure.dirac a) (Measure.dirac b)`. -/
theorem laplaceOrder_dirac_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    LaplaceOrder (Measure.dirac a) (Measure.dirac b) := by
  refine ⟨by simp [ha], by simp [ha.trans hab], fun γ hγ ↦ ?_⟩
  simp only [integral_dirac]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hab hγ))

end LaplaceOrder

/-! ### 2. Moment Generating Function Order on `Measure ℝ` -/

section MgfOrder

/-- A measure `μ` on `ℝ` precedes `ν` in the **moment generating function order** (`μ ≤_mgf ν`) if
for every `γ ≥ 0` such that `y ↦ exp (γ * y)` is `ν`-integrable, `x ↦ exp (γ * x)` is
`μ`-integrable and `∫ exp (γ * x) ∂μ ≤ ∫ exp (γ * y) ∂ν`. -/
def MgfOrder (μ ν : Measure ℝ) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → Integrable (fun y ↦ Real.exp (γ * y)) ν →
    Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
      ∫ x, Real.exp (γ * x) ∂μ ≤ ∫ y, Real.exp (γ * y) ∂ν

/-- Definitional unfolding of `MgfOrder`. -/
theorem mgfOrder_def (μ ν : Measure ℝ) :
    MgfOrder μ ν =
      (∀ γ : ℝ, 0 ≤ γ → Integrable (fun y ↦ Real.exp (γ * y)) ν →
        Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
          ∫ x, Real.exp (γ * x) ∂μ ≤ ∫ y, Real.exp (γ * y) ∂ν) := by
  rfl

/-- Defining characterization of `MgfOrder`. -/
@[simp, grind =]
theorem mgfOrder_iff {μ ν : Measure ℝ} :
    MgfOrder μ ν ↔
      ∀ γ : ℝ, 0 ≤ γ → Integrable (fun y ↦ Real.exp (γ * y)) ν →
        Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
          ∫ x, Real.exp (γ * x) ∂μ ≤ ∫ y, Real.exp (γ * y) ∂ν := by
  rfl

/-- Integrability inheritance from right to left under `MgfOrder`. -/
theorem MgfOrder.integrable_left {μ ν : Measure ℝ} (h : MgfOrder μ ν)
    {γ : ℝ} (hγ : 0 ≤ γ) (hν : Integrable (fun y ↦ Real.exp (γ * y)) ν) :
    Integrable (fun x ↦ Real.exp (γ * x)) μ :=
  (h γ hγ hν).1

/-- MGF inequality extracted from `MgfOrder`. -/
theorem MgfOrder.integral_exp_mul_le {μ ν : Measure ℝ} (h : MgfOrder μ ν)
    {γ : ℝ} (hγ : 0 ≤ γ) (hν : Integrable (fun y ↦ Real.exp (γ * y)) ν) :
    ∫ x, Real.exp (γ * x) ∂μ ≤ ∫ y, Real.exp (γ * y) ∂ν :=
  (h γ hγ hν).2

/-- Extended-real lower-integral characterization of `MgfOrder`. -/
theorem mgfOrder_iff_forall_lintegral_le {μ ν : Measure ℝ} :
    MgfOrder μ ν ↔
      ∀ γ : ℝ, 0 ≤ γ →
        ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂μ ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y)) ∂ν := by
  have haesm : ∀ (ρ : Measure ℝ) (γ : ℝ),
      AEStronglyMeasurable (fun x ↦ Real.exp (γ * x)) ρ := fun ρ γ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  constructor
  · intro h γ hγ
    by_cases hν : Integrable (fun y ↦ Real.exp (γ * y)) ν
    · obtain ⟨hμ, hle⟩ := h γ hγ hν
      rw [← ofReal_integral_eq_lintegral_ofReal hμ (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ← ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hle
    · have htop : ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y)) ∂ν = ⊤ := by
        by_contra hne
        exact hν ⟨haesm ν γ, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
          (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.2 hne)⟩
      rw [htop]
      exact le_top
  · intro h γ hγ hν
    have hfin_ν : ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y)) ∂ν < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).1 hν.2
    have hfin_μ : ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂μ < ⊤ := (h γ hγ).trans_lt hfin_ν
    have hμ : Integrable (fun x ↦ Real.exp (γ * x)) μ :=
      ⟨haesm μ γ, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).2 hfin_μ⟩
    refine ⟨hμ, ?_⟩
    have hofReal := h γ hγ
    rw [← ofReal_integral_eq_lintegral_ofReal hμ (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun _ ↦ (Real.exp_pos _).le)] at hofReal
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).1 hofReal

/-- `MgfOrder` is reflexive. -/
protected theorem MgfOrder.refl (μ : Measure ℝ) : MgfOrder μ μ :=
  fun _ _ hμ ↦ ⟨hμ, le_rfl⟩

/-- `MgfOrder` is transitive. -/
protected theorem MgfOrder.trans {μ ν ρ : Measure ℝ}
    (h₁ : MgfOrder μ ν) (h₂ : MgfOrder ν ρ) : MgfOrder μ ρ := by
  intro γ hγ hρ
  obtain ⟨hν, hνρ⟩ := h₂ γ hγ hρ
  obtain ⟨hμ, hμν⟩ := h₁ γ hγ hν
  exact ⟨hμ, hμν.trans hνρ⟩

/-- **Stochastic dominance implies MGF order.** For any Borel probability measures `μ` and `ν` on
`ℝ` with `∀ t, cdf ν t ≤ cdf μ t`, `MgfOrder μ ν` holds. -/
theorem MgfOrder.of_cdf_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hcdf : ∀ t : ℝ, cdf ν t ≤ cdf μ t) : MgfOrder μ ν := by
  intro γ hγ hν
  let π := μ.quantileCoupling ν
  have hπ : TauCeti.IsCoupling π μ ν := μ.isCoupling_quantileCoupling ν
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hle : ∀ᵐ z ∂π, z.1 ≤ z.2 := μ.ae_fst_le_snd_quantileCoupling ν hcdf
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ Real.exp (γ * z.2)) π :=
    hπ.measurePreserving_snd.integrable_comp_of_integrable hν
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ Real.exp (γ * z.1)) π := by
    refine hint_snd.mono' ((Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).aestronglyMeasurable) ?_
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hγ)
  have haesm1 : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (γ * x)) (π.map Prod.fst) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (γ * y)) (π.map Prod.snd) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hμ : Integrable (fun x ↦ Real.exp (γ * x)) μ := by
    rw [← hπ.measurePreserving_fst.map_eq]
    exact (integrable_map_measure haesm1 measurable_fst.aemeasurable).2 hint_fst
  refine ⟨hμ, ?_⟩
  calc ∫ x, Real.exp (γ * x) ∂μ
      = ∫ x, Real.exp (γ * x) ∂(π.map Prod.fst) := by rw [hπ.measurePreserving_fst.map_eq]
    _ = ∫ z : ℝ × ℝ, Real.exp (γ * z.1) ∂π :=
        integral_map measurable_fst.aemeasurable haesm1
    _ ≤ ∫ z : ℝ × ℝ, Real.exp (γ * z.2) ∂π := by
        refine integral_mono_ae hint_fst hint_snd ?_
        filter_upwards [hle] with z hz
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hγ)
    _ = ∫ y, Real.exp (γ * y) ∂(π.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable haesm2).symm
    _ = ∫ y, Real.exp (γ * y) ∂ν := by rw [hπ.measurePreserving_snd.map_eq]

/-- First-order stochastic dominance (`IsStochasticallyDominated μ ν`) for probability measures on
`ℝ` implies `MgfOrder μ ν`. -/
theorem MgfOrder.of_isStochasticallyDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hst : IsStochasticallyDominated μ ν) : MgfOrder μ ν :=
  MgfOrder.of_cdf_le ((isStochasticallyDominated_iff_cdf_le μ ν).1 hst)

/-- Arbitrary real translations preserve `MgfOrder`. -/
protected theorem MgfOrder.map_add_const {μ ν : Measure ℝ} (h : MgfOrder μ ν) (c : ℝ) :
    MgfOrder (μ.map (· + c)) (ν.map (· + c)) := by
  rw [mgfOrder_iff_forall_lintegral_le] at h ⊢
  intro γ hγ
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (γ * x)) := by fun_prop
  rw [lintegral_map hmeas (measurable_add_const c), lintegral_map hmeas (measurable_add_const c)]
  have hsplit : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (γ * (x + c))) =
        ENNReal.ofReal (Real.exp (γ * c)) * ENNReal.ofReal (Real.exp (γ * x)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hsplit, lintegral_const_mul _ hmeas]
  exact mul_le_mul_right (h γ hγ) _

/-- Nonnegative dilations preserve `MgfOrder`. -/
protected theorem MgfOrder.map_const_mul {μ ν : Measure ℝ} (h : MgfOrder μ ν)
    {c : ℝ} (hc : 0 ≤ c) : MgfOrder (μ.map (c * ·)) (ν.map (c * ·)) := by
  rw [mgfOrder_iff_forall_lintegral_le] at h ⊢
  intro γ hγ
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (γ * x)) := by fun_prop
  rw [lintegral_map hmeas (measurable_const_mul c), lintegral_map hmeas (measurable_const_mul c)]
  have hrewrite : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (γ * (c * x))) = ENNReal.ofReal (Real.exp ((γ * c) * x)) :=
    fun x ↦ by congr 2; ring
  simp_rw [hrewrite]
  exact h (γ * c) (mul_nonneg hγ hc)

/-- Independent convolution preserves `MgfOrder` for `SFinite` measures. -/
protected theorem MgfOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂]
    (h₁ : MgfOrder μ₁ ν₁) (h₂ : MgfOrder μ₂ ν₂) :
    MgfOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  rw [mgfOrder_iff_forall_lintegral_le] at h₁ h₂ ⊢
  intro γ hγ
  have hconv_eq : ∀ ρ₁ ρ₂ : Measure ℝ, [SFinite ρ₁] → [SFinite ρ₂] →
      ∫⁻ z, ENNReal.ofReal (Real.exp (γ * z)) ∂(ρ₁ ∗ ρ₂) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂ρ₁) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (γ * y)) ∂ρ₂) := by
    intro ρ₁ ρ₂ _ _
    have hmeas : Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (γ * z)) := by fun_prop
    rw [Measure.conv, lintegral_map hmeas measurable_add]
    have hprod_eq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (γ * (p.1 + p.2)))) =
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (γ * p.1)) *
          ENNReal.ofReal (Real.exp (γ * p.2)) := by
      ext p
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hprod_eq]
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [lintegral_const_mul _ hmeas]
    exact lintegral_mul_const _ hmeas
  rw [hconv_eq μ₁ μ₂, hconv_eq ν₁ ν₂]
  exact mul_le_mul' (h₁ γ hγ) (h₂ γ hγ)

/-- Ordered points `a ≤ b` induce `MgfOrder (Measure.dirac a) (Measure.dirac b)`. -/
theorem mgfOrder_dirac_of_le {a b : ℝ} (hab : a ≤ b) :
    MgfOrder (Measure.dirac a) (Measure.dirac b) := by
  intro γ hγ _
  refine ⟨integrable_dirac (by simp), ?_⟩
  simp only [integral_dirac]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hγ)

end MgfOrder

/-! ### 3. Likelihood-Ratio Dominance Bridges to CDF, Laplace, and MGF Orders -/

section LikelihoodRatioBridges

/-- Transitivity of `IsLikelihoodRatioDominated` when zeros of the intermediate function `g`
vanish in both `f` and `h`. -/
theorem IsLikelihoodRatioDominated.trans_of_zero_imp {α : Type*} [Preorder α]
    {f g h : α → ℝ} (hfg : IsLikelihoodRatioDominated f g)
    (hgh : IsLikelihoodRatioDominated g h) (hzero : ∀ x, g x = 0 → f x = 0 ∧ h x = 0) :
    IsLikelihoodRatioDominated f h := by
  refine isLikelihoodRatioDominated_iff.2 ⟨hfg.nonneg_left, hgh.nonneg_right, fun x y hxy ↦ ?_⟩
  rcases (hfg.nonneg_right x).lt_or_eq with hgx | hgx
  · have h1 := mul_le_mul_of_nonneg_right (hfg.mul_le_mul hxy) (hgh.nonneg_right x)
    have h2 := mul_le_mul_of_nonneg_left (hgh.mul_le_mul hxy) (hfg.nonneg_left x)
    have hmul : g x * (f y * h x) ≤ g x * (f x * h y) := by linarith
    exact le_of_mul_le_mul_left hmul hgx
  · obtain ⟨hfx, hhx⟩ := hzero x hgx.symm
    simp [hfx, hhx]

/-- **Ratio-monotonicity equivalence for `IsLikelihoodRatioDominated`.** When `f` and `g` are
nonnegative and `g` vanishes wherever `f` vanishes, `IsLikelihoodRatioDominated f g` is equivalent
to monotonicity of `x ↦ g x / f x` on the positivity support `{x : α | 0 < f x}`. -/
theorem isLikelihoodRatioDominated_iff_monotoneOn_div {α : Type*} [Preorder α]
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hsupp : ∀ x, f x = 0 → g x = 0) :
    IsLikelihoodRatioDominated f g ↔ MonotoneOn (fun x ↦ g x / f x) {x : α | 0 < f x} := by
  constructor
  · intro h x hx y hy hxy
    exact (div_le_div_iff₀ hx hy).2 (by linarith [h.mul_le_mul hxy])
  · intro hmono
    refine isLikelihoodRatioDominated_iff.2 ⟨hf, hg, fun x y hxy ↦ ?_⟩
    rcases (hf x).lt_or_eq with hfx | hfx
    · rcases (hf y).lt_or_eq with hfy | hfy
      · linarith [(div_le_div_iff₀ hfx hfy).1 (hmono hfx hfy hxy)]
      · have hgy := hsupp y hfy.symm
        simp [← hfy, hgy]
    · have hgx := hsupp x hfx.symm
      simp [← hfx, hgx]

/-- **Common-support ratio-monotonicity equivalence.** When `f` and `g` are nonnegative and share
the same zero set, `IsLikelihoodRatioDominated f g` holds if and only if `x ↦ g x / f x` is
monotone on their common positivity support `{x : α | 0 < f x ∧ 0 < g x}`. -/
theorem isLikelihoodRatioDominated_iff_monotoneOn_div_common {α : Type*} [Preorder α]
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hsupp : ∀ x, f x = 0 ↔ g x = 0) :
    IsLikelihoodRatioDominated f g ↔
      MonotoneOn (fun x ↦ g x / f x) {x : α | 0 < f x ∧ 0 < g x} := by
  have hset : {x : α | 0 < f x} = {x : α | 0 < f x ∧ 0 < g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, iff_self_and]
    intro hx
    exact (hg x).lt_of_ne' fun hgx ↦ hx.ne' ((hsupp x).2 hgx)
  rw [← hset]
  exact isLikelihoodRatioDominated_iff_monotoneOn_div hf hg fun x hx ↦ (hsupp x).1 hx

/-- **Likelihood-ratio dominance implies lower-ray dominance for integrable densities.** If
`IsLikelihoodRatioDominated f g` and `f, g` are integrable on `ℝ` with `∫ x, f x = ∫ x, g x`, then
for every `t : ℝ`, `∫ x in Iic t, g x ≤ ∫ x in Iic t, f x`. -/
theorem IsLikelihoodRatioDominated.setIntegral_Iic_le {f g : ℝ → ℝ}
    (h : IsLikelihoodRatioDominated f g) (hf : Integrable f volume) (hg : Integrable g volume)
    (heq : ∫ x, f x = ∫ x, g x) (t : ℝ) :
    ∫ x in Iic t, g x ≤ ∫ x in Iic t, f x := by
  set Af := ∫ x in Iic t, f x
  set Bf := ∫ x in Ioi t, f x
  set Ag := ∫ x in Iic t, g x
  set Bg := ∫ x in Ioi t, g x
  have hsum_f : Af + Bf = ∫ x, f x := by
    simpa only [Af, Bf, compl_Iic] using
      integral_add_compl measurableSet_Iic hf
  have hsum_g : Ag + Bg = ∫ x, g x := by
    simpa only [Ag, Bg, compl_Iic] using
      integral_add_compl measurableSet_Iic hg
  have hcross : Ag * Bf ≤ Af * Bg := by
    have hpt : ∀ x ∈ Iic t, g x * Bf ≤ f x * Bg := fun x hx ↦ by
      have h_integrand : IntegrableOn (fun y ↦ g x * f y) (Ioi t) :=
        hf.integrableOn.const_mul (g x)
      have h_integrand2 : IntegrableOn (fun y ↦ f x * g y) (Ioi t) :=
        hg.integrableOn.const_mul (f x)
      calc g x * Bf
          = ∫ y in Ioi t, g x * f y := (integral_const_mul (g x) f).symm
        _ ≤ ∫ y in Ioi t, f x * g y := by
            refine setIntegral_mono_on h_integrand h_integrand2 measurableSet_Ioi
              fun y hy ↦ ?_
            rw [mul_comm (g x) (f y)]
            exact h.mul_le_mul (hx.trans hy.le)
        _ = f x * Bg := integral_const_mul (f x) g
    have hL : IntegrableOn (fun x ↦ g x * Bf) (Iic t) := hg.integrableOn.mul_const Bf
    have hR : IntegrableOn (fun x ↦ f x * Bg) (Iic t) := hf.integrableOn.mul_const Bg
    calc Ag * Bf
        = ∫ x in Iic t, g x * Bf := (integral_mul_const Bf g).symm
      _ ≤ ∫ x in Iic t, f x * Bg :=
          setIntegral_mono_on hL hR measurableSet_Iic hpt
      _ = Af * Bg := integral_mul_const Bg f
  have hprod : Ag * (Af + Bf) ≤ Af * (Ag + Bg) := by linarith
  rw [hsum_f, hsum_g, ← heq] at hprod
  have htotal_nn : 0 ≤ ∫ x, f x := integral_nonneg h.nonneg_left
  rcases htotal_nn.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right hprod hpos
  · have hAf_nn : 0 ≤ Af := setIntegral_nonneg measurableSet_Iic fun x _ ↦ h.nonneg_left x
    have hBf_nn : 0 ≤ Bf := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ h.nonneg_left x
    have hAg_nn : 0 ≤ Ag := setIntegral_nonneg measurableSet_Iic fun x _ ↦ h.nonneg_right x
    have hBg_nn : 0 ≤ Bg := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ h.nonneg_right x
    linarith

/-- Dual upper-ray inequality under `IsLikelihoodRatioDominated`. -/
theorem IsLikelihoodRatioDominated.setIntegral_Ioi_le {f g : ℝ → ℝ}
    (h : IsLikelihoodRatioDominated f g) (hf : Integrable f volume) (hg : Integrable g volume)
    (heq : ∫ x, f x = ∫ x, g x) (t : ℝ) :
    ∫ x in Ioi t, f x ≤ ∫ x in Ioi t, g x := by
  have hsum_f : (∫ x in Iic t, f x) + ∫ x in Ioi t, f x = ∫ x, f x := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hf
  have hsum_g : (∫ x in Iic t, g x) + ∫ x in Ioi t, g x = ∫ x, g x := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hg
  linarith [h.setIntegral_Iic_le hf hg heq t]

private lemma integrable_of_isProbabilityMeasure_withDensity {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEMeasurable f volume)
    [hp : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Integrable f volume ∧ ∫ x, f x = 1 := by
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      hp.measure_univ
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)).2 ?_⟩
    rw [hlin]
    exact ENNReal.one_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ENNReal.ofReal_eq_one, ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)]
  exact hlin

/-- **Likelihood-ratio dominance implies CDF dominance for `AEMeasurable` probability densities.**
If `IsLikelihoodRatioDominated f g` and both `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` and
`volume.withDensity (fun x ↦ ENNReal.ofReal (g x))` are probability measures, then
`cdf (volume.withDensity (ofReal ∘ g)) t ≤ cdf (volume.withDensity (ofReal ∘ f)) t`. -/
theorem IsLikelihoodRatioDominated.cdf_le_of_withDensity {f g : ℝ → ℝ}
    (h : IsLikelihoodRatioDominated f g) (hf_meas : AEMeasurable f volume)
    (hg_meas : AEMeasurable g volume)
    [hf_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [hg_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (t : ℝ) :
    cdf (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) t ≤
      cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t := by
  obtain ⟨hf_int, hf1⟩ := integrable_of_isProbabilityMeasure_withDensity h.nonneg_left hf_meas
  obtain ⟨hg_int, hg1⟩ := integrable_of_isProbabilityMeasure_withDensity h.nonneg_right hg_meas
  have hcdf_eq : ∀ {φ : ℝ → ℝ},
      [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (φ x))] →
      (∀ x, 0 ≤ φ x) → Integrable φ volume →
      cdf (volume.withDensity fun x ↦ ENNReal.ofReal (φ x)) t = ∫ x in Iic t, φ x := by
    intro φ _ hφ_nn hφ_int
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn (.of_forall hφ_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦ hφ_nn x)]
  rw [hcdf_eq h.nonneg_right hg_int, hcdf_eq h.nonneg_left hf_int]
  exact h.setIntegral_Iic_le hf_int hg_int (hf1.trans hg1.symm) t

/-- Likelihood-ratio dominance of probability densities supported almost everywhere on `[0, ∞)`
implies `LaplaceOrder`. -/
theorem IsLikelihoodRatioDominated.laplaceOrder_of_withDensity {f g : ℝ → ℝ}
    (h : IsLikelihoodRatioDominated f g) (hf_meas : AEMeasurable f volume)
    (hg_meas : AEMeasurable g volume)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hf0 : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)), 0 ≤ x)
    (hg0 : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ y) :
    LaplaceOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  LaplaceOrder.of_cdf_le hf0 hg0 (h.cdf_le_of_withDensity hf_meas hg_meas)

/-- Likelihood-ratio dominance of probability densities implies `MgfOrder`. -/
theorem IsLikelihoodRatioDominated.mgfOrder_of_withDensity {f g : ℝ → ℝ}
    (h : IsLikelihoodRatioDominated f g) (hf_meas : AEMeasurable f volume)
    (hg_meas : AEMeasurable g volume)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    MgfOrder (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  MgfOrder.of_cdf_le (h.cdf_le_of_withDensity hf_meas hg_meas)

end LikelihoodRatioBridges

/-! ### 4. Single-Crossing Density Comparison -/

section SingleCrossing

/-- **General single-crossing comparison on a measure space `(ℝ, μ)`.** If `f, g` have equal
`μ`-integrals, `g ≤ f` `μ`-a.e. below `c` and `f ≤ g` `μ`-a.e. above `c`, and `G` is monotone
on a full-measure set `S` containing `c`, then `∫ G * f ∂μ ≤ ∫ G * g ∂μ`. -/
theorem integral_mul_le_of_singleCrossing_on {μ : Measure ℝ} {f g G : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (hc : c ∈ S) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    (hf : Integrable f μ) (hg : Integrable g μ) (heq : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (hle : ∀ᵐ x ∂μ, x ≤ c → g x ≤ f x) (hge : ∀ᵐ x ∂μ, c ≤ x → f x ≤ g x)
    (hG : MonotoneOn G S)
    (hGf : Integrable (fun x ↦ G x * f x) μ) (hGg : Integrable (fun x ↦ G x * g x) μ) :
    ∫ x, G x * f x ∂μ ≤ ∫ x, G x * g x ∂μ := by
  have hint_diff : Integrable (fun x ↦ (G x - G c) * (g x - f x)) μ := by
    have heq_fn : (fun x ↦ (G x - G c) * (g x - f x)) =
        fun x ↦ (G x * g x - G x * f x) - G c * (g x - f x) := by
      ext x; ring
    rw [heq_fn]
    exact (hGg.sub hGf).sub ((hg.sub hf).const_mul (G c))
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (G x - G c) * (g x - f x) := by
    filter_upwards [hμS, hle, hge] with x hx hxc hcx
    rcases le_total x c with hle_c | hge_c
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hG hx hc hle_c))
        (sub_nonpos.mpr (hxc hle_c))
    · exact mul_nonneg (sub_nonneg.mpr (hG hc hx hge_c)) (sub_nonneg.mpr (hcx hge_c))
  have hpos_int : 0 ≤ ∫ x, (G x - G c) * (g x - f x) ∂μ := integral_nonneg_of_ae hnonneg
  have heq_int : ∫ x, (G x - G c) * (g x - f x) ∂μ =
      ∫ x, G x * g x ∂μ - ∫ x, G x * f x ∂μ := by
    have heq_fn : (fun x ↦ (G x - G c) * (g x - f x)) =
        fun x ↦ (G x * g x - G x * f x) - G c * (g x - f x) := by
      ext x; ring
    have h1 : ∫ x, (G x * g x - G x * f x) ∂μ =
        ∫ x, G x * g x ∂μ - ∫ x, G x * f x ∂μ := integral_sub hGg hGf
    have h2 : ∫ x, ((G x * g x - G x * f x) - G c * (g x - f x)) ∂μ =
        ∫ x, (G x * g x - G x * f x) ∂μ - ∫ x, G c * (g x - f x) ∂μ :=
      integral_sub (hGg.sub hGf) ((hg.sub hf).const_mul (G c))
    rw [heq_fn, h2, h1, integral_const_mul, integral_sub hg hf, ← heq, sub_self, mul_zero,
      sub_zero]
  linarith

/-- **Antitone single-crossing comparison on `(ℝ, μ)`.** Under the same single-crossing hypothesis,
if `G` is antitone on `S`, then `∫ G * g ∂μ ≤ ∫ G * f ∂μ`. -/
theorem integral_mul_le_of_singleCrossing_antitoneOn {μ : Measure ℝ} {f g G : ℝ → ℝ}
    {S : Set ℝ} {c : ℝ} (hc : c ∈ S) (hμS : ∀ᵐ x ∂μ, x ∈ S)
    (hf : Integrable f μ) (hg : Integrable g μ) (heq : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (hle : ∀ᵐ x ∂μ, x ≤ c → g x ≤ f x) (hge : ∀ᵐ x ∂μ, c ≤ x → f x ≤ g x)
    (hG : AntitoneOn G S)
    (hGf : Integrable (fun x ↦ G x * f x) μ) (hGg : Integrable (fun x ↦ G x * g x) μ) :
    ∫ x, G x * g x ∂μ ≤ ∫ x, G x * f x ∂μ := by
  have hGf' : Integrable (fun x ↦ -G x * f x) μ := by
    simpa only [neg_mul] using (show Integrable (fun x ↦ -(G x * f x)) μ from hGf.neg)
  have hGg' : Integrable (fun x ↦ -G x * g x) μ := by
    simpa only [neg_mul] using (show Integrable (fun x ↦ -(G x * g x)) μ from hGg.neg)
  have hneg := integral_mul_le_of_singleCrossing_on hc hμS hf hg heq hle hge hG.neg hGf' hGg'
  simp only [neg_mul, integral_neg] at hneg
  linarith

/-- **Single-crossing comparison on `ℝ` for monotone observables.** -/
theorem integral_mul_le_of_singleCrossing {f g G : ℝ → ℝ} (c : ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (heq : ∫ x, f x = ∫ x, g x)
    (hle : ∀ x, x ≤ c → g x ≤ f x) (hge : ∀ x, c ≤ x → f x ≤ g x)
    (hG : Monotone G)
    (hGf : Integrable (fun x ↦ G x * f x) volume)
    (hGg : Integrable (fun x ↦ G x * g x) volume) :
    ∫ x, G x * f x ≤ ∫ x, G x * g x :=
  integral_mul_le_of_singleCrossing_on (mem_univ c) (.of_forall fun _ ↦ mem_univ _)
    hf hg heq (.of_forall hle) (.of_forall hge) (hG.monotoneOn univ) hGf hGg

/-- **Bounded single-crossing comparison on `ℝ` for monotone observables.** -/
theorem integral_mul_le_of_singleCrossing_of_bdd {f g G : ℝ → ℝ} (c : ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (heq : ∫ x, f x = ∫ x, g x)
    (hle : ∀ x, x ≤ c → g x ≤ f x) (hge : ∀ x, c ≤ x → f x ≤ g x)
    (hG : Monotone G) (hG_meas : AEStronglyMeasurable G volume) {B : ℝ} (hG_bdd : ∀ x, |G x| ≤ B) :
    ∫ x, G x * f x ≤ ∫ x, G x * g x := by
  have mk_int : ∀ {φ : ℝ → ℝ}, Integrable φ volume → Integrable (fun x ↦ G x * φ x) volume :=
    fun {φ} hφ ↦ (hφ.norm.const_mul B).mono' (hG_meas.mul hφ.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG_bdd x) (abs_nonneg (φ x)))
  exact integral_mul_le_of_singleCrossing c hf hg heq hle hge hG (mk_int hf) (mk_int hg)

/-- **Single-crossing comparison on `ℝ` for antitone observables.** -/
theorem integral_mul_le_of_singleCrossing_antitone {f g G : ℝ → ℝ} (c : ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (heq : ∫ x, f x = ∫ x, g x)
    (hle : ∀ x, x ≤ c → g x ≤ f x) (hge : ∀ x, c ≤ x → f x ≤ g x)
    (hG : Antitone G)
    (hGf : Integrable (fun x ↦ G x * f x) volume)
    (hGg : Integrable (fun x ↦ G x * g x) volume) :
    ∫ x, G x * g x ≤ ∫ x, G x * f x :=
  integral_mul_le_of_singleCrossing_antitoneOn (mem_univ c) (.of_forall fun _ ↦ mem_univ _)
    hf hg heq (.of_forall hle) (.of_forall hge) (hG.antitoneOn univ) hGf hGg

/-- **Bounded single-crossing comparison on `ℝ` for antitone observables.** -/
theorem integral_mul_le_of_singleCrossing_antitone_of_bdd {f g G : ℝ → ℝ} (c : ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) (heq : ∫ x, f x = ∫ x, g x)
    (hle : ∀ x, x ≤ c → g x ≤ f x) (hge : ∀ x, c ≤ x → f x ≤ g x)
    (hG : Antitone G) (hG_meas : AEStronglyMeasurable G volume) {B : ℝ} (hG_bdd : ∀ x, |G x| ≤ B) :
    ∫ x, G x * g x ≤ ∫ x, G x * f x := by
  have mk_int : ∀ {φ : ℝ → ℝ}, Integrable φ volume → Integrable (fun x ↦ G x * φ x) volume :=
    fun {φ} hφ ↦ (hφ.norm.const_mul B).mono' (hG_meas.mul hφ.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG_bdd x) (abs_nonneg (φ x)))
  exact integral_mul_le_of_singleCrossing_antitone c hf hg heq hle hge hG (mk_int hf) (mk_int hg)

/-- **Half-line (`Ioi 0`) single-crossing comparison for monotone observables.** -/
theorem setIntegral_Ioi_mul_le_of_singleCrossing {f g G : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (heq : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), g x)
    (hle : ∀ x ∈ Ioc 0 c, g x ≤ f x) (hge : ∀ x ∈ Ici c, f x ≤ g x)
    (hG : MonotoneOn G (Ioi 0))
    (hGf : IntegrableOn (fun x ↦ G x * f x) (Ioi 0))
    (hGg : IntegrableOn (fun x ↦ G x * g x) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), G x * f x ≤ ∫ x in Ioi (0 : ℝ), G x * g x := by
  refine integral_mul_le_of_singleCrossing_on hc (ae_restrict_mem measurableSet_Ioi)
    hf hg heq ?_ ?_ hG hGf hGg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx hxc
    exact hle x ⟨hx, hxc⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ hcx
    exact hge x hcx

/-- **Bounded half-line (`Ioi 0`) single-crossing comparison for monotone observables.** -/
theorem setIntegral_Ioi_mul_le_of_singleCrossing_of_bdd {f g G : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (heq : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), g x)
    (hle : ∀ x ∈ Ioc 0 c, g x ≤ f x) (hge : ∀ x ∈ Ici c, f x ≤ g x)
    (hG : MonotoneOn G (Ioi 0)) (hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi 0)))
    {B : ℝ} (hG_bdd : ∀ x ∈ Ioi (0 : ℝ), |G x| ≤ B) :
    ∫ x in Ioi (0 : ℝ), G x * f x ≤ ∫ x in Ioi (0 : ℝ), G x * g x := by
  have mk_int : ∀ {φ : ℝ → ℝ},
      IntegrableOn φ (Ioi 0) → IntegrableOn (fun x ↦ G x * φ x) (Ioi 0) := fun {φ} hφ ↦ by
    refine (hφ.norm.const_mul B).mono' (hG_meas.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hG_bdd x hx) (abs_nonneg (φ x))
  exact setIntegral_Ioi_mul_le_of_singleCrossing hc hf hg heq hle hge hG (mk_int hf) (mk_int hg)

/-- **Half-line (`Ioi 0`) single-crossing comparison for antitone observables.** -/
theorem setIntegral_Ioi_mul_le_of_singleCrossing_antitone {f g G : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (heq : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), g x)
    (hle : ∀ x ∈ Ioc 0 c, g x ≤ f x) (hge : ∀ x ∈ Ici c, f x ≤ g x)
    (hG : AntitoneOn G (Ioi 0))
    (hGf : IntegrableOn (fun x ↦ G x * f x) (Ioi 0))
    (hGg : IntegrableOn (fun x ↦ G x * g x) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), G x * g x ≤ ∫ x in Ioi (0 : ℝ), G x * f x := by
  refine integral_mul_le_of_singleCrossing_antitoneOn hc (ae_restrict_mem measurableSet_Ioi)
    hf hg heq ?_ ?_ hG hGf hGg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx hxc
    exact hle x ⟨hx, hxc⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ hcx
    exact hge x hcx

/-- **Bounded half-line (`Ioi 0`) single-crossing comparison for antitone observables.** -/
theorem setIntegral_Ioi_mul_le_of_singleCrossing_antitone_of_bdd {f g G : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (heq : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), g x)
    (hle : ∀ x ∈ Ioc 0 c, g x ≤ f x) (hge : ∀ x ∈ Ici c, f x ≤ g x)
    (hG : AntitoneOn G (Ioi 0)) (hG_meas : AEStronglyMeasurable G (volume.restrict (Ioi 0)))
    {B : ℝ} (hG_bdd : ∀ x ∈ Ioi (0 : ℝ), |G x| ≤ B) :
    ∫ x in Ioi (0 : ℝ), G x * g x ≤ ∫ x in Ioi (0 : ℝ), G x * f x := by
  have mk_int : ∀ {φ : ℝ → ℝ},
      IntegrableOn φ (Ioi 0) → IntegrableOn (fun x ↦ G x * φ x) (Ioi 0) := fun {φ} hφ ↦ by
    refine (hφ.norm.const_mul B).mono' (hG_meas.mul hφ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hG_bdd x hx) (abs_nonneg (φ x))
  exact setIntegral_Ioi_mul_le_of_singleCrossing_antitone hc hf hg heq hle hge hG
    (mk_int hf) (mk_int hg)

end SingleCrossing

end ProbabilityTheory

/-! ### 5. Hamdi's Identity (`log (1 + x)` via Laplace Transform) -/

namespace Real

private lemma lintegral_hamdiKernel_Ioi_eq {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-t * x)) * Real.exp (-t) / t) =
      ENNReal.ofReal (Real.log (1 + x)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μu : Measure ℝ := volume.restrict (Ioc (0 : ℝ) x)
  have _ : SigmaFinite μt := inferInstance
  have _ : SigmaFinite μu := inferInstance
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1 * (1 + p.2))) := by
    fun_prop
  have htonelli :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioc (0 : ℝ) x,
        ENNReal.ofReal (Real.exp (-t * (1 + u)))) =
      ∫⁻ u in Ioc (0 : ℝ) x, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t * (1 + u))) :=
    lintegral_lintegral_swap hmeas_prod.aemeasurable
  have hlhs :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioc (0 : ℝ) x,
        ENNReal.ofReal (Real.exp (-t * (1 + u)))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-t * x)) * Real.exp (-t) / t) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hcont_u : Continuous (fun u : ℝ ↦ Real.exp (-t * (1 + u))) := by fun_prop
    have hint_u : IntegrableOn (fun u ↦ Real.exp (-t * (1 + u))) (Ioc 0 x) :=
      hcont_u.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    rw [← intervalIntegral.integral_of_le hx_pos.le]
    have hderiv : ∀ u ∈ uIcc 0 x,
        HasDerivAt (fun u ↦ -Real.exp (-t * (1 + u)) / t) (Real.exp (-t * (1 + u))) u := by
      intro u _
      have hlin : HasDerivAt (fun u : ℝ ↦ -t * (1 + u)) (-t) u := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_add 1).const_mul (-t)
      have hd := (hlin.exp.neg).div_const t
      have hderiv_val : -(Real.exp (-t * (1 + u)) * -t) / t = Real.exp (-t * (1 + u)) := by
        field_simp [ht_pos.ne']
      rw [hderiv_val] at hd
      exact hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_u.intervalIntegrable 0 x)]
    have hexp_split : Real.exp (-t * (1 + x)) = Real.exp (-t * x) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [add_zero, mul_one, hexp_split]
    ring
  have hrhs :
      (∫⁻ u in Ioc (0 : ℝ) x, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t * (1 + u)))) =
      ENNReal.ofReal (Real.log (1 + x)) := by
    have hinner : ∀ u ∈ Ioc (0 : ℝ) x,
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * (1 + u)))) =
          ENNReal.ofReal ((1 + u)⁻¹) := fun u hu ↦ by
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have heq_t : (fun t : ℝ ↦ Real.exp (-t * (1 + u))) =
          fun t : ℝ ↦ Real.exp (-(1 + u) * t) := by
        ext t; congr 1; ring
      have hint_t : IntegrableOn (fun t ↦ Real.exp (-t * (1 + u))) (Ioi 0) := by
        rw [heq_t]
        exact integrableOn_exp_mul_Ioi (a := -(1 + u)) (neg_lt_zero.mpr hu1) 0
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      congr 1
      rw [heq_t, integral_exp_mul_Ioi (neg_lt_zero.mpr hu1) 0, mul_zero, Real.exp_zero,
        neg_div_neg_eq, one_div]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 + u)⁻¹) (Icc 0 x) :=
      ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ by linarith [hu.1]
    have hint_inv : IntegrableOn (fun u : ℝ ↦ (1 + u)⁻¹) (Ioc 0 x) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ inv_nonneg.mpr (by linarith [hu.1]))]
    congr 1
    rw [← intervalIntegral.integral_of_le hx_pos.le]
    have hderiv_log : ∀ u ∈ uIcc 0 x,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + u)⁻¹) u := fun u hu ↦ by
      rw [uIcc_of_le hx_pos.le] at hu
      have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
      simpa using ((hasDerivAt_id u).const_add 1).log hu1
    have hint_interval : IntervalIntegrable (fun u : ℝ ↦ (1 + u)⁻¹) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx_pos.le).mpr hcont.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hint_interval,
      add_zero, Real.log_one, sub_zero]
  rw [← hlhs, htonelli, hrhs]

/-- For `x ≥ 0`, Hamdi's kernel `t ↦ (1 - exp (-t * x)) * exp (-t) / t` is integrable on `Ioi 0`. -/
theorem integrableOn_hamdiKernel_Ioi {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-t * x)) * Real.exp (-t) / t) (Ioi 0) := by
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable fun t : ℝ ↦ (1 - Real.exp (-t * x)) * Real.exp (-t) / t := by
      fun_prop
    exact hmeas.aestronglyMeasurable
  · have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ (1 - Real.exp (-t * x)) * Real.exp (-t) / t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.le, hx])
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (Real.exp_pos _).le) ht.le
    rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_hamdiKernel_Ioi_eq hx]
    exact ENNReal.ofReal_lt_top

/-- **Hamdi's identity.** For every `x ≥ 0`,
`Real.log (1 + x) = ∫ t in Ioi 0, (1 - Real.exp (-t * x)) * Real.exp (-t) / t`. -/
theorem log_one_add_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) =
      ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * x)) * Real.exp (-t) / t := by
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ (1 - Real.exp (-t * x)) * Real.exp (-t) / t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.le, hx])
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (Real.exp_pos _).le) ht.le
  refine (ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg (by linarith))
    (integral_nonneg_of_ae hnn)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_hamdiKernel_Ioi hx) hnn,
    lintegral_hamdiKernel_Ioi_eq hx]

end Real

namespace ProbabilityTheory

/-- Extended-real Hamdi representation of `∫⁻ x, ENNReal.ofReal (Real.log (1 + x)) ∂μ` for any
probability measure `μ` supported almost everywhere on `[0, ∞)`. -/
theorem lintegral_ofReal_log_one_add_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∫⁻ x, ENNReal.ofReal (Real.log (1 + x)) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-t) / t) * ENNReal.ofReal (1 - ∫ x, Real.exp (-(t * x)) ∂μ) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.log (1 + x)) ∂μ =
      ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-t * x)) * Real.exp (-t) / t)) ∂μ := by
    refine lintegral_congr_ae (hμ.mono fun x hx ↦ ?_)
    exact (Real.lintegral_hamdiKernel_Ioi_eq hx).symm
  have hmeas_prod : Measurable (Function.uncurry fun x t : ℝ ↦
      ENNReal.ofReal ((1 - Real.exp (-t * x)) * Real.exp (-t) / t)) := by
    unfold Function.uncurry
    fun_prop
  rw [h1, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hfact : ∫⁻ x, ENNReal.ofReal ((1 - Real.exp (-t * x)) * Real.exp (-t) / t) ∂μ =
      ENNReal.ofReal (Real.exp (-t) / t) * ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-t * x)) ∂μ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae (hμ.mono fun x _ ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht_pos.le)]
    congr 1
    ring
  rw [hfact]
  congr 1
  have hint_sub : Integrable (fun x : ℝ ↦ 1 - Real.exp (-(t * x))) μ :=
    (integrable_const 1).sub (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hμ ht_pos.le)
  have hnn_sub : ∀ᵐ x ∂μ, 0 ≤ 1 - Real.exp (-(t * x)) := by
    filter_upwards [hμ] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht_pos.le hx)))
  have heq_sub : ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-t * x)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(t * x))) ∂μ := by
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [neg_mul]
  rw [heq_sub, ← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
    integral_sub (integrable_const 1)
      (LaplaceOrder.integrable_exp_neg_mul_of_ae_nonneg hμ ht_pos.le),
    integral_const, probReal_univ, one_smul]

/-- Extended-real Hamdi monotonicity: `LaplaceOrder μ ν` implies
`∫⁻ x, ENNReal.ofReal (Real.log (1 + x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Real.log (1 + y)) ∂ν`. -/
theorem LaplaceOrder.lintegral_ofReal_log_one_add_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : LaplaceOrder μ ν) :
    ∫⁻ x, ENNReal.ofReal (Real.log (1 + x)) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (Real.log (1 + y)) ∂ν := by
  rw [lintegral_ofReal_log_one_add_eq h.ae_nonneg_left,
    lintegral_ofReal_log_one_add_eq h.ae_nonneg_right]
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  filter_upwards with t ht
  exact mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (sub_le_sub_left (h.integral_exp_neg_mul_le (le_of_lt ht)) 1)) _

/-- Integrability of `log (1 + ·)` inherits downward under `LaplaceOrder`. -/
theorem LaplaceOrder.integrable_log_one_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : LaplaceOrder μ ν)
    (hν : Integrable (fun y ↦ Real.log (1 + y)) ν) :
    Integrable (fun x ↦ Real.log (1 + x)) μ := by
  have hmeas : Measurable fun x : ℝ ↦ Real.log (1 + x) :=
    Real.measurable_log.comp (measurable_const.add measurable_id)
  have hnn_μ : ∀ᵐ x ∂μ, 0 ≤ Real.log (1 + x) :=
    h.ae_nonneg_left.mono fun x hx ↦ Real.log_nonneg (by linarith)
  have hnn_ν : ∀ᵐ y ∂ν, 0 ≤ Real.log (1 + y) :=
    h.ae_nonneg_right.mono fun y hy ↦ Real.log_nonneg (by linarith)
  have hfin_ν : ∫⁻ y, ENNReal.ofReal (Real.log (1 + y)) ∂ν < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hnn_ν).1 hν.2
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn_μ).2 ?_⟩
  exact h.lintegral_ofReal_log_one_add_le.trans_lt hfin_ν

/-- **Hamdi monotonicity for `log (1 + x)`.** If `μ` and `ν` are probability measures supported
almost everywhere on `[0, ∞)` with `LaplaceOrder μ ν`, and `log (1 + ·)` is integrable under both
`μ` and `ν`, then `∫ x, Real.log (1 + x) ∂μ ≤ ∫ y, Real.log (1 + y) ∂ν`. -/
theorem LaplaceOrder.integral_log_one_add_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : LaplaceOrder μ ν)
    (hμ : Integrable (fun x ↦ Real.log (1 + x)) μ)
    (hν : Integrable (fun y ↦ Real.log (1 + y)) ν) :
    ∫ x, Real.log (1 + x) ∂μ ≤ ∫ y, Real.log (1 + y) ∂ν := by
  have hnn_μ : ∀ᵐ x ∂μ, 0 ≤ Real.log (1 + x) :=
    h.ae_nonneg_left.mono fun x hx ↦ Real.log_nonneg (by linarith)
  have hnn_ν : ∀ᵐ y ∂ν, 0 ≤ Real.log (1 + y) :=
    h.ae_nonneg_right.mono fun y hy ↦ Real.log_nonneg (by linarith)
  refine (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg_of_ae hnn_ν)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hμ hnn_μ,
    ofReal_integral_eq_lintegral_ofReal hν hnn_ν]
  exact h.lintegral_ofReal_log_one_add_le

/-! ### 6. Exponential-Law Instantiations and Separation Witnesses -/

section ExponentialWitnesses

/-- Exponential densities with rate `r₁ ≥ r₂ > 0` satisfy `IsLikelihoodRatioDominated`:
`exponentialPDFReal r₁` precedes `exponentialPDFReal r₂`. -/
theorem isLikelihoodRatioDominated_exponentialPDFReal_of_le {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hr : r₂ ≤ r₁) :
    IsLikelihoodRatioDominated (exponentialPDFReal r₁) (exponentialPDFReal r₂) := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hr
  refine isLikelihoodRatioDominated_iff.2
    ⟨exponentialPDFReal_nonneg hr₁, exponentialPDFReal_nonneg hr₂, fun x y hxy ↦ ?_⟩
  have heq_formula : ∀ r z : ℝ,
      exponentialPDFReal r z = if 0 ≤ z then r * Real.exp (-(r * z)) else 0 := fun r z ↦ by
    rw [exponentialPDFReal, gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  rw [heq_formula r₁ y, heq_formula r₂ x, heq_formula r₁ x, heq_formula r₂ y]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [hx, hy, ↓reduceIte]
    have hmul : r₁ * x + r₂ * y ≤ r₂ * x + r₁ * y := by nlinarith
    calc (r₁ * Real.exp (-(r₁ * y))) * (r₂ * Real.exp (-(r₂ * x)))
        = (r₁ * r₂) * (Real.exp (-(r₂ * x)) * Real.exp (-(r₁ * y))) := by ring
      _ = (r₁ * r₂) * Real.exp (-(r₂ * x + r₁ * y)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (r₁ * r₂) * Real.exp (-(r₁ * x + r₂ * y)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmul)) ?_
          positivity
      _ = (r₁ * r₂) * (Real.exp (-(r₁ * x)) * Real.exp (-(r₂ * y))) := by
          rw [← Real.exp_add]; ring_nf
      _ = (r₁ * Real.exp (-(r₁ * x))) * (r₂ * Real.exp (-(r₂ * y))) := by ring
  · exact absurd (hx.trans hxy) hy
  · simp [hx, hy]
  · simp [hx, hy]

/-- Exponential laws with rate `r₁ ≥ r₂ > 0` satisfy first-order stochastic dominance:
`cdf (expMeasure r₂) t ≤ cdf (expMeasure r₁) t`. -/
theorem cdf_expMeasure_le_of_le {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁) (t : ℝ) :
    cdf (expMeasure r₂) t ≤ cdf (expMeasure r₁) t := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hr
  have hexp_eq : ∀ r : ℝ,
      expMeasure r =
        volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := fun r ↦ by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    rfl
  have hp₁ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r₁ x)) := by
    rw [← hexp_eq r₁]
    exact isProbabilityMeasure_expMeasure hr₁
  have hp₂ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r₂ x)) := by
    rw [← hexp_eq r₂]
    exact isProbabilityMeasure_expMeasure hr₂
  rw [hexp_eq r₁, hexp_eq r₂]
  exact (isLikelihoodRatioDominated_exponentialPDFReal_of_le hr₂ hr).cdf_le_of_withDensity
    (measurable_exponentialPDFReal r₁).aemeasurable
    (measurable_exponentialPDFReal r₂).aemeasurable t

/-- Exponential laws with rate `r₁ ≥ r₂ > 0` satisfy
`LaplaceOrder (expMeasure r₁) (expMeasure r₂)`. -/
theorem laplaceOrder_expMeasure {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁) :
    LaplaceOrder (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hr
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  exact LaplaceOrder.of_cdf_le
    ((TauCeti.Probability.ae_pos_expMeasure r₁).mono fun _ ↦ le_of_lt)
    ((TauCeti.Probability.ae_pos_expMeasure r₂).mono fun _ ↦ le_of_lt)
    (cdf_expMeasure_le_of_le hr₂ hr)

/-- Exponential laws with rate `r₁ ≥ r₂ > 0` satisfy `MgfOrder (expMeasure r₁) (expMeasure r₂)`. -/
theorem mgfOrder_expMeasure {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁) :
    MgfOrder (expMeasure r₁) (expMeasure r₂) := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hr
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  exact MgfOrder.of_cdf_le (cdf_expMeasure_le_of_le hr₂ hr)

/-- `x ↦ Real.log (1 + x)` is integrable under `expMeasure r` for every `r > 0`. -/
theorem integrable_log_one_add_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ Real.log (1 + x)) (expMeasure r) := by
  refine (TauCeti.Probability.integrable_pow_expMeasure hr 1).mono'
    ((Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
  have h0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + x) ≤ x := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0, pow_one, abs_of_pos hx] using h1

/-- Exponential laws with rate `r₁ ≥ r₂ > 0` satisfy
`∫ x, Real.log (1 + x) ∂(expMeasure r₁) ≤ ∫ x, Real.log (1 + x) ∂(expMeasure r₂)`. -/
theorem integral_log_one_add_expMeasure_le {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁) :
    ∫ x, Real.log (1 + x) ∂(expMeasure r₁) ≤ ∫ x, Real.log (1 + x) ∂(expMeasure r₂) := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hr
  let _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  let _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  exact (laplaceOrder_expMeasure hr₂ hr).integral_log_one_add_le
    (integrable_log_one_add_expMeasure hr₁) (integrable_log_one_add_expMeasure hr₂)

/-- Concrete benchmark: `expMeasure 2` is stochastically dominated by `expMeasure 1`. -/
theorem cdf_expMeasure_one_le_two (t : ℝ) :
    cdf (expMeasure 1) t ≤ cdf (expMeasure 2) t :=
  cdf_expMeasure_le_of_le zero_lt_one (by norm_num) t

/-- Concrete benchmark: `expMeasure 2` precedes `expMeasure 1` in `LaplaceOrder`. -/
theorem laplaceOrder_expMeasure_two_one :
    LaplaceOrder (expMeasure 2) (expMeasure 1) :=
  laplaceOrder_expMeasure zero_lt_one (by norm_num)

/-- Concrete benchmark: `expMeasure 2` precedes `expMeasure 1` in `MgfOrder`. -/
theorem mgfOrder_expMeasure_two_one :
    MgfOrder (expMeasure 2) (expMeasure 1) :=
  mgfOrder_expMeasure zero_lt_one (by norm_num)

/-- Concrete benchmark: `∫ log (1 + x) ∂(expMeasure 2) ≤ ∫ log (1 + x) ∂(expMeasure 1)`. -/
theorem integral_log_one_add_expMeasure_two_le_one :
    ∫ x, Real.log (1 + x) ∂(expMeasure 2) ≤ ∫ x, Real.log (1 + x) ∂(expMeasure 1) :=
  integral_log_one_add_expMeasure_le zero_lt_one (by norm_num)

/-- Strict separation witness: `expMeasure 1` does not precede `expMeasure 2` in `LaplaceOrder`. -/
theorem not_laplaceOrder_expMeasure_one_two :
    ¬ LaplaceOrder (expMeasure 1) (expMeasure 2) := by
  intro h
  have hle := h.integral_exp_neg_le (γ := 1) zero_le_one
  have heval : ∀ r : ℝ, 0 < r →
      ∫ x, Real.exp (-1 * x) ∂(expMeasure r) = r / (r + 1) := fun r hr ↦ by
    have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (t := -1) (by linarith)
    rw [mgf] at hmgf
    simpa [id_eq] using hmgf.trans (by ring)
  rw [heval 2 (by norm_num), heval 1 zero_lt_one] at hle
  norm_num at hle

end ExponentialWitnesses

end ProbabilityTheory
