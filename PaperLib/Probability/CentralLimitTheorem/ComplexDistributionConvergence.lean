module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Moments.Chebyshev

/-!
# Convergence in Probability, Billingsley Truncation, and Standard Complex Gaussian Laws

This module develops general weak-convergence and convergence-in-probability infrastructure
across varying probability spaces under standard Lean axioms, together with a convenience API for
the standard proper complex Gaussian distribution on `ℂ`:

1. **$L^2$-to-convergence-in-probability (Markov / Chebyshev across varying spaces)**:
   tail-probability convergence to a constant `c` from vanishing second moments
   `∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i)` or `∫ ω, dist (X i ω) c ^ 2 ∂(P i)`, including
   bounded-error, fixed-space `TendstoInMeasure`, and `ProbabilityTheory.variance`
   specializations.
2. **Continuous mapping and joint tuple convergence in probability to a constant**:
   preservation under `ContinuousAt g c`, joint pair convergence `(X i, Y i) → (c₁, c₂)`, and
   finite-family `Pi` convergence `(fun k ↦ X i k) → c`.
3. **Product and scalar-multiplication Slutsky transfer across varying spaces**:
   `W i • X i → c • Z`, `W i * X i → c * Z`, `X i * W i → Z * c`, and
   `X i + W i → Z + c` in distribution when `X i → Z` in distribution and `W i → c` in
   probability.
4. **Billingsley's truncation / approximation theorem (`billingsley1995probability`, Thm. 3.2)**:
   across varying probability spaces `(Ω n, P n)`, `(Ω' m, Q m)`, and `(Ω₀, Q₀)`, if
   `U m n → V m` in distribution as `n → l`, `V m → Z` in distribution as `m → m_lim`, and
   the uniform tail condition holds, then `X n → Z` in distribution along `l`; plus $L^2$
   approximation corollaries.
5. **Standard complex Gaussian `ℂ`-law convenience API**:
   `ProbabilityTheory.standardComplexGaussian` on `ℂ`, identification with independent
   `gaussianReal 0 (1 / 2)` real and imaginary parts, `expMeasure 1` squared-modulus law,
   `chiMeasure 2 √(1 / 2)` Rayleigh modulus law, rotational invariance, and exact moments
   `E[‖Z‖] = √π / 2`, `E[‖Z‖⁻¹] = √π`, `E[‖Z‖ ^ 2] = 1`.

## Main declarations

* `MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq_le`,
  `MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq`,
  `MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_integral_dist_sq`,
  `MeasureTheory.tendstoInMeasure_of_tendsto_integral_norm_sq_le`,
  `ProbabilityTheory.tendsto_measureReal_abs_sub_ge_of_tendsto_variance`: $L^2$ to convergence in
  probability across varying and fixed probability spaces.
* `MeasureTheory.tendsto_measureReal_dist_ge_continuousAt_const`,
  `MeasureTheory.tendsto_measureReal_dist_ge_prodMk_const`,
  `MeasureTheory.tendsto_measureReal_dist_ge_pi_const`: continuous mapping and joint tuple
  convergence in probability to a constant.
* `MeasureTheory.TendstoInDistribution.smul_of_tendsto_measure`,
  `MeasureTheory.TendstoInDistribution.mul_of_tendsto_measure`,
  `MeasureTheory.TendstoInDistribution.mul_right_of_tendsto_measure`,
  `MeasureTheory.TendstoInDistribution.add_of_tendsto_measure`: Slutsky arithmetic transfers
  across varying probability spaces.
* `MeasureTheory.tendstoInDistribution_of_tendstoInDistribution_of_eventually_measureReal_dist_ge`,
  `MeasureTheory.tendstoInDistribution_billingsley`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_l2_approx`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_l2_approx_common`: Billingsley's truncation
  theorem and $L^2$ approximation corollaries across varying probability spaces.
* `ProbabilityTheory.standardComplexGaussian`,
  `ProbabilityTheory.standardComplexGaussian_map_norm_sq`,
  `ProbabilityTheory.standardComplexGaussian_map_norm`,
  `ProbabilityTheory.integral_norm_standardComplexGaussian`,
  `ProbabilityTheory.integral_inv_norm_standardComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_standardComplexGaussian`: standard proper complex Gaussian
  law on `ℂ` and its radial moments.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### $L^2$-to-Convergence-in-Probability Across Varying Probability Spaces -/

namespace MeasureTheory

section L2ConvergenceInProbability

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} {l : Filter ι}

/-- **Chebyshev / Markov tail convergence (`ℝ≥0∞` measure, upper-bound form)**: if
`∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) ≤ bound i` eventually along `l` and `bound i → 0`, then
`(P i) {ω | ε ≤ ‖X i ω - c‖} → 0` for every `ε > 0`. -/
theorem tendsto_measure_norm_sub_ge_of_tendsto_integral_norm_sq_le
    [NormedAddCommGroup E] {X : (i : ι) → Ω i → E} {c : E} {bound : ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) (P i))
    (hle : ∀ᶠ i in l, ∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) ≤ bound i)
    (hbound : Tendsto bound l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i) {ω | ε ≤ ‖X i ω - c‖}) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (bound i / ε ^ 2)) l (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hbound.div_const _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) (hle.mono fun i hi ↦ ?_)
  exact (TauCeti.meas_ge_le_integral_norm_sq_div_sq (hX i) hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hi (sq_nonneg ε)))

/-- **Chebyshev / Markov tail convergence (`Measure.real`, upper-bound form)**: if
`∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) ≤ bound i` eventually along `l` and `bound i → 0`, then
`(P i).real {ω | ε ≤ ‖X i ω - c‖} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq_le
    [NormedAddCommGroup E] {X : (i : ι) → Ω i → E} {c : E} {bound : ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) (P i))
    (hle : ∀ᶠ i in l, ∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) ≤ bound i)
    (hbound : Tendsto bound l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖X i ω - c‖}) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ bound i / ε ^ 2) l (𝓝 0) := by
    simpa only [zero_div] using hbound.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hle.mono fun i hi ↦ ?_)
  have hle_enn : (P i) {ω | ε ≤ ‖X i ω - c‖} ≤ ENNReal.ofReal (bound i / ε ^ 2) :=
    (TauCeti.meas_ge_le_integral_norm_sq_div_sq (hX i) hε).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hi (sq_nonneg ε)))
  have hle_real :
      (P i).real {ω | ε ≤ ‖X i ω - c‖} ≤ (ENNReal.ofReal (bound i / ε ^ 2)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  have hb_nonneg : 0 ≤ bound i :=
    (integral_nonneg fun ω ↦ sq_nonneg ‖X i ω - c‖).trans hi
  rwa [ENNReal.toReal_ofReal (div_nonneg hb_nonneg (sq_nonneg ε))] at hle_real

/-- **Chebyshev / Markov tail convergence (`ℝ≥0∞` measure)**: if `‖X i ω - c‖ ^ 2` is
integrable and `∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) → 0` along `l`, then
`(P i) {ω | ε ≤ ‖X i ω - c‖} → 0` for every `ε > 0`. -/
theorem tendsto_measure_norm_sub_ge_of_tendsto_integral_norm_sq
    [NormedAddCommGroup E] {X : (i : ι) → Ω i → E} {c : E}
    (hX : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) (P i))
    (htend : Tendsto (fun i ↦ ∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i) {ω | ε ≤ ‖X i ω - c‖}) l (𝓝 0) :=
  tendsto_measure_norm_sub_ge_of_tendsto_integral_norm_sq_le hX
    (Eventually.of_forall fun _ ↦ le_rfl) htend hε

/-- **Chebyshev / Markov tail convergence (`Measure.real`)**: if `‖X i ω - c‖ ^ 2` is
integrable and `∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i) → 0` along `l`, then
`(P i).real {ω | ε ≤ ‖X i ω - c‖} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq
    [NormedAddCommGroup E] {X : (i : ι) → Ω i → E} {c : E}
    (hX : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) (P i))
    (htend : Tendsto (fun i ↦ ∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖X i ω - c‖}) l (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq_le hX
    (Eventually.of_forall fun _ ↦ le_rfl) htend hε

/-- **Pseudometric $L^2$-to-probability convergence (`ℝ≥0∞` measure, upper-bound form)**:
if `∫ ω, dist (X i ω) c ^ 2 ∂(P i) ≤ bound i` eventually and `bound i → 0`, then
`(P i) {ω | ε ≤ dist (X i ω) c} → 0` for every `ε > 0`. -/
theorem tendsto_measure_dist_ge_of_tendsto_integral_dist_sq_le
    [PseudoMetricSpace E] {X : (i : ι) → Ω i → E} {c : E} {bound : ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ dist (X i ω) c ^ 2) (P i))
    (hle : ∀ᶠ i in l, ∫ ω, dist (X i ω) c ^ 2 ∂(P i) ≤ bound i)
    (hbound : Tendsto bound l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  have hX' : ∀ i, Integrable (fun ω ↦ ‖dist (X i ω) c - 0‖ ^ 2) (P i) := by
    intro i; simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using hX i
  have hle' : ∀ᶠ i in l, ∫ ω, ‖dist (X i ω) c - 0‖ ^ 2 ∂(P i) ≤ bound i := by
    simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using hle
  simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using
    tendsto_measure_norm_sub_ge_of_tendsto_integral_norm_sq_le hX' hle' hbound hε

/-- **Pseudometric $L^2$-to-probability convergence (`Measure.real`, upper-bound form)**:
if `∫ ω, dist (X i ω) c ^ 2 ∂(P i) ≤ bound i` eventually and `bound i → 0`, then
`(P i).real {ω | ε ≤ dist (X i ω) c} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_dist_ge_of_tendsto_integral_dist_sq_le
    [PseudoMetricSpace E] {X : (i : ι) → Ω i → E} {c : E} {bound : ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ dist (X i ω) c ^ 2) (P i))
    (hle : ∀ᶠ i in l, ∫ ω, dist (X i ω) c ^ 2 ∂(P i) ≤ bound i)
    (hbound : Tendsto bound l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  have hX' : ∀ i, Integrable (fun ω ↦ ‖dist (X i ω) c - 0‖ ^ 2) (P i) := by
    intro i; simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using hX i
  have hle' : ∀ᶠ i in l, ∫ ω, ‖dist (X i ω) c - 0‖ ^ 2 ∂(P i) ≤ bound i := by
    simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using hle
  simpa only [sub_zero, Real.norm_of_nonneg dist_nonneg] using
    tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq_le hX' hle' hbound hε

/-- **Pseudometric $L^2$-to-probability convergence (`Measure.real`)**: if
`∫ ω, dist (X i ω) c ^ 2 ∂(P i) → 0`, then `(P i).real {ω | ε ≤ dist (X i ω) c} → 0`
for every `ε > 0`. -/
theorem tendsto_measureReal_dist_ge_of_tendsto_integral_dist_sq
    [PseudoMetricSpace E] {X : (i : ι) → Ω i → E} {c : E}
    (hX : ∀ i, Integrable (fun ω ↦ dist (X i ω) c ^ 2) (P i))
    (htend : Tendsto (fun i ↦ ∫ ω, dist (X i ω) c ^ 2 ∂(P i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_tendsto_integral_dist_sq_le hX
    (Eventually.of_forall fun _ ↦ le_rfl) htend hε

/-- **Fixed-space $L^2$-to-`TendstoInMeasure` (upper-bound form)**: if
`∫ ω, ‖X i ω - c‖ ^ 2 ∂μ ≤ bound i` eventually and `bound i → 0`, then `X → c` in
`μ`-measure along `l`. -/
theorem tendstoInMeasure_of_tendsto_integral_norm_sq_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [NormedAddCommGroup E]
    {X : ι → Ω₀ → E} {c : E} {bound : ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) μ)
    (hle : ∀ᶠ i in l, ∫ ω, ‖X i ω - c‖ ^ 2 ∂μ ≤ bound i)
    (hbound : Tendsto bound l (𝓝 0)) :
    TendstoInMeasure μ X l (fun _ ↦ c) :=
  tendstoInMeasure_iff_norm.mpr fun _ hε ↦
    tendsto_measure_norm_sub_ge_of_tendsto_integral_norm_sq_le hX hle hbound hε

/-- **Fixed-space pseudometric $L^2$-to-`TendstoInMeasure`**: if
`∫ ω, dist (X i ω) c ^ 2 ∂μ → 0`, then `X → c` in `μ`-measure along `l`. -/
theorem tendstoInMeasure_of_tendsto_integral_dist_sq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [PseudoMetricSpace E]
    {X : ι → Ω₀ → E} {c : E}
    (hX : ∀ i, Integrable (fun ω ↦ dist (X i ω) c ^ 2) μ)
    (htend : Tendsto (fun i ↦ ∫ ω, dist (X i ω) c ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ X l (fun _ ↦ c) :=
  tendstoInMeasure_iff_dist.mpr fun _ hε ↦
    tendsto_measure_dist_ge_of_tendsto_integral_dist_sq_le hX
      (Eventually.of_forall fun _ ↦ le_rfl) htend hε

end L2ConvergenceInProbability

end MeasureTheory

namespace ProbabilityTheory

/-- **Chebyshev variance specialization across varying probability spaces**: if real random
variables `X i : Ω i → ℝ` satisfy `MemLp (X i) 2 (P i)`, have mean
`∫ ω, X i ω ∂(P i) = c`, and `variance (X i) (P i) → 0` along `l`, then
`(P i).real {ω | ε ≤ |X i ω - c|} → 0` for every `ε > 0`. -/
theorem tendsto_measureReal_abs_sub_ge_of_tendsto_variance
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {c : ℝ} {l : Filter ι}
    (hLp : ∀ i, MemLp (X i) 2 (P i)) (hmean : ∀ i, ∫ ω, X i ω ∂(P i) = c)
    (hvar : Tendsto (fun i ↦ variance (X i) (P i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  have hint : ∀ i, Integrable (fun ω ↦ ‖X i ω - c‖ ^ 2) (P i) := fun i ↦ by
    have hsub := ((hLp i).sub (memLp_const c)).integrable_sq
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hsub
  have htend : Tendsto (fun i ↦ ∫ ω, ‖X i ω - c‖ ^ 2 ∂(P i)) l (𝓝 0) := by
    refine hvar.congr fun i ↦ ?_
    rw [variance_eq_integral (hLp i).aestronglyMeasurable.aemeasurable, hmean i]
    simp only [Real.norm_eq_abs, sq_abs]
  simpa only [Real.norm_eq_abs] using
    MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq hint htend hε

end ProbabilityTheory

/-! ### Continuous Mapping and Joint Tuple Convergence in Probability to a Constant -/

namespace MeasureTheory

section ContinuousAndTupleProbability

variable {ι E F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} {l : Filter ι}

/-- **Continuous mapping at a constant (`Measure.real`)**: if `X i → c` in probability along
`l` and `g : E → F` is continuous at `c`, then `g ∘ X i → g c` in probability along `l`. -/
theorem tendsto_measureReal_dist_ge_continuousAt_const
    [∀ i, IsFiniteMeasure (P i)] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : (i : ι) → Ω i → E} {c : E} {g : E → F} (hg : ContinuousAt g c)
    (hXc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (g (X i ω)) (g c)}) l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
    (hXc δ hδ_pos)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact not_le_of_gt (hδ hlt) hω

/-- **Continuous mapping at a constant (`ℝ≥0∞` measure)**: if
`(P i) {ω | ε ≤ dist (X i ω) c} → 0` for every `ε > 0` and `g` is continuous at `c`, then
`(P i) {ω | ε ≤ dist (g (X i ω)) (g c)} → 0` for every `ε > 0`. -/
theorem tendsto_measure_dist_ge_continuousAt_const
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : (i : ι) → Ω i → E} {c : E} {g : E → F} (hg : ContinuousAt g c)
    (hXc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (X i ω) c}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (g (X i ω)) (g c)}) l (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hXc δ hδ_pos)
    (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω ↦ ?_)
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  exact not_le_of_gt (hδ hlt) hω

/-- **Fixed-space continuous mapping at a constant (`TendstoInMeasure`)**: if `X → c` in
`μ`-measure and `g` is continuous at `c`, then `g ∘ X → g c` in `μ`-measure; if `g` is
continuous (or measurable) and each `X i` is `AEMeasurable`, so is `g ∘ X i`. -/
theorem tendstoInMeasure_continuousAt_const
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : ι → Ω₀ → E} {c : E} {g : E → F} (hg : ContinuousAt g c)
    (hXc : TendstoInMeasure μ X l (fun _ ↦ c)) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun _ ↦ g c) :=
  tendstoInMeasure_iff_dist.mpr fun _ hε ↦
    tendsto_measure_dist_ge_continuousAt_const hg (tendstoInMeasure_iff_dist.mp hXc) hε

/-- **Joint pair convergence in probability to constants (`Measure.real`)**: if `X i → c₁`
and `Y i → c₂` in probability along `l`, then `(X i, Y i) → (c₁, c₂)` in probability along
`l`. -/
theorem tendsto_measureReal_dist_ge_prodMk_const
    [∀ i, IsFiniteMeasure (P i)] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : (i : ι) → Ω i → E} {Y : (i : ι) → Ω i → F} {c₁ : E} {c₂ : F}
    (hX : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c₁}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (Y i ω) c₂}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω, Y i ω) (c₁, c₂)}) l (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i ω) c₁} +
      (P i).real {ω | ε ≤ dist (Y i ω) c₂}) l (𝓝 0) := by
    simpa only [add_zero] using (hX ε hε).add (hY ε hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
  have hsub : {ω | ε ≤ dist (X i ω, Y i ω) (c₁, c₂)} ⊆
      {ω | ε ≤ dist (X i ω) c₁} ∪ {ω | ε ≤ dist (Y i ω) c₂} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
    exact hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Joint pair convergence in probability to constants (`ℝ≥0∞` measure)**. -/
theorem tendsto_measure_dist_ge_prodMk_const
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : (i : ι) → Ω i → E} {Y : (i : ι) → Ω i → F} {c₁ : E} {c₂ : F}
    (hX : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (X i ω) c₁}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (Y i ω) c₂}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (X i ω, Y i ω) (c₁, c₂)}) l (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ (P i) {ω | ε ≤ dist (X i ω) c₁} +
      (P i) {ω | ε ≤ dist (Y i ω) c₂}) l (𝓝 0) := by
    simpa only [add_zero] using (hX ε hε).add (hY ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun i ↦ ?_)
  have hsub : {ω | ε ≤ dist (X i ω, Y i ω) (c₁, c₂)} ⊆
      {ω | ε ≤ dist (X i ω) c₁} ∪ {ω | ε ≤ dist (Y i ω) c₂} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
    exact hω
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Finite-family tuple convergence in probability to a constant (`Measure.real`)**: if each
component `k : κ` converges in probability along `l` to `c k`, then `fun ω k ↦ X i k ω`
converges in probability to `c` in the `Pi` pseudometric space. -/
theorem tendsto_measureReal_dist_ge_pi_const
    [∀ i, IsFiniteMeasure (P i)]
    {κ : Type*} [Fintype κ] {G : κ → Type*} [∀ k, PseudoMetricSpace (G k)]
    {X : (i : ι) → (k : κ) → Ω i → G k} {c : (k : κ) → G k}
    (hX : ∀ k, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (X i k ω) (c k)}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (fun k ↦ X i k ω) c}) l (𝓝 0) := by
  by_cases hκ : IsEmpty κ
  · refine tendsto_const_nhds.congr fun i ↦ ?_
    have hempty : {ω | ε ≤ dist (fun k ↦ X i k ω) c} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have heq : (fun k ↦ X i k ω) = c := funext fun k ↦ False.elim (hκ.false k)
      simpa only [heq, dist_self] using hε
    rw [hempty, measureReal_empty]
  · have hsum_s : ∀ s : Finset κ,
        Tendsto (fun i ↦ ∑ k ∈ s, (P i).real {ω | ε ≤ dist (X i k ω) (c k)})
          l (𝓝 0) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa only [add_zero] using (hX a ε hε).add ih
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) (hsum_s Finset.univ)
    have hsub : {ω | ε ≤ dist (fun k ↦ X i k ω) c} ⊆
        ⋃ k ∈ (Finset.univ : Finset κ), {ω | ε ≤ dist (X i k ω) (c k)} := by
      intro ω hω
      by_contra hmem
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists,
        not_le] at hmem
      have : Nonempty κ := not_isEmpty_iff.mp hκ
      have hlt : dist (fun k ↦ X i k ω) c < ε :=
        (dist_pi_lt_iff hε).mpr fun k ↦ hmem k trivial
      exact not_le_of_gt hlt hω
    exact (measureReal_mono hsub (measure_ne_top (P i) _)).trans
      (measureReal_biUnion_finset_le Finset.univ _)

end ContinuousAndTupleProbability

end MeasureTheory

/-! ### Product and Scalar-Multiplication Slutsky Transfer Across Varying Spaces -/

namespace MeasureTheory

section SlutskyArithmetic

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}

/-- **Scalar-multiplication Slutsky theorem across varying probability spaces**: if `X i → Z` in
distribution along `l` and `W i → c` in probability along `l`, then `W i • X i → c • Z` in
distribution along `l`. -/
theorem TendstoInDistribution.smul_of_tendsto_measure
    {𝕜 : Type*} [PseudoMetricSpace 𝕜] [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [SMul 𝕜 E] [ContinuousSMul 𝕜 E] [l.IsCountablyGenerated]
    {W : (i : ι) → Ω i → 𝕜} {c : 𝕜}
    (hXZ : TendstoInDistribution X l Z P P') (hW : ∀ i, AEMeasurable (W i) (P i))
    (hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) c}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ W i ω • X i ω) l (fun ω' ↦ c • Z ω') P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : E × 𝕜 ↦ p.2 • p.1) (continuous_snd.smul continuous_fst) hW hWc

/-- **Left-multiplication Slutsky theorem across varying probability spaces**: if `X i → Z` in
distribution along `l` and `W i → c` in probability along `l`, then `W i * X i → c * Z` in
distribution along `l`. -/
theorem TendstoInDistribution.mul_of_tendsto_measure
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [Mul E] [ContinuousMul E] [l.IsCountablyGenerated]
    {W : (i : ι) → Ω i → E} {c : E}
    (hXZ : TendstoInDistribution X l Z P P') (hW : ∀ i, AEMeasurable (W i) (P i))
    (hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) c}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ W i ω * X i ω) l (fun ω' ↦ c * Z ω') P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : E × E ↦ p.2 * p.1) (continuous_snd.mul continuous_fst) hW hWc

/-- **Right-multiplication Slutsky theorem across varying probability spaces**: if `X i → Z` in
distribution along `l` and `W i → c` in probability along `l`, then `X i * W i → Z * c` in
distribution along `l`. -/
theorem TendstoInDistribution.mul_right_of_tendsto_measure
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [Mul E] [ContinuousMul E] [l.IsCountablyGenerated]
    {W : (i : ι) → Ω i → E} {c : E}
    (hXZ : TendstoInDistribution X l Z P P') (hW : ∀ i, AEMeasurable (W i) (P i))
    (hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) c}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ X i ω * W i ω) l (fun ω' ↦ Z ω' * c) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : E × E ↦ p.1 * p.2) (continuous_fst.mul continuous_snd) hW hWc

/-- **Additive Slutsky theorem across varying probability spaces**: if `X i → Z` in distribution
along `l` and `W i → c` in probability along `l`, then `X i + W i → Z + c` in distribution along
`l`. -/
theorem TendstoInDistribution.add_of_tendsto_measure
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [Add E] [ContinuousAdd E] [l.IsCountablyGenerated]
    {W : (i : ι) → Ω i → E} {c : E}
    (hXZ : TendstoInDistribution X l Z P P') (hW : ∀ i, AEMeasurable (W i) (P i))
    (hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) c}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ X i ω + W i ω) l (fun ω' ↦ Z ω' + c) P P' :=
  hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : E × E ↦ p.1 + p.2) (continuous_fst.add continuous_snd) hW hWc

end SlutskyArithmetic

end MeasureTheory

/-! ### Billingsley's Truncation / Approximation Theorem Across Varying Spaces -/

namespace MeasureTheory

section BillingsleyTruncation

private lemma abs_integral_map_sub_le_of_lipschitz
    {Ω₀ E : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {U X : Ω₀ → E} (hU : AEMeasurable U P₀) (hX : AEMeasurable X P₀)
    {F : E → ℝ} {M : ℝ} (hF_bdd : ∀ x y : E, dist (F x) (F y) ≤ M)
    {L : ℝ≥0} (hL : 0 < L) (hF_lip : LipschitzWith L F) {x₀ : E} {ε : ℝ} (hε : 0 < ε) :
    |∫ x, F x ∂(P₀.map X) - ∫ x, F x ∂(P₀.map U)| ≤
      ε / 6 + M * P₀.real {ω | ε / (6 * (L : ℝ)) ≤ dist (U ω) (X ω)} := by
  have hF_cont : Continuous F := hF_lip.continuous
  have h_int {W : Ω₀ → E} (hW : AEMeasurable W P₀) : Integrable (fun ω ↦ F (W ω)) P₀ :=
    Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs]
        linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
          abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
  have h_int_diff : Integrable (fun ω ↦ |F (X ω) - F (U ω)|) P₀ :=
    ((h_int hX).sub (h_int hU)).norm
  let δ : ℝ := ε / (6 * (L : ℝ))
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hS_meas : NullMeasurableSet {ω | dist (U ω) (X ω) < δ} P₀ :=
    nullMeasurableSet_lt (continuous_dist.measurable.comp_aemeasurable (hU.prodMk hX))
      aemeasurable_const
  rw [integral_map hX hF_cont.aestronglyMeasurable,
    integral_map hU hF_cont.aestronglyMeasurable,
    ← integral_sub (h_int hX) (h_int hU), ← Real.norm_eq_abs]
  calc
    ‖∫ ω, F (X ω) - F (U ω) ∂P₀‖
        ≤ ∫ ω, |F (X ω) - F (U ω)| ∂P₀ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω ↦ F (X ω) - F (U ω))
    _ = (∫ ω in {ω | dist (U ω) (X ω) < δ}, |F (X ω) - F (U ω)| ∂P₀) +
          ∫ ω in {ω | δ ≤ dist (U ω) (X ω)}, |F (X ω) - F (U ω)| ∂P₀ := by
      rw [show {ω | δ ≤ dist (U ω) (X ω)} = {ω | dist (U ω) (X ω) < δ}ᶜ by
        ext ω; simp [not_lt]]
      exact (integral_add_compl₀ hS_meas h_int_diff).symm
    _ ≤ (∫ _ in {ω | dist (U ω) (X ω) < δ}, (ε / 6) ∂P₀) +
          ∫ _ in {ω | δ ≤ dist (U ω) (X ω)}, M ∂P₀ :=
      add_le_add
        (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas fun ω hω ↦ by
          dsimp only [Set.mem_ofPred_eq] at hω
          rw [dist_comm] at hω
          exact (Real.dist_eq (F (X ω)) (F (U ω)) ▸ hF_lip.dist_le_mul (X ω) (U ω)).trans
            ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
              (by dsimp [δ]; field_simp [hL_pos.ne'])))
        (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
          simpa only [Real.dist_eq] using hF_bdd (X ω) (U ω))
    _ = (ε / 6) * P₀.real {ω | dist (U ω) (X ω) < δ} +
          M * P₀.real {ω | δ ≤ dist (U ω) (X ω)} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        Set.univ_inter, smul_eq_mul]; ring
    _ ≤ ε / 6 + M * P₀.real {ω | δ ≤ dist (U ω) (X ω)} := by
      nlinarith [measureReal_le_one (μ := P₀) (s := {ω | dist (U ω) (X ω) < δ})]

/-- **Billingsley's truncation / approximation theorem across varying probability spaces**
(general filter form): if `U m n → V m` in distribution along `l` for eventually all `m` along
`m_lim`, `V m → Z` in distribution along `m_lim`, and for every `η, ε > 0` eventually in `m_lim`
we have `∀ᶠ n in l, (P n).real {ω | η ≤ dist (U m n ω) (X n ω)} < ε`, then `X n → Z` in
distribution along `l`. -/
theorem tendstoInDistribution_of_tendstoInDistribution_of_eventually_measureReal_dist_ge
    {ι κ E Ω₀ : Type*} {Ω : ι → Type*} {Ω' : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ m, MeasurableSpace (Ω' m)] [MeasurableSpace Ω₀]
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (m : κ) → Measure (Ω' m)} [∀ m, IsProbabilityMeasure (Q m)]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated] {m_lim : Filter κ} [m_lim.NeBot]
    {U : κ → (n : ι) → Ω n → E} {X : (n : ι) → Ω n → E}
    {V : (m : κ) → Ω' m → E} {Z : Ω₀ → E}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hUV : ∀ᶠ m in m_lim, TendstoInDistribution (U m) l (V m) P (Q m))
    (hVZ : TendstoInDistribution V m_lim Z Q Q₀)
    (happrox : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in m_lim, ∀ᶠ n in l, (P n).real {ω | η ≤ dist (U m n ω) (X n ω)} < ε) :
    TendstoInDistribution X l Z P Q₀ := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := Q₀),
      Set.eq_empty_of_forall_notMem (s := (Set.univ : Set Ω₀)) fun ω' _ ↦ hE.false (Z ω'),
      measure_empty] : (1 : ℝ≥0∞) = 0) one_ne_zero
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    refine ⟨hX, hVZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hM_nonneg : 0 ≤ M := (dist_nonneg).trans (hF_bdd x₀ x₀)
      let F_bcf : BoundedContinuousFunction E ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨F, hF_cont⟩ M fun x y ↦ hF_bdd x y
      have hVZ_int : Tendsto (fun m ↦ ∫ x, F x ∂((Q m).map (V m))) m_lim
          (𝓝 (∫ x, F x ∂(Q₀.map Z))) := by
        simpa only [F_bcf, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
          ProbabilityMeasure.coe_mk] using
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hVZ.tendsto) F_bcf
      rw [Metric.tendsto_nhds]; intro ε hε
      have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      let δ : ℝ := ε / (6 * (L : ℝ))
      have hδ_pos : 0 < δ := by positivity
      let M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hM_le : M ≤ M' := le_max_left _ _
      have hm_ev : ∀ᶠ m in m_lim,
          TendstoInDistribution (U m) l (V m) P (Q m) ∧
          |∫ x, F x ∂((Q m).map (V m)) - ∫ x, F x ∂(Q₀.map Z)| < ε / 3 ∧
          ∀ᶠ n in l, (P n).real {ω | δ ≤ dist (U m n ω) (X n ω)} < ε / (6 * M') :=
        hUV.and ((hVZ_int.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))).mono
          (fun _ hm ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hm) |>.and
          (happrox δ hδ_pos (ε / (6 * M')) (by positivity)))
      obtain ⟨m, hmUV, hmVZ, hm_tail⟩ := hm_ev.exists
      have hm_int : Tendsto (fun n ↦ ∫ x, F x ∂((P n).map (U m n))) l
          (𝓝 (∫ x, F x ∂((Q m).map (V m)))) := by
        simpa only [ProbabilityMeasure.coe_mk] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp hmUV.tendsto)
            F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      have hn_UV : ∀ᶠ n in l,
          |∫ x, F x ∂((P n).map (U m n)) - ∫ x, F x ∂((Q m).map (V m))| < ε / 3 :=
        (hm_int.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))).mono
          fun _ hn ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hn
      filter_upwards [hm_tail, hn_UV] with n hn_tail hn_UV
      have h1 := abs_integral_map_sub_le_of_lipschitz (hmUV.forall_aemeasurable n) (hX n)
        hF_bdd hL hF_lip (x₀ := x₀) hε
      have hM_tail : M * (P n).real {ω | δ ≤ dist (U m n ω) (X n ω)} < ε / 6 := by
        calc M * (P n).real {ω | δ ≤ dist (U m n ω) (X n ω)}
            ≤ M' * (P n).real {ω | δ ≤ dist (U m n ω) (X n ω)} :=
              mul_le_mul_of_nonneg_right hM_le measureReal_nonneg
          _ < M' * (ε / (6 * M')) := mul_lt_mul_of_pos_left hn_tail hM'_pos
          _ = ε / 6 := by field_simp [hM'_pos.ne']
      simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]
      have htri : |∫ x, F x ∂((P n).map (X n)) - ∫ x, F x ∂(Q₀.map Z)| ≤
          |∫ x, F x ∂((P n).map (X n)) - ∫ x, F x ∂((P n).map (U m n))| +
            |∫ x, F x ∂((P n).map (U m n)) - ∫ x, F x ∂((Q m).map (V m))| +
            |∫ x, F x ∂((Q m).map (V m)) - ∫ x, F x ∂(Q₀.map Z)| :=
        (abs_sub_le _ (∫ x, F x ∂((P n).map (U m n))) _).trans
          ((add_le_add le_rfl (abs_sub_le _ (∫ x, F x ∂((Q m).map (V m))) _)).trans_eq
            (add_assoc _ _ _).symm)
      linarith

/-- **Billingsley's truncation theorem (`ℕ` truncation index form, `billingsley1995probability`,
Thm. 3.2)**: if `U m n → V m` in distribution along `l` for each `m : ℕ`, `V m → Z` in
distribution as `m → ∞`, and for every `η > 0` and `ε > 0` there exists `m₀` such that for
all `m ≥ m₀`, eventually `(P n).real {ω | η ≤ dist (U m n ω) (X n ω)} < ε`, then
`X n → Z` in distribution along `l`. -/
theorem tendstoInDistribution_billingsley
    {ι E Ω₀ : Type*} {Ω : ι → Type*} {Ω' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ m, MeasurableSpace (Ω' m)] [MeasurableSpace Ω₀]
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (m : ℕ) → Measure (Ω' m)} [∀ m, IsProbabilityMeasure (Q m)]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {U : ℕ → (n : ι) → Ω n → E} {X : (n : ι) → Ω n → E}
    {V : (m : ℕ) → Ω' m → E} {Z : Ω₀ → E}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hUV : ∀ m, TendstoInDistribution (U m) l (V m) P (Q m))
    (hVZ : TendstoInDistribution V atTop Z Q Q₀)
    (happrox : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ᶠ n in l, (P n).real {ω | η ≤ dist (U m n ω) (X n ω)} < ε) :
    TendstoInDistribution X l Z P Q₀ :=
  tendstoInDistribution_of_tendstoInDistribution_of_eventually_measureReal_dist_ge hX
    (Eventually.of_forall hUV) hVZ
    fun η hη ε hε ↦ eventually_atTop.mpr (happrox η hη ε hε)

/-- **Billingsley $L^2$-approximation corollary across varying probability spaces**: if
`U m n → V m` in distribution along `l`, `V m → Z` in distribution along `m_lim`, and
`∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n) ≤ a m + b n` with `a m → 0` along `m_lim` and
`b n → 0` along `l`, then `X n → Z` in distribution along `l`. -/
theorem tendstoInDistribution_of_tendsto_l2_approx
    {ι κ E Ω₀ : Type*} {Ω : ι → Type*} {Ω' : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ m, MeasurableSpace (Ω' m)] [MeasurableSpace Ω₀]
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : (m : κ) → Measure (Ω' m)} [∀ m, IsProbabilityMeasure (Q m)]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated] {m_lim : Filter κ} [m_lim.NeBot]
    {U : κ → (n : ι) → Ω n → E} {X : (n : ι) → Ω n → E}
    {V : (m : κ) → Ω' m → E} {Z : Ω₀ → E} {a : κ → ℝ} {b : ι → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hUV : ∀ᶠ m in m_lim, TendstoInDistribution (U m) l (V m) P (Q m))
    (hVZ : TendstoInDistribution V m_lim Z Q Q₀)
    (hint : ∀ᶠ m in m_lim, ∀ᶠ n in l,
      Integrable (fun ω ↦ ‖U m n ω - X n ω‖ ^ 2) (P n))
    (hle : ∀ᶠ m in m_lim, ∀ᶠ n in l,
      ∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n) ≤ a m + b n)
    (ha : Tendsto a m_lim (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    TendstoInDistribution X l Z P Q₀ := by
  refine tendstoInDistribution_of_tendstoInDistribution_of_eventually_measureReal_dist_ge
    hX hUV hVZ fun η hη ε hε ↦ ?_
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have ha_ev : ∀ᶠ m in m_lim, a m < (ε / 2) * η ^ 2 :=
    ha.eventually (gt_mem_nhds (by positivity))
  have hb_ev : ∀ᶠ n in l, b n < (ε / 2) * η ^ 2 :=
    hb.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hint, hle, ha_ev] with m hm_int hm_le hm_a
  filter_upwards [hm_int, hm_le, hb_ev] with n hn_int hn_le hn_b
  have hmarkov : (P n).real {ω | η ≤ dist (U m n ω) (X n ω)} ≤
      (∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n)) / η ^ 2 := by
    have h1 := TauCeti.meas_ge_le_integral_norm_sq_div_sq hn_int hη
    have h2 : (P n).real {ω | η ≤ ‖U m n ω - X n ω‖} ≤
        (ENNReal.ofReal ((∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n)) / η ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    have hnonneg : 0 ≤ (∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n)) / η ^ 2 :=
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hη2.le
    rw [ENNReal.toReal_ofReal hnonneg] at h2
    simpa only [dist_eq_norm] using h2
  have hsum : (a m + b n) / η ^ 2 < ε := by
    rw [div_lt_iff₀ hη2]; linarith
  exact hmarkov.trans_lt ((div_le_div_of_nonneg_right hn_le hη2.le).trans_lt hsum)

/-- **Billingsley $L^2$-approximation corollary with common-space limit convergence**: if
`U m n → V m` in distribution along `l`, `∫ ω, ‖V m ω - Z ω‖ ^ 2 ∂Q₀ ≤ c m` with
`c m → 0` along a countably generated filter `m_lim`, and
`∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n) ≤ a m + b n` with `a m → 0` and `b n → 0`, then
`X n → Z` in distribution along `l`. -/
theorem tendstoInDistribution_of_tendsto_l2_approx_common
    {ι κ E Ω₀ : Type*} {Ω : ι → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {m_lim : Filter κ} [m_lim.NeBot] [m_lim.IsCountablyGenerated]
    {U : κ → (n : ι) → Ω n → E} {X : (n : ι) → Ω n → E}
    {V : κ → Ω₀ → E} {Z : Ω₀ → E} {a c : κ → ℝ} {b : ι → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hV : ∀ m, AEMeasurable (V m) Q₀) (hZ : AEMeasurable Z Q₀)
    (hUV : ∀ᶠ m in m_lim, TendstoInDistribution (U m) l (V m) P Q₀)
    (hintV : ∀ m, Integrable (fun ω ↦ ‖V m ω - Z ω‖ ^ 2) Q₀)
    (hleV : ∀ᶠ m in m_lim, ∫ ω, ‖V m ω - Z ω‖ ^ 2 ∂Q₀ ≤ c m)
    (hc : Tendsto c m_lim (𝓝 0))
    (hint : ∀ᶠ m in m_lim, ∀ᶠ n in l,
      Integrable (fun ω ↦ ‖U m n ω - X n ω‖ ^ 2) (P n))
    (hle : ∀ᶠ m in m_lim, ∀ᶠ n in l,
      ∫ ω, ‖U m n ω - X n ω‖ ^ 2 ∂(P n) ≤ a m + b n)
    (ha : Tendsto a m_lim (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    TendstoInDistribution X l Z P Q₀ := by
  have hVZ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ Q₀.real {ω | ε ≤ dist (V m ω) (Z ω)}) m_lim (𝓝 0) := by
    intro ε hε
    have hint' : ∀ m, Integrable (fun ω ↦ ‖(V m ω - Z ω) - 0‖ ^ 2) Q₀ := by
      intro m; simpa only [sub_zero] using hintV m
    have hle' : ∀ᶠ m in m_lim, ∫ ω, ‖(V m ω - Z ω) - 0‖ ^ 2 ∂Q₀ ≤ c m := by
      simpa only [sub_zero] using hleV
    have htend := tendsto_measureReal_norm_sub_ge_of_tendsto_integral_norm_sq_le
      (P := fun _ : κ ↦ Q₀) (X := fun m ω ↦ V m ω - Z ω) (c := 0) hint' hle' hc hε
    exact htend.congr fun m ↦ by simp only [sub_zero, ← dist_eq_norm]
  have hVZ : TendstoInDistribution V m_lim Z (fun _ ↦ Q₀) Q₀ :=
    tendstoInDistribution_of_tendsto_measure_dist_ge (X := fun _ ↦ Z) (Y := V)
      (tendstoInDistribution_const hZ) hV hVZ_prob
  exact tendstoInDistribution_of_tendsto_l2_approx hX hUV hVZ hint hle ha hb

end BillingsleyTruncation

end MeasureTheory

/-! ### Standard Proper Complex Gaussian Distribution on `ℂ` -/

namespace ProbabilityTheory

section StandardComplexGaussian

open scoped ComplexOrder

/-- The standard proper complex Gaussian probability measure on `ℂ` (`𝒞𝒩(0, 1)`), defined as
the coordinate projection of
`TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1`.
Its real and imaginary parts are independent `gaussianReal 0 (1 / 2)` variables. -/
@[expose] noncomputable def standardComplexGaussian : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map (fun z ↦ z ())

/-- Definitional unfolding of `ProbabilityTheory.standardComplexGaussian`. -/
theorem standardComplexGaussian_def :
    standardComplexGaussian =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
        (fun z ↦ z ()) :=
  rfl

instance isProbabilityMeasure_standardComplexGaussian :
    IsProbabilityMeasure standardComplexGaussian := by
  rw [standardComplexGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).mpr
    inferInstance

instance isGaussian_standardComplexGaussian :
    IsGaussian standardComplexGaussian := by
  rw [standardComplexGaussian_def]
  change IsGaussian ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
    (ContinuousLinearMap.proj (R := ℝ) () : (Unit → ℂ) →L[ℝ] ℂ))
  infer_instance

/-- The real and imaginary parts of `standardComplexGaussian` are independent
`gaussianReal 0 (1 / 2)` laws. -/
@[simp]
theorem standardComplexGaussian_map_re_im :
    standardComplexGaussian.map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := by
  rw [standardComplexGaussian_def,
    Measure.map_map (g := fun z : ℂ ↦ (z.re, z.im)) (f := fun z : Unit → ℂ ↦ z ())
      (by fun_prop) (measurable_pi_apply ())]
  have h := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) Matrix.PosSemidef.one ()
  have hv : ((1 : ℝ) / 2).toNNReal = (1 / 2 : ℝ≥0) := by ext; simp
  simpa only [Function.comp_def, Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
    Matrix.one_apply_eq, Complex.one_re, hv] using h

/-- `standardComplexGaussian` is the pushforward of `(gaussianReal 0 (1 / 2)).prod
(gaussianReal 0 (1 / 2))` under `(x, y) ↦ (x : ℂ) + (y : ℂ) * Complex.I`. -/
theorem standardComplexGaussian_eq_map_gaussianReal_prod :
    standardComplexGaussian =
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  rw [← standardComplexGaussian_map_re_im, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
      (fun z : ℂ ↦ (z.re, z.im)) = id := by
    ext z; simp
  rw [hid, Measure.map_id]

/-- Pushing `standardComplexGaussian` forward along `z ↦ ‖z‖ ^ 2` gives `expMeasure 1`. -/
@[simp]
theorem standardComplexGaussian_map_norm_sq :
    standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 := by
  rw [standardComplexGaussian_def,
    Measure.map_map (g := fun z : ℂ ↦ ‖z‖ ^ 2) (f := fun z : Unit → ℂ ↦ z ())
      (by fun_prop) (measurable_pi_apply ())]
  have h := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) Matrix.PosSemidef.one ()
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re,
    one_mul, Measure.map_id'] using h

/-- Pushing `standardComplexGaussian` forward along `z ↦ ‖z‖` gives the Rayleigh law
`TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2))`. -/
@[simp]
theorem standardComplexGaussian_map_norm :
    standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
  rw [standardComplexGaussian_def,
    Measure.map_map (g := fun z : ℂ ↦ ‖z‖) (f := fun z : Unit → ℂ ↦ z ())
      (by fun_prop) (measurable_pi_apply ())]
  have h := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) Matrix.PosSemidef.one () (by simp)
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.one_apply_eq,
    Complex.one_re] using h

/-- `standardComplexGaussian` is invariant under unit-modulus complex rotation `z ↦ u * z`. -/
theorem standardComplexGaussian_map_unit_mul {u : ℂ} (hu : ‖u‖ = 1) :
    standardComplexGaussian.map (fun z : ℂ ↦ u * z) = standardComplexGaussian := by
  rw [standardComplexGaussian_def,
    Measure.map_map (g := fun z : ℂ ↦ u * z) (f := fun z : Unit → ℂ ↦ z ())
      (by fun_prop) (measurable_pi_apply ())]
  conv_rhs =>
    rw [← TauCeti.Probability.properComplexGaussianMeasure_centered_rotation (ι := Unit) 1 hu,
      Measure.map_map (g := fun z : Unit → ℂ ↦ z ()) (f := fun z : Unit → ℂ ↦ u • z)
        (measurable_pi_apply ()) (by fun_prop)]
  rfl

/-- The Bochner mean of `standardComplexGaussian` is `0`. -/
@[simp]
theorem integral_id_standardComplexGaussian :
    ∫ z : ℂ, z ∂standardComplexGaussian = 0 := by
  rw [standardComplexGaussian_def,
    integral_map (measurable_pi_apply ()).aemeasurable (by fun_prop)]
  have hproj : (fun z : Unit → ℂ ↦ z ()) =
      (ContinuousLinearMap.proj (R := ℝ) () : (Unit → ℂ) →L[ℝ] ℂ) := rfl
  let proj : (Unit → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) ()
  rw [hproj, proj.integral_comp_id_comm IsGaussian.integrable_id,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]
  simp

/-- Real powers `‖z‖ ^ q` are integrable under `standardComplexGaussian` iff `-2 < q`. -/
@[simp]
theorem integrable_norm_rpow_standardComplexGaussian_iff (q : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ q) standardComplexGaussian ↔ -2 < q := by
  have h : Integrable (fun z : ℂ ↦ ‖z‖ ^ q) standardComplexGaussian ↔
      Integrable (fun x : ℝ ↦ x ^ q) (standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖)) :=
    (integrable_map_measure (measurable_id.pow_const q).aestronglyMeasurable
      (by fun_prop)).symm
  rw [h, standardComplexGaussian_map_norm]
  exact TauCeti.Probability.integrable_rpow_chiMeasure_iff (by positivity) (by positivity) q

/-- The modulus `‖z‖` is integrable under `standardComplexGaussian`. -/
theorem integrable_norm_standardComplexGaussian :
    Integrable (fun z : ℂ ↦ ‖z‖) standardComplexGaussian := by
  simpa only [rpow_one] using (integrable_norm_rpow_standardComplexGaussian_iff 1).mpr (by norm_num)

/-- The inverse modulus `‖z‖⁻¹` is integrable under `standardComplexGaussian`. -/
theorem integrable_inv_norm_standardComplexGaussian :
    Integrable (fun z : ℂ ↦ ‖z‖⁻¹) standardComplexGaussian := by
  simpa only [rpow_neg_one] using
    (integrable_norm_rpow_standardComplexGaussian_iff (-1)).mpr (by norm_num)

/-- The squared modulus `‖z‖ ^ 2` is integrable under `standardComplexGaussian`. -/
theorem integrable_norm_sq_standardComplexGaussian :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) standardComplexGaussian := by
  simpa only [rpow_two] using (integrable_norm_rpow_standardComplexGaussian_iff 2).mpr (by norm_num)

/-- `E[‖Z‖ ^ 2] = 1` for `Z ~ standardComplexGaussian`. -/
@[simp]
theorem integral_norm_sq_standardComplexGaussian :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂standardComplexGaussian = 1 := by
  have hmap : ∫ x : ℝ, x ^ 2 ∂(standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖)) =
      ∫ z : ℂ, ‖z‖ ^ 2 ∂standardComplexGaussian :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hmap, standardComplexGaussian_map_norm,
    TauCeti.Probability.integral_sq_chiMeasure (by positivity) (by positivity),
    sq_sqrt (by positivity)]
  norm_num

/-- `E[‖Z‖] = √π / 2` for `Z ~ standardComplexGaussian`. -/
@[simp]
theorem integral_norm_standardComplexGaussian :
    ∫ z : ℂ, ‖z‖ ∂standardComplexGaussian = √π / 2 := by
  have hGamma : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hmap : ∫ x : ℝ, x ∂(standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖)) =
      ∫ z : ℂ, ‖z‖ ∂standardComplexGaussian :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hmap, standardComplexGaussian_map_norm,
    TauCeti.Probability.integral_id_chiMeasure (by positivity) (by positivity),
    show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one, hGamma,
    ← Real.sqrt_mul (by positivity)]
  norm_num

/-- `E[‖Z‖⁻¹] = √π` for `Z ~ standardComplexGaussian`. -/
@[simp]
theorem integral_inv_norm_standardComplexGaussian :
    ∫ z : ℂ, ‖z‖⁻¹ ∂standardComplexGaussian = √π := by
  have h0 : (fun z : ℂ ↦ ‖z‖⁻¹) = fun z ↦ (‖z‖ ^ (-1 : ℝ)) := by
    ext z; rw [rpow_neg_one]
  have hmap :
      ∫ x : ℝ, x ^ (-1 : ℝ) ∂(standardComplexGaussian.map (fun z : ℂ ↦ ‖z‖)) =
        ∫ z : ℂ, ‖z‖ ^ (-1 : ℝ) ∂standardComplexGaussian :=
    integral_map (by fun_prop) (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable
  rw [h0, ← hmap, standardComplexGaussian_map_norm,
    TauCeti.Probability.integral_rpow_chiMeasure (by positivity) (by positivity) (by norm_num)]
  have h12 : ((2 : ℝ) + -1) / 2 = 1 / 2 := by norm_num
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  have hpow : Real.sqrt (1 / 2) ^ (-1 : ℝ) * (2 : ℝ) ^ ((-1 : ℝ) / 2) = 1 := by
    rw [rpow_neg_one, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv,
      show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [h12, h22, Real.Gamma_one_half_eq, Real.Gamma_one, div_one, hpow, one_mul]

section HasLawStandardComplexGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ}

/-- If `Z ~ standardComplexGaussian`, then `(Z.re, Z.im)` has product law
`(gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))`. -/
theorem HasLaw.re_im_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    HasLaw (fun ω ↦ ((Z ω).re, (Z ω).im))
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) P :=
  (HasLaw.mk (by fun_prop) standardComplexGaussian_map_re_im).fun_comp hZ

/-- If `Z ~ standardComplexGaussian`, then `‖Z‖ ^ 2` has law `expMeasure 1`. -/
theorem HasLaw.norm_sq_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (expMeasure 1) P :=
  (HasLaw.mk (by fun_prop) standardComplexGaussian_map_norm_sq).fun_comp hZ

/-- If `Z ~ standardComplexGaussian`, then `‖Z‖` has Rayleigh law
`TauCeti.Probability.chiMeasure 2 √(1 / 2)`. -/
theorem HasLaw.norm_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    HasLaw (fun ω ↦ ‖Z ω‖) (TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2))) P :=
  (HasLaw.mk (by fun_prop) standardComplexGaussian_map_norm).fun_comp hZ

/-- If `Z ~ standardComplexGaussian`, then `∫ ω, ‖Z ω‖ ∂P = √π / 2`. -/
theorem HasLaw.integral_norm_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    ∫ ω, ‖Z ω‖ ∂P = √π / 2 := by
  have hmap : ∫ z : ℂ, ‖z‖ ∂(P.map Z) = ∫ ω, ‖Z ω‖ ∂P :=
    integral_map hZ.aemeasurable (by fun_prop)
  rw [← hmap, hZ.map_eq]
  exact ProbabilityTheory.integral_norm_standardComplexGaussian

/-- If `Z ~ standardComplexGaussian`, then `∫ ω, ‖Z ω‖⁻¹ ∂P = √π`. -/
theorem HasLaw.integral_inv_norm_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    ∫ ω, ‖Z ω‖⁻¹ ∂P = √π := by
  have hmap : ∫ z : ℂ, ‖z‖⁻¹ ∂(P.map Z) = ∫ ω, ‖Z ω‖⁻¹ ∂P :=
    integral_map hZ.aemeasurable (by fun_prop)
  rw [← hmap, hZ.map_eq]
  exact ProbabilityTheory.integral_inv_norm_standardComplexGaussian

/-- If `Z ~ standardComplexGaussian`, then `∫ ω, ‖Z ω‖ ^ 2 ∂P = 1`. -/
theorem HasLaw.integral_norm_sq_standardComplexGaussian (hZ : HasLaw Z standardComplexGaussian P) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 := by
  have hmap : ∫ z : ℂ, ‖z‖ ^ 2 ∂(P.map Z) = ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
    integral_map hZ.aemeasurable (by fun_prop)
  rw [← hmap, hZ.map_eq]
  exact ProbabilityTheory.integral_norm_sq_standardComplexGaussian

end HasLawStandardComplexGaussian

end StandardComplexGaussian

end ProbabilityTheory
