module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Hilbert-Space Conditional Expectation Optimality and Euclidean Mean-Square Error

This module develops $L^2$ conditional-expectation orthogonality, the Pythagorean bias–variance
decomposition, and unique variational optimality of conditional expectation on real Hilbert spaces,
together with per-coordinate Euclidean second moments, Bayesian posterior overlap, and minimum
mean-square error (MMSE) equipped with complementarity identities, boundary characterizations,
information monotonicity, deterministic data-processing inequalities, and nontrivial separation
witnesses.

## Main declarations

- `ProbabilityTheory.integral_inner_sub_condExp_eq_zero`,
  `ProbabilityTheory.integral_inner_eq_integral_inner_condExp`,
  `ProbabilityTheory.integral_inner_condExp_self_eq_norm_sq`: Hilbert-space $L^2$ orthogonality of
  the conditional-expectation residual and Nishimori cross-overlap identity.
- `ProbabilityTheory.integral_norm_sub_sq_eq_add_norm_condExp_sub_sq`,
  `ProbabilityTheory.integral_norm_sub_condExp_sq_le`,
  `ProbabilityTheory.integral_norm_sub_sq_eq_condExp_iff`,
  `ProbabilityTheory.forall_integral_norm_sub_sq_le_iff_ae_eq_condExp`: Pythagorean bias–variance
  decomposition and almost-everywhere unique $L^2$ optimality of conditional expectation.
- `ProbabilityTheory.integral_norm_sub_condExp_sq`,
  `ProbabilityTheory.integral_norm_condExp_sq_le`,
  `ProbabilityTheory.integral_sub_condExp_sq_le`,
  `ProbabilityTheory.integral_sub_sq_eq_condExp_iff`,
  `ProbabilityTheory.integral_sub_condExp_sq`,
  `ProbabilityTheory.integral_mul_condExp_eq_integral_sq`: norm decomposition, $L^2$ contraction,
  and scalar specializations on $\mathbb{R}$.
- `ProbabilityTheory.euclideanSecondMoment`, `ProbabilityTheory.bayesOverlap`,
  `ProbabilityTheory.mmse`, `ProbabilityTheory.bayesOverlapGiven`, `ProbabilityTheory.mmseGiven`:
  per-coordinate Euclidean second moment, Bayesian overlap, and minimum mean-square error.
- `ProbabilityTheory.mmse_eq_sub_bayesOverlap`, `ProbabilityTheory.bayesOverlap_eq_zero_iff`,
  `ProbabilityTheory.mmse_eq_zero_iff`, `ProbabilityTheory.mmse_anti_measurableSpace`,
  `ProbabilityTheory.mmseGiven_le_comp`, `ProbabilityTheory.mmseGiven_le_abs`: complementarity,
  uninformative and perfect-recovery characterizations, and data-processing inequalities.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

section Helpers

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]

private lemma integral_norm_sq_eq_zero_iff_ae_eq_zero {Z : Ω → E} (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂μ = 0 ↔ Z =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg ‖Z ω‖)
    (hZ.integrable_norm_pow two_ne_zero)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω using norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · filter_upwards [h] with ω hω
    simp [hω]

private lemma integrable_inner_of_memLp_two [InnerProductSpace ℝ E] {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω ↦ inner ℝ (X ω) (Y ω)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hY.toLp Y)).congr ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hXω hYω
  rw [hXω, hYω]

private lemma integral_inner_eq_inner_toLp [InnerProductSpace ℝ E] {X Y : Ω → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, inner ℝ (X ω) (Y ω) ∂μ = inner ℝ (hX.toLp X) (hY.toLp Y) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hXω hYω
  rw [hXω, hYω]

end Helpers

/-! ### Hilbert-space conditional expectation orthogonality and Pythagorean optimality -/

section HilbertCondExp

variable {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a finite measure space, the conditional-expectation residual $X - \mu[X \mid m]$ of an
$L^2(\mu; E)$ Hilbert-space random vector $X$ is orthogonal in $L^2(\mu; E)$ to every $m$-almost
everywhere strongly measurable $Z \in L^2(\mu; E)$. -/
theorem integral_inner_sub_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → E}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, inner ℝ (X ω - μ[X | m] ω) (Z ω) ∂μ = 0 := by
  have hcond : MemLp (μ[X | m]) 2 μ := (hX.condExp one_le_two)
  have hsub : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub hcond
  rw [integral_inner_eq_inner_toLp hsub hZ]
  have h_ae : hsub.toLp (fun ω ↦ X ω - μ[X | m] ω) =
      hX.toLp X - (condExpL2 E ℝ hm (hX.toLp X) : Ω →₂[μ] E) := by
    rw [Lp.ext_iff]
    refine hsub.coeFn_toLp.trans ?_
    filter_upwards [Lp.coeFn_sub (hX.toLp X) (condExpL2 E ℝ hm (hX.toLp X) : Ω →₂[μ] E),
      hX.coeFn_toLp, hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hZm' : AEStronglyMeasurable[m] (hZ.toLp Z : Ω → E) μ := hZm.congr hZ.coeFn_toLp.symm
  rw [h_ae, inner_sub_left, inner_condExpL2_eq_inner_fun hm (hX.toLp X) (hZ.toLp Z) hZm',
    sub_self]

/-- On a finite measure space, the $L^2(\mu; E)$ inner product of $X \in L^2(\mu; E)$ with any
$m$-almost everywhere strongly measurable $Z \in L^2(\mu; E)$ equals the $L^2(\mu; E)$ inner
product of $\mu[X \mid m]$ with $Z$. -/
theorem integral_inner_eq_integral_inner_condExp [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → E}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, inner ℝ (X ω) (Z ω) ∂μ = ∫ ω, inner ℝ (μ[X | m] ω) (Z ω) ∂μ := by
  have hcond : MemLp (μ[X | m]) 2 μ := (hX.condExp one_le_two)
  have h0 := integral_inner_sub_condExp_eq_zero hm hX hZm hZ
  have h_eq : (fun ω ↦ inner ℝ (X ω - μ[X | m] ω) (Z ω)) =
      fun ω ↦ inner ℝ (X ω) (Z ω) - inner ℝ (μ[X | m] ω) (Z ω) :=
    funext fun ω ↦ inner_sub_left (X ω) (μ[X | m] ω) (Z ω)
  rwa [h_eq, integral_sub (integrable_inner_of_memLp_two hX hZ)
    (integrable_inner_of_memLp_two hcond hZ), sub_eq_zero] at h0

/-- Nishimori cross-overlap identity for $L^2$ conditional expectation on a real Hilbert space: on
a finite measure space, $\int \langle X, \mu[X \mid m] \rangle\,\mathrm{d}\mu =
\int \|\mu[X \mid m]\|^2\,\mathrm{d}\mu$. -/
theorem integral_inner_condExp_self_eq_norm_sq [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : Ω → E}
    (hX : MemLp X 2 μ) :
    ∫ ω, inner ℝ (X ω) (μ[X | m] ω) ∂μ = ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ := by
  have hcond : MemLp (μ[X | m]) 2 μ := (hX.condExp one_le_two)
  rw [integral_inner_eq_integral_inner_condExp hm hX
    stronglyMeasurable_condExp.aestronglyMeasurable hcond]
  exact integral_congr_ae (ae_of_all μ fun ω ↦ real_inner_self_eq_norm_sq (μ[X | m] ω))

/-- Pythagorean bias–variance decomposition for $L^2$ conditional expectation on a real Hilbert
space: for any $m$-almost everywhere strongly measurable $Z \in L^2(\mu; E)$,
$\int \|X - Z\|^2\,\mathrm{d}\mu = \int \|X - \mu[X \mid m]\|^2\,\mathrm{d}\mu +
\int \|\mu[X \mid m] - Z\|^2\,\mathrm{d}\mu$. -/
theorem integral_norm_sub_sq_eq_add_norm_condExp_sub_sq [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X Z : Ω → E} (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ =
      ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ + ∫ ω, ‖μ[X | m] ω - Z ω‖ ^ 2 ∂μ := by
  have hcond : MemLp (μ[X | m]) 2 μ := (hX.condExp one_le_two)
  have hres : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub hcond
  have hdiff : MemLp (fun ω ↦ μ[X | m] ω - Z ω) 2 μ := hcond.sub hZ
  have hdiff_m : AEStronglyMeasurable[m] (fun ω ↦ μ[X | m] ω - Z ω) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm
  have hres_int : Integrable (fun ω ↦ ‖X ω - μ[X | m] ω‖ ^ 2) μ :=
    hres.integrable_norm_pow two_ne_zero
  have hdiff_int : Integrable (fun ω ↦ ‖μ[X | m] ω - Z ω‖ ^ 2) μ :=
    hdiff.integrable_norm_pow two_ne_zero
  have h_pt : (fun ω ↦ ‖X ω - Z ω‖ ^ 2) = fun ω ↦
      (‖X ω - μ[X | m] ω‖ ^ 2 + ‖μ[X | m] ω - Z ω‖ ^ 2) +
        2 * inner ℝ (X ω - μ[X | m] ω) (μ[X | m] ω - Z ω) := by
    ext ω
    have hsplit : X ω - Z ω = (X ω - μ[X | m] ω) + (μ[X | m] ω - Z ω) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have hsum_int : Integrable (fun ω ↦ ‖X ω - μ[X | m] ω‖ ^ 2 + ‖μ[X | m] ω - Z ω‖ ^ 2) μ :=
    hres_int.add hdiff_int
  rw [h_pt, integral_add hsum_int ((integrable_inner_of_memLp_two hres hdiff).const_mul 2),
    integral_add hres_int hdiff_int, integral_const_mul,
    integral_inner_sub_condExp_eq_zero hm hX hdiff_m hdiff, mul_zero, add_zero]

/-- Variational $L^2$ optimality of conditional expectation: $\mu[X \mid m]$ minimizes
$\int \|X - Z\|^2\,\mathrm{d}\mu$ over all $m$-almost everywhere strongly measurable
$Z \in L^2(\mu; E)$. -/
theorem integral_norm_sub_condExp_sq_le [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → E}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hm hX hZm hZ]
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖μ[X | m] ω - Z ω‖]

/-- Almost-everywhere uniqueness of the Bayes-optimal $L^2$ estimator: an $m$-almost everywhere
strongly measurable $Z \in L^2(\mu; E)$ attains the minimum mean-square error
$\int \|X - \mu[X \mid m]\|^2\,\mathrm{d}\mu$ if and only if $Z = \mu[X \mid m]$ $\mu$-almost
everywhere. -/
theorem integral_norm_sub_sq_eq_condExp_iff [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → E}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ ↔ Z =ᵐ[μ] μ[X | m] := by
  have hcond : MemLp (μ[X | m]) 2 μ := (hX.condExp one_le_two)
  have hdiff : MemLp (fun ω ↦ μ[X | m] ω - Z ω) 2 μ := hcond.sub hZ
  rw [integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hm hX hZm hZ, add_eq_left,
    integral_norm_sq_eq_zero_iff_ae_eq_zero hdiff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω using (sub_eq_zero.mp hω).symm
  · filter_upwards [h] with ω hω using sub_eq_zero.mpr hω.symm

/-- Global minimizer characterization of conditional expectation: an $m$-strongly measurable
$Z \in L^2(\mu; E)$ satisfies $\int \|X - Z\|^2\,\mathrm{d}\mu \le \int \|X - W\|^2\,\mathrm{d}\mu$
for all $m$-strongly measurable $W \in L^2(\mu; E)$ if and only if $Z = \mu[X \mid m]$ $\mu$-almost
everywhere. -/
theorem forall_integral_norm_sub_sq_le_iff_ae_eq_condExp [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X Z : Ω → E} (hX : MemLp X 2 μ) (hZm : StronglyMeasurable[m] Z) (hZ : MemLp Z 2 μ) :
    (∀ W : Ω → E, StronglyMeasurable[m] W → MemLp W 2 μ →
      ∫ ω, ‖X ω - Z ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω - W ω‖ ^ 2 ∂μ) ↔ Z =ᵐ[μ] μ[X | m] := by
  refine ⟨fun hmin ↦ ?_, fun h_ae W hWm hW ↦ ?_⟩
  · have h_le := hmin (μ[X | m]) stronglyMeasurable_condExp (hX.condExp one_le_two)
    have h_ge := integral_norm_sub_condExp_sq_le hm hX hZm.aestronglyMeasurable hZ
    exact (integral_norm_sub_sq_eq_condExp_iff hm hX hZm.aestronglyMeasurable hZ).mp
      (le_antisymm h_le h_ge)
  · rw [(integral_norm_sub_sq_eq_condExp_iff hm hX hZm.aestronglyMeasurable hZ).mpr h_ae]
    exact integral_norm_sub_condExp_sq_le hm hX hWm.aestronglyMeasurable hW

/-- Norm decomposition for $L^2$ conditional expectation on a real Hilbert space:
$\int \|X - \mu[X \mid m]\|^2\,\mathrm{d}\mu = \int \|X\|^2\,\mathrm{d}\mu -
\int \|\mu[X \mid m]\|^2\,\mathrm{d}\mu$. -/
theorem integral_norm_sub_condExp_sq [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : Ω → E}
    (hX : MemLp X 2 μ) :
    ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ - ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ := by
  have h0 := integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hm hX
    (aestronglyMeasurable_const (b := (0 : E))) (MemLp.zero (p := 2))
  simp only [sub_zero] at h0
  linarith

/-- Expected squared-norm contraction under conditional expectation on a finite measure space:
$\int \|\mu[X \mid m]\|^2\,\mathrm{d}\mu \le \int \|X\|^2\,\mathrm{d}\mu$. -/
theorem integral_norm_condExp_sq_le [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : Ω → E}
    (hX : MemLp X 2 μ) :
    ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  linarith [integral_norm_sub_condExp_sq hm hX,
    integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖X ω - μ[X | m] ω‖]

end HilbertCondExp

/-! ### Scalar specialization of conditional expectation optimality -/

section RealCondExp

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- Scalar $L^2$ optimality of conditional expectation on $\mathbb{R}$: for any $m$-almost
everywhere strongly measurable $Z \in L^2(\mu; \mathbb{R})$,
$\int (X - \mu[X \mid m])^2\,\mathrm{d}\mu \le \int (X - Z)^2\,\mathrm{d}\mu$. -/
theorem integral_sub_condExp_sq_le [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sub_condExp_sq_le hm hX hZm hZ

/-- Almost-everywhere uniqueness of the scalar Bayes-optimal $L^2$ estimator on $\mathbb{R}$:
$\int (X - Z)^2\,\mathrm{d}\mu = \int (X - \mu[X \mid m])^2\,\mathrm{d}\mu$ if and only if
$Z = \mu[X \mid m]$ $\mu$-almost everywhere. -/
theorem integral_sub_sq_eq_condExp_iff [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, (X ω - Z ω) ^ 2 ∂μ = ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ↔ Z =ᵐ[μ] μ[X | m] := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sub_sq_eq_condExp_iff hm hX hZm hZ

/-- Scalar Pythagorean decomposition $\int (X - \mu[X \mid m])^2\,\mathrm{d}\mu =
\int X^2\,\mathrm{d}\mu - \int \mu[X \mid m]^2\,\mathrm{d}\mu$ on $\mathbb{R}$. -/
theorem integral_sub_condExp_sq [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ - ∫ ω, μ[X | m] ω ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sub_condExp_sq hm hX

/-- Scalar Nishimori cross-overlap identity $\int X \mu[X \mid m]\,\mathrm{d}\mu =
\int \mu[X \mid m]^2\,\mathrm{d}\mu$ on $\mathbb{R}$. -/
theorem integral_mul_condExp_eq_integral_sq [IsFiniteMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    ∫ ω, X ω * μ[X | m] ω ∂μ = ∫ ω, μ[X | m] ω ^ 2 ∂μ := by
  have h := integral_inner_condExp_self_eq_norm_sq hm hX
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    mul_comm, Real.norm_eq_abs, sq_abs] using h

end RealCondExp

/-! ### Per-coordinate Euclidean second moment, overlap, and minimum mean-square error -/

section EuclideanMMSE

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {d : ℕ}

/-- Per-coordinate Euclidean second moment
$\rho_X = \frac{1}{d} \int_\Omega \|X(\omega)\|_2^2\,\mathrm{d}\mu(\omega)$ on
`EuclideanSpace ℝ (Fin d)` (with $1 / 0 = 0$ at $d = 0$). -/
noncomputable def euclideanSecondMoment (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω, ‖X ω‖ ^ 2 ∂μ

/-- Unfolding equation for `ProbabilityTheory.euclideanSecondMoment`. -/
@[grind =] lemma euclideanSecondMoment_def (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    euclideanSecondMoment μ X = (1 / (d : ℝ)) * ∫ ω, ‖X ω‖ ^ 2 ∂μ := rfl

/-- The per-coordinate second moment vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma euclideanSecondMoment_zero_dim (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) :
    euclideanSecondMoment μ X = 0 := by
  simp [euclideanSecondMoment_def]

/-- The per-coordinate second moment vanishes under the zero measure. -/
@[simp, grind =] lemma euclideanSecondMoment_zero_measure (X : Ω → EuclideanSpace ℝ (Fin d)) :
    euclideanSecondMoment (0 : Measure[m₀] Ω) X = 0 := by
  simp [euclideanSecondMoment_def]

/-- The per-coordinate second moment of the zero random vector is zero. -/
@[simp, grind =] lemma euclideanSecondMoment_zero (μ : Measure[m₀] Ω) :
    euclideanSecondMoment μ (0 : Ω → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [euclideanSecondMoment_def]

/-- Negation invariance of `ProbabilityTheory.euclideanSecondMoment`. -/
@[simp, grind =] lemma euclideanSecondMoment_neg (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    euclideanSecondMoment μ (-X) = euclideanSecondMoment μ X := by
  simp [euclideanSecondMoment_def]

/-- Nonnegativity of `ProbabilityTheory.euclideanSecondMoment`. -/
lemma euclideanSecondMoment_nonneg (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanSecondMoment μ X :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Quadratic scalar homogeneity of `ProbabilityTheory.euclideanSecondMoment`. -/
lemma euclideanSecondMoment_smul (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    euclideanSecondMoment μ (c • X) = c ^ 2 * euclideanSecondMoment μ X := by
  simp only [euclideanSecondMoment_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, integral_const_mul]
  ring

/-- Per-coordinate Bayesian overlap
$q_X(m) = \frac{1}{d} \int_\Omega \|\mu[X \mid m](\omega)\|_2^2\,\mathrm{d}\mu(\omega)$ on
`EuclideanSpace ℝ (Fin d)` (with $1 / 0 = 0$ at $d = 0$). -/
noncomputable def bayesOverlap (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ

/-- Unfolding equation for `ProbabilityTheory.bayesOverlap`. -/
@[grind =] lemma bayesOverlap_def (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    bayesOverlap m μ X = (1 / (d : ℝ)) * ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ := rfl

/-- The per-coordinate Bayesian overlap vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma bayesOverlap_zero_dim (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) :
    bayesOverlap m μ X = 0 := by
  simp [bayesOverlap_def]

/-- The per-coordinate Bayesian overlap vanishes under the zero measure. -/
@[simp, grind =] lemma bayesOverlap_zero_measure (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    bayesOverlap m (0 : Measure[m₀] Ω) X = 0 := by
  simp [bayesOverlap_def]

/-- The per-coordinate Bayesian overlap of the zero random vector is zero. -/
@[simp, grind =] lemma bayesOverlap_zero (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) :
    bayesOverlap m μ (0 : Ω → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [bayesOverlap_def]

/-- Negation invariance of `ProbabilityTheory.bayesOverlap`. -/
@[simp, grind =] lemma bayesOverlap_neg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    bayesOverlap m μ (-X) = bayesOverlap m μ X := by
  rw [bayesOverlap_def, bayesOverlap_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [condExp_neg X (μ := μ) (m := m)] with ω hω
  rw [hω, Pi.neg_apply, norm_neg]

/-- Quadratic scalar homogeneity of `ProbabilityTheory.bayesOverlap`. -/
lemma bayesOverlap_smul (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    bayesOverlap m μ (c • X) = c ^ 2 * bayesOverlap m μ X := by
  rw [bayesOverlap_def, bayesOverlap_def]
  have h_ae : (fun ω ↦ ‖μ[c • X | m] ω‖ ^ 2) =ᵐ[μ] fun ω ↦ c ^ 2 * ‖μ[X | m] ω‖ ^ 2 := by
    filter_upwards [condExp_smul c X m (μ := μ)] with ω hω
    rw [hω, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_congr_ae h_ae, integral_const_mul]
  ring

/-- Per-coordinate minimum mean-square error
$\mathrm{mmse}(X \mid m) = \frac{1}{d} \int_\Omega \|X(\omega) - \mu[X \mid m](\omega)\|_2^2\,
\mathrm{d}\mu(\omega)$ on `EuclideanSpace ℝ (Fin d)` (with $1 / 0 = 0$ at $d = 0$). -/
noncomputable def mmse (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ

/-- Unfolding equation for `ProbabilityTheory.mmse`. -/
@[grind =] lemma mmse_def (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    mmse m μ X = (1 / (d : ℝ)) * ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ := rfl

/-- The per-coordinate MMSE vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma mmse_zero_dim (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) :
    mmse m μ X = 0 := by
  simp [mmse_def]

/-- The per-coordinate MMSE vanishes under the zero measure. -/
@[simp, grind =] lemma mmse_zero_measure (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    mmse m (0 : Measure[m₀] Ω) X = 0 := by
  simp [mmse_def]

/-- The per-coordinate MMSE of the zero random vector is zero. -/
@[simp, grind =] lemma mmse_zero (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) :
    mmse m μ (0 : Ω → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [mmse_def]

/-- Negation invariance of `ProbabilityTheory.mmse`. -/
@[simp, grind =] lemma mmse_neg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    mmse m μ (-X) = mmse m μ X := by
  rw [mmse_def, mmse_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [condExp_neg X (μ := μ) (m := m)] with ω hω
  rw [Pi.neg_apply, hω, Pi.neg_apply, show -X ω - -μ[X | m] ω = -(X ω - μ[X | m] ω) by abel,
    norm_neg]

/-- Quadratic scalar homogeneity of `ProbabilityTheory.mmse`. -/
lemma mmse_smul (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    mmse m μ (c • X) = c ^ 2 * mmse m μ X := by
  rw [mmse_def, mmse_def]
  have h_ae : (fun ω ↦ ‖(c • X) ω - μ[c • X | m] ω‖ ^ 2) =ᵐ[μ]
      fun ω ↦ c ^ 2 * ‖X ω - μ[X | m] ω‖ ^ 2 := by
    filter_upwards [condExp_smul c X m (μ := μ)] with ω hω
    rw [Pi.smul_apply, hω, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_congr_ae h_ae, integral_const_mul]
  ring

/-- Unconditionally, the per-coordinate Bayesian overlap $q_X(m)$ is nonnegative. -/
theorem bayesOverlap_nonneg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : 0 ≤ bayesOverlap m μ X :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Unconditionally, the per-coordinate minimum mean-square error $\mathrm{mmse}(X \mid m)$ is
nonnegative. -/
theorem mmse_nonneg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : 0 ≤ mmse m μ X :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Complementarity of per-coordinate minimum mean-square error and Bayesian overlap: on a finite
measure space with $m \le m_0$ and $X \in L^2(\mu; \mathbb{R}^d)$,
$\mathrm{mmse}(X \mid m) = \rho_X - q_X(m)$. -/
theorem mmse_eq_sub_bayesOverlap [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    mmse m μ X = euclideanSecondMoment μ X - bayesOverlap m μ X := by
  rw [mmse_def, euclideanSecondMoment_def, bayesOverlap_def, integral_norm_sub_condExp_sq hm hX,
    mul_sub]

/-- On a finite measure space with $m \le m_0$ and $X \in L^2(\mu; \mathbb{R}^d)$, the
per-coordinate Bayesian overlap never exceeds the per-coordinate second moment:
$q_X(m) \le \rho_X$. -/
theorem bayesOverlap_le_euclideanSecondMoment [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    bayesOverlap m μ X ≤ euclideanSecondMoment μ X := by
  linarith [mmse_eq_sub_bayesOverlap hm hX, mmse_nonneg m μ X]

/-- Without finiteness of $\mu$, the per-coordinate Bayesian overlap of
$X \in L^2(\mu; \mathbb{R}^d)$ vanishes if and only if $\mu[X \mid m] = 0$ $\mu$-almost
everywhere. -/
theorem bayesOverlap_eq_zero_iff {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    bayesOverlap m μ X = 0 ↔ μ[X | m] =ᵐ[μ] 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [bayesOverlap_zero_dim, true_iff]
    exact ae_of_all μ fun _ ↦ Subsingleton.elim _ _
  · have hd_ne : (1 : ℝ) / d ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd)
    rw [bayesOverlap_def, mul_eq_zero_iff_left hd_ne,
      integral_norm_sq_eq_zero_iff_ae_eq_zero (hX.condExp one_le_two)]

/-- Without finiteness of $\mu$, the per-coordinate minimum mean-square error of
$X \in L^2(\mu; \mathbb{R}^d)$ vanishes if and only if $X = \mu[X \mid m]$ $\mu$-almost
everywhere. -/
theorem mmse_eq_zero_iff {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    mmse m μ X = 0 ↔ X =ᵐ[μ] μ[X | m] := by
  by_cases hd : d = 0
  · subst hd
    simp only [mmse_zero_dim, true_iff]
    exact ae_of_all μ fun _ ↦ Subsingleton.elim _ _
  · have hd_ne : (1 : ℝ) / d ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd)
    rw [mmse_def, mul_eq_zero_iff_left hd_ne,
      integral_norm_sq_eq_zero_iff_ae_eq_zero (Z := fun ω ↦ X ω - μ[X | m] ω)
        (hX.sub (hX.condExp one_le_two))]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h] with ω hω using sub_eq_zero.mp hω
    · filter_upwards [h] with ω hω using sub_eq_zero.mpr hω

/-- Uninformative-observation characterization: on a finite measure space with $m \le m_0$ and
$X \in L^2(\mu; \mathbb{R}^d)$, $\mathrm{mmse}(X \mid m) = \rho_X$ if and only if
$\mu[X \mid m] = 0$ $\mu$-almost everywhere. -/
theorem mmse_eq_euclideanSecondMoment_iff [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    mmse m μ X = euclideanSecondMoment μ X ↔ μ[X | m] =ᵐ[μ] 0 := by
  rw [mmse_eq_sub_bayesOverlap hm hX, sub_eq_self, bayesOverlap_eq_zero_iff hX]

/-- Full-overlap characterization: on a finite measure space with $m \le m_0$ and
$X \in L^2(\mu; \mathbb{R}^d)$, $q_X(m) = \rho_X$ if and only if $X = \mu[X \mid m]$ $\mu$-almost
everywhere. -/
theorem bayesOverlap_eq_euclideanSecondMoment_iff [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    bayesOverlap m μ X = euclideanSecondMoment μ X ↔ X =ᵐ[μ] μ[X | m] := by
  rw [← mmse_eq_zero_iff hX, mmse_eq_sub_bayesOverlap hm hX, sub_eq_zero, eq_comm]

/-- Information monotonicity of minimum mean-square error: for sub-$\sigma$-algebras
$m_1 \le m_2 \le m_0$, conditioning on the finer $\sigma$-algebra $m_2$ yields smaller or equal
minimum mean-square error. -/
theorem mmse_anti_measurableSpace [IsFiniteMeasure μ] (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    mmse m₂ μ X ≤ mmse m₁ μ X := by
  rw [mmse_def, mmse_def]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_sub_condExp_sq_le hm₂ hX
      (stronglyMeasurable_condExp.mono hm₁).aestronglyMeasurable (hX.condExp one_le_two))
    (by positivity)

/-- Information monotonicity of Bayesian overlap: for sub-$\sigma$-algebras $m_1 \le m_2 \le m_0$,
conditioning on the finer $\sigma$-algebra $m_2$ yields larger or equal Bayesian overlap. -/
theorem bayesOverlap_mono_measurableSpace [IsFiniteMeasure μ] (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    bayesOverlap m₁ μ X ≤ bayesOverlap m₂ μ X := by
  linarith [mmse_eq_sub_bayesOverlap (hm₁.trans hm₂) hX, mmse_eq_sub_bayesOverlap hm₂ hX,
    mmse_anti_measurableSpace hm₁ hm₂ hX]

end EuclideanMMSE

/-! ### Observation pullback forms and deterministic data-processing inequalities -/

section EuclideanMMSEGiven

variable {Ω F : Type*} {m₀ : MeasurableSpace Ω} [mF : MeasurableSpace F] {μ : Measure[m₀] Ω}
  {d : ℕ}

/-- Per-coordinate Bayesian overlap $q_X(Y) := q_X(\sigma(Y))$ of $X$ given an observation map
$Y : \Omega \to F$. -/
noncomputable def bayesOverlapGiven (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) : ℝ :=
  bayesOverlap (mF.comap Y) μ X

/-- Unfolding equation for `ProbabilityTheory.bayesOverlapGiven`. -/
@[grind =] lemma bayesOverlapGiven_def (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    bayesOverlapGiven μ X Y = bayesOverlap (mF.comap Y) μ X := rfl

/-- Conditional Bayesian overlap vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma bayesOverlapGiven_zero_dim (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) (Y : Ω → F) :
    bayesOverlapGiven μ X Y = 0 := by
  simp [bayesOverlapGiven_def]

/-- Conditional Bayesian overlap vanishes under the zero measure. -/
@[simp, grind =] lemma bayesOverlapGiven_zero_measure
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    bayesOverlapGiven (0 : Measure[m₀] Ω) X Y = 0 := by
  simp [bayesOverlapGiven_def]

/-- Conditional Bayesian overlap of the zero random vector is zero. -/
@[simp, grind =] lemma bayesOverlapGiven_zero (μ : Measure[m₀] Ω) (Y : Ω → F) :
    bayesOverlapGiven μ (0 : Ω → EuclideanSpace ℝ (Fin d)) Y = 0 := by
  simp [bayesOverlapGiven_def]

/-- Negation invariance of `ProbabilityTheory.bayesOverlapGiven`. -/
@[simp, grind =] lemma bayesOverlapGiven_neg (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    bayesOverlapGiven μ (-X) Y = bayesOverlapGiven μ X Y := by
  simp [bayesOverlapGiven_def]

/-- Quadratic scalar homogeneity of `ProbabilityTheory.bayesOverlapGiven`. -/
lemma bayesOverlapGiven_smul (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    bayesOverlapGiven μ (c • X) Y = c ^ 2 * bayesOverlapGiven μ X Y :=
  bayesOverlap_smul (mF.comap Y) μ c X

/-- Per-coordinate minimum mean-square error
$\mathrm{mmse}(X \mid Y) := \mathrm{mmse}(X \mid \sigma(Y))$ of $X$ given an observation map
$Y : \Omega \to F$. -/
noncomputable def mmseGiven (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) : ℝ :=
  mmse (mF.comap Y) μ X

/-- Unfolding equation for `ProbabilityTheory.mmseGiven`. -/
@[grind =] lemma mmseGiven_def (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    mmseGiven μ X Y = mmse (mF.comap Y) μ X := rfl

/-- Conditional MMSE vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma mmseGiven_zero_dim (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) (Y : Ω → F) :
    mmseGiven μ X Y = 0 := by
  simp [mmseGiven_def]

/-- Conditional MMSE vanishes under the zero measure. -/
@[simp, grind =] lemma mmseGiven_zero_measure (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    mmseGiven (0 : Measure[m₀] Ω) X Y = 0 := by
  simp [mmseGiven_def]

/-- Conditional MMSE of the zero random vector is zero. -/
@[simp, grind =] lemma mmseGiven_zero (μ : Measure[m₀] Ω) (Y : Ω → F) :
    mmseGiven μ (0 : Ω → EuclideanSpace ℝ (Fin d)) Y = 0 := by
  simp [mmseGiven_def]

/-- Negation invariance of `ProbabilityTheory.mmseGiven`. -/
@[simp, grind =] lemma mmseGiven_neg (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    mmseGiven μ (-X) Y = mmseGiven μ X Y := by
  simp [mmseGiven_def]

/-- Quadratic scalar homogeneity of `ProbabilityTheory.mmseGiven`. -/
lemma mmseGiven_smul (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    mmseGiven μ (c • X) Y = c ^ 2 * mmseGiven μ X Y :=
  mmse_smul (mF.comap Y) μ c X

/-- Deterministic data-processing inequality for minimum mean-square error: post-processing a
measurable observation $Y$ by a measurable map $\psi : F \to G$ cannot decrease minimum mean-square
error. -/
theorem mmseGiven_le_comp {G : Type*} [MeasurableSpace G] [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F} (hY : Measurable Y)
    {ψ : F → G} (hψ : Measurable ψ) :
    mmseGiven μ X Y ≤ mmseGiven μ X (ψ ∘ Y) := by
  refine mmse_anti_measurableSpace ?_ hY.comap_le hX
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hψ.comap_le

/-- Deterministic data-processing inequality for Bayesian overlap: post-processing a measurable
observation $Y$ by a measurable map $\psi : F \to G$ cannot increase Bayesian overlap. -/
theorem bayesOverlapGiven_comp_le {G : Type*} [MeasurableSpace G] [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F} (hY : Measurable Y)
    {ψ : F → G} (hψ : Measurable ψ) :
    bayesOverlapGiven μ X (ψ ∘ Y) ≤ bayesOverlapGiven μ X Y := by
  refine bayesOverlap_mono_measurableSpace ?_ hY.comap_le hX
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hψ.comap_le

end EuclideanMMSEGiven

section CoordinatewiseAbsAndWitnesses

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {d : ℕ}

/-- Coordinatewise-modulus data-processing inequality for minimum mean-square error: observing
coordinatewise magnitudes $|Y(\omega)_i|$ of $Y : \Omega \to \iota \to \mathbb{R}$ yields minimum
mean-square error at least as large as observing $Y$. -/
theorem mmseGiven_le_abs [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) {Y : Ω → ι → ℝ} (hY : Measurable Y) :
    mmseGiven μ X Y ≤ mmseGiven μ X (fun ω i ↦ |Y ω i|) :=
  mmseGiven_le_comp (ψ := fun y i ↦ |y i|) hX hY
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).norm)

/-- Coordinatewise-modulus data-processing inequality for Bayesian overlap: observing
coordinatewise magnitudes $|Y(\omega)_i|$ of $Y : \Omega \to \iota \to \mathbb{R}$ yields Bayesian
overlap at most that of observing $Y$. -/
theorem bayesOverlapGiven_abs_le [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) {Y : Ω → ι → ℝ} (hY : Measurable Y) :
    bayesOverlapGiven μ X (fun ω i ↦ |Y ω i|) ≤ bayesOverlapGiven μ X Y :=
  bayesOverlapGiven_comp_le (ψ := fun y i ↦ |y i|) hX hY
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).norm)

/-- Nontrivial witness on `Bool`: under the uniform two-point measure on `Bool` with an antipodal
signal in `EuclideanSpace ℝ (Fin 1)`, conditioning on the ambient $\sigma$-algebra achieves zero
minimum mean-square error while conditioning on the trivial $\sigma$-algebra yields strictly
positive minimum mean-square error equal to the prior second moment. -/
theorem exists_nontrivial_mmse_strict_lt :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (X : Bool → EuclideanSpace ℝ (Fin 1)),
      MemLp X 2 μ ∧ mmse (inferInstance : MeasurableSpace Bool) μ X = 0 ∧ 0 < mmse ⊥ μ X ∧
        mmse ⊥ μ X = euclideanSecondMoment μ X := by
  let w : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let μ : Measure Bool := w • Measure.dirac true + w • Measure.dirac false
  have hw_lt : w < ⊤ := ENNReal.inv_lt_top.mpr two_pos
  have hw_fin_t : IsFiniteMeasure (w • Measure.dirac true) := ⟨by simp [hw_lt]⟩
  have hw_fin_f : IsFiniteMeasure (w • Measure.dirac false) := ⟨by simp [hw_lt]⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, w, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  let epos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let X : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then epos else -epos
  have hnorm_epos : ‖epos‖ = 1 := by
    have hsq : ‖epos‖ ^ 2 = 1 := by simp [epos, PiLp.norm_sq_eq_of_L2]
    nlinarith [norm_nonneg epos]
  have hX : MemLp X 2 μ := by
    refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all μ fun b ↦ ?_)
    cases b <;> simp [X, hnorm_epos]
  have hmmse_top : mmse (inferInstance : MeasurableSpace Bool) μ X = 0 := by
    rw [mmse_eq_zero_iff hX]
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
      StronglyMeasurable.of_discrete (hX.integrable one_le_two)).symm
  have hint_zero : ∫ b, X b ∂μ = 0 := by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [X, smul_neg]
  have hcond_bot : μ[X | (⊥ : MeasurableSpace Bool)] =ᵐ[μ] 0 := by
    refine Filter.EventuallyEq.of_eq ?_
    ext b i
    rw [condExp_bot, hint_zero]
    simp
  have hmmse_bot_eq : mmse ⊥ μ X = euclideanSecondMoment μ X :=
    (mmse_eq_euclideanSecondMoment_iff bot_le hX).mpr hcond_bot
  have hrho : euclideanSecondMoment μ X = 1 := by
    have hnormX : (fun b : Bool ↦ ‖X b‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext b; cases b <;> simp [X, hnorm_epos]
    rw [euclideanSecondMoment_def, hnormX, integral_const, probReal_univ]
    norm_num
  refine ⟨μ, hprob, X, hX, hmmse_top, ?_, hmmse_bot_eq⟩
  rw [hmmse_bot_eq, hrho]
  exact zero_lt_one

end CoordinatewiseAbsAndWitnesses

end ProbabilityTheory
