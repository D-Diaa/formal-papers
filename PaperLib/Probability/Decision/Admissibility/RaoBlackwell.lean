module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Banach-Space Convex and Hilbert-Space Pythagorean Rao–Blackwellization

Conditional-expectation tower property, pointwise almost-everywhere and integrated Banach-space
convex Rao–Blackwell inequalities (for lower semicontinuous and continuous convex losses), and
Hilbert-space Pythagorean variance decomposition with exact almost-everywhere equality condition.

## Main declarations

- `ProbabilityTheory.integral_condExp_eq`: tower property preserving Bochner expectation under
  conditioning on a sub-$\sigma$-algebra.
- `ProbabilityTheory.map_condExp_le_ae`, `ProbabilityTheory.integral_comp_condExp_le`,
  `ProbabilityTheory.integral_comp_condExp_le_of_continuous`: pointwise almost-everywhere and
  integrated Banach-space convex Rao–Blackwell inequalities.
- `ProbabilityTheory.integral_norm_sub_sq_eq_add_condExp`,
  `ProbabilityTheory.integral_norm_condExp_sub_sq_le`,
  `ProbabilityTheory.integral_norm_condExp_sub_sq_eq_iff`: Hilbert-space Pythagorean variance
  reduction and necessary-and-sufficient almost-everywhere equality characterization.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace ProbabilityTheory

section Banach

variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Rao–Blackwell expectation preservation (tower property): conditioning an estimator
$\delta : \Omega \to E$ on a sub-$\sigma$-algebra $m \le m_0$ preserves its Bochner expectation
whenever $\mu|_m$ is $\sigma$-finite. -/
theorem integral_condExp_eq (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (δ : Ω → E) :
    ∫ ω, μ[δ | m] ω ∂μ = ∫ ω, δ ω ∂μ :=
  integral_condExp hm

/-- Pointwise almost-everywhere Banach-space Rao–Blackwell inequality: for an integrable estimator
$\delta : \Omega \to E$ and a lower semicontinuous convex loss $L : E \to \mathbb{R}$ with
$L \circ \delta$ integrable, $L(\mathbb{E}_\mu[\delta \mid m]) \le \mathbb{E}_\mu[L(\delta) \mid m]$
$\mu$-almost everywhere. -/
theorem map_condExp_le_ae (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {δ : Ω → E} (hδ : Integrable δ μ) {L : E → ℝ} (hcvx : ConvexOn ℝ univ L)
    (hlsc : LowerSemicontinuous L) (hLδ : Integrable (L ∘ δ) μ) :
    L ∘ μ[δ | m] ≤ᵐ[μ] μ[L ∘ δ | m] :=
  hcvx.map_condExp_le_univ hm hlsc hδ hLδ

/-- Integrated Banach-space convex Rao–Blackwell inequality for lower semicontinuous convex loss:
if $\delta$, $L \circ \delta$, and $L \circ \mathbb{E}_\mu[\delta \mid m]$ are $\mu$-integrable,
then $\int L(\mathbb{E}_\mu[\delta \mid m])\,d\mu \le \int L(\delta)\,d\mu$. -/
theorem integral_comp_condExp_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {δ : Ω → E} (hδ : Integrable δ μ) {L : E → ℝ} (hcvx : ConvexOn ℝ univ L)
    (hlsc : LowerSemicontinuous L) (hLδ : Integrable (L ∘ δ) μ)
    (hLcond : Integrable (L ∘ μ[δ | m]) μ) :
    ∫ ω, L (μ[δ | m] ω) ∂μ ≤ ∫ ω, L (δ ω) ∂μ := by
  calc ∫ ω, (L ∘ μ[δ | m]) ω ∂μ
      ≤ ∫ ω, μ[L ∘ δ | m] ω ∂μ :=
        integral_mono_ae hLcond integrable_condExp (map_condExp_le_ae hm hδ hcvx hlsc hLδ)
    _ = ∫ ω, (L ∘ δ) ω ∂μ := integral_condExp hm

/-- Integrated Banach-space convex Rao–Blackwell inequality for continuous convex loss $L$. -/
theorem integral_comp_condExp_le_of_continuous (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {δ : Ω → E} (hδ : Integrable δ μ) {L : E → ℝ} (hcvx : ConvexOn ℝ univ L)
    (hcont : Continuous L) (hLδ : Integrable (L ∘ δ) μ)
    (hLcond : Integrable (L ∘ μ[δ | m]) μ) :
    ∫ ω, L (μ[δ | m] ω) ∂μ ≤ ∫ ω, L (δ ω) ∂μ :=
  integral_comp_condExp_le hm hδ hcvx hcont.lowerSemicontinuous hLδ hLcond

end Banach

section Hilbert

variable {Ω H : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Hilbert-space Pythagorean Rao–Blackwell decomposition: for $\delta \in \mathcal{L}^2(\mu; H)$,
a sub-$\sigma$-algebra $m \le m_0$, and any target vector $\vartheta \in H$,
$\int \|\delta - \vartheta\|^2\,d\mu = \int \|\mathbb{E}[\delta \mid m] - \vartheta\|^2\,d\mu +
\int \|\delta - \mathbb{E}[\delta \mid m]\|^2\,d\mu$. -/
theorem integral_norm_sub_sq_eq_add_condExp (hm : m ≤ m₀)
    {δ : Ω → H} (hδ : MemLp δ 2 μ) (ϑ : H) :
    ∫ ω, ‖δ ω - ϑ‖ ^ 2 ∂μ =
      ∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ + ∫ ω, ‖δ ω - μ[δ | m] ω‖ ^ 2 ∂μ := by
  have hϑ : MemLp (fun _ : Ω ↦ ϑ) 2 μ := memLp_const ϑ
  have hcond_ae : (condExpL2 H ℝ hm (hδ.toLp δ) : Ω → H) =ᵐ[μ] μ[δ | m] :=
    hδ.condExpL2_ae_eq_condExp hm
  have hcond : MemLp (μ[δ | m]) 2 μ :=
    (Lp.memLp (condExpL2 H ℝ hm (hδ.toLp δ) : Lp H 2 μ)).ae_eq hcond_ae
  have hu : MemLp (fun ω ↦ μ[δ | m] ω - ϑ) 2 μ := hcond.sub hϑ
  have hv : MemLp (fun ω ↦ δ ω - μ[δ | m] ω) 2 μ := hδ.sub hcond
  have hu_int : Integrable (fun ω ↦ ‖μ[δ | m] ω - ϑ‖ ^ 2) μ := hu.integrable_norm_pow two_ne_zero
  have hv_int : Integrable (fun ω ↦ ‖δ ω - μ[δ | m] ω‖ ^ 2) μ := hv.integrable_norm_pow two_ne_zero
  have hu_meas : AEStronglyMeasurable[m] (hu.toLp (fun ω ↦ μ[δ | m] ω - ϑ)) μ := by
    have hm_cond : AEStronglyMeasurable[m] (μ[δ | m]) μ :=
      stronglyMeasurable_condExp.aestronglyMeasurable
    exact (hm_cond.sub aestronglyMeasurable_const).congr hu.coeFn_toLp.symm
  have hv_ae : (hv.toLp (fun ω ↦ δ ω - μ[δ | m] ω) : Ω → H) =ᵐ[μ]
      ((hδ.toLp δ - (condExpL2 H ℝ hm (hδ.toLp δ) : Lp H 2 μ) : Lp H 2 μ) : Ω → H) := by
    refine hv.coeFn_toLp.trans ?_
    refine (Filter.EventuallyEq.sub hδ.coeFn_toLp.symm hcond_ae.symm).trans ?_
    exact (Lp.coeFn_sub (hδ.toLp δ) (condExpL2 H ℝ hm (hδ.toLp δ) : Lp H 2 μ)).symm
  have hv_lp_eq : hv.toLp (fun ω ↦ δ ω - μ[δ | m] ω) =
      hδ.toLp δ - (condExpL2 H ℝ hm (hδ.toLp δ) : Lp H 2 μ) :=
    Lp.ext_iff.2 hv_ae
  have huv_int : Integrable (fun ω ↦ ⟪μ[δ | m] ω - ϑ, δ ω - μ[δ | m] ω⟫_ℝ) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp (fun ω ↦ μ[δ | m] ω - ϑ))
      (hv.toLp (fun ω ↦ δ ω - μ[δ | m] ω))).congr ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  have horth : ∫ ω, ⟪μ[δ | m] ω - ϑ, δ ω - μ[δ | m] ω⟫_ℝ ∂μ = 0 := by
    have h1 : ⟪hu.toLp (fun ω ↦ μ[δ | m] ω - ϑ), hv.toLp (fun ω ↦ δ ω - μ[δ | m] ω)⟫_ℝ = 0 := by
      rw [hv_lp_eq, real_inner_comm, inner_sub_left,
        inner_condExpL2_eq_inner_fun hm (hδ.toLp δ) _ hu_meas, sub_self]
    rw [L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω hωu hωv
    rw [hωu, hωv]
  have hexp : ∀ ω, ‖δ ω - ϑ‖ ^ 2 =
      (‖μ[δ | m] ω - ϑ‖ ^ 2 + ‖δ ω - μ[δ | m] ω‖ ^ 2) +
        2 * ⟪μ[δ | m] ω - ϑ, δ ω - μ[δ | m] ω⟫_ℝ := fun ω ↦ by
    have hsplit : δ ω - ϑ = (μ[δ | m] ω - ϑ) + (δ ω - μ[δ | m] ω) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  calc ∫ ω, ‖δ ω - ϑ‖ ^ 2 ∂μ
      = ∫ ω, ((‖μ[δ | m] ω - ϑ‖ ^ 2 + ‖δ ω - μ[δ | m] ω‖ ^ 2) +
          2 * ⟪μ[δ | m] ω - ϑ, δ ω - μ[δ | m] ω⟫_ℝ) ∂μ :=
        integral_congr_ae (ae_of_all _ hexp)
    _ = ∫ ω, (‖μ[δ | m] ω - ϑ‖ ^ 2 + ‖δ ω - μ[δ | m] ω‖ ^ 2) ∂μ +
          ∫ ω, 2 * ⟪μ[δ | m] ω - ϑ, δ ω - μ[δ | m] ω⟫_ℝ ∂μ :=
        integral_add (hu_int.add hv_int) (huv_int.const_mul 2)
    _ = ∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ + ∫ ω, ‖δ ω - μ[δ | m] ω‖ ^ 2 ∂μ := by
        rw [integral_add hu_int hv_int, integral_const_mul, horth, mul_zero, add_zero]

/-- Hilbert-space squared-error Rao–Blackwell inequality: conditioning
$\delta \in \mathcal{L}^2(\mu; H)$ on $m \le m_0$ never increases expected squared norm error
around any $\vartheta \in H$. -/
theorem integral_norm_condExp_sub_sq_le (hm : m ≤ m₀)
    {δ : Ω → H} (hδ : MemLp δ 2 μ) (ϑ : H) :
    ∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ ≤ ∫ ω, ‖δ ω - ϑ‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_sq_eq_add_condExp hm hδ ϑ]
  have hnonneg : 0 ≤ ∫ ω, ‖δ ω - μ[δ | m] ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Necessary and sufficient condition for equality in Hilbert-space Rao–Blackwellization:
$\int \|\mathbb{E}[\delta \mid m] - \vartheta\|^2\,d\mu = \int \|\delta - \vartheta\|^2\,d\mu$ holds
if and only if $\delta = \mathbb{E}[\delta \mid m]$ $\mu$-almost everywhere. -/
theorem integral_norm_condExp_sub_sq_eq_iff (hm : m ≤ m₀)
    {δ : Ω → H} (hδ : MemLp δ 2 μ) (ϑ : H) :
    ∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ = ∫ ω, ‖δ ω - ϑ‖ ^ 2 ∂μ ↔ δ =ᵐ[μ] μ[δ | m] := by
  have hcond_ae : (condExpL2 H ℝ hm (hδ.toLp δ) : Ω → H) =ᵐ[μ] μ[δ | m] :=
    hδ.condExpL2_ae_eq_condExp hm
  have hcond : MemLp (μ[δ | m]) 2 μ :=
    (Lp.memLp (condExpL2 H ℝ hm (hδ.toLp δ) : Lp H 2 μ)).ae_eq hcond_ae
  have hv_int : Integrable (fun ω ↦ ‖δ ω - μ[δ | m] ω‖ ^ 2) μ :=
    (hδ.sub hcond).integrable_norm_pow two_ne_zero
  rw [integral_norm_sub_sq_eq_add_condExp hm hδ ϑ]
  have heq0 : (∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ =
      ∫ ω, ‖μ[δ | m] ω - ϑ‖ ^ 2 ∂μ + ∫ ω, ‖δ ω - μ[δ | m] ω‖ ^ 2 ∂μ) ↔
      ∫ ω, ‖δ ω - μ[δ | m] ω‖ ^ 2 ∂μ = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq0, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hv_int]
  simp only [Filter.EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end Hilbert

end ProbabilityTheory
