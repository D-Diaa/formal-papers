module

public import PaperLib.Statistics.Asymptotic.HigherOrderBias.CoxSnell
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Uniform

/-!
# Vitali Convergence, Higher-Order Bias Expansion, and Two-Dimensional Witness

This module builds on `PaperLib.Statistics.Asymptotic.HigherOrderBias.CoxSnell` to upgrade
convergence in probability of the scaled estimator difference $n(\hat{\theta}_{\mathrm{pen}, n} -
\hat{\theta}_{\mathrm{MLE}, n})$ to $L^1$ and expectation convergence via Vitali's convergence
theorem, derive the $O(n^{-1})$ first-order bias shift identity, and verify the full pipeline on
a private two-dimensional anisotropic curved-family non-vacuity witness:

1. **Vitali $L^1$ convergence and $O(n^{-1})$ first-order bias shift**: defines the vector-valued
   estimator bias `PaperLib.Statistics.vecEstimatorBias`, proves Vitali's convergence theorem
   `PaperLib.Statistics.tendsto_integral_of_uniformIntegrable_tendstoInMeasure` and a second-moment
   uniform integrability criterion `PaperLib.Statistics.uniformIntegrable_one_of_sq_integral_le`,
   deduces scaled expectation convergence
   `PaperLib.Statistics.tendsto_integral_penalizedSubMLE_scaled`, and combines this with the
   Cox--Snell MLE bias expansion to establish
   `PaperLib.Statistics.tendsto_bias_sub_coxSnell_sub_penalty` and its local cubic-remainder
   counterpart `PaperLib.Statistics.tendsto_bias_sub_coxSnell_sub_penalty_of_cubicBound`:
   $n\bigl(\mathrm{Bias}(\hat{\theta}_{\mathrm{pen}, n}, \theta_0) -
   n^{-1}(b_{\mathrm{CS}}(\theta_0) + I(\theta_0)^{-1}\mathbf{a}(\theta_0))\bigr) \to 0$.
2. **Private two-dimensional anisotropic witness**: constructs a private non-vacuity witness on a
   two-dimensional anisotropic Gamma-rate exponential family over a four-point Rademacher product
   space, exhibiting non-vanishing Cox--Snell bias $b_{\mathrm{CS}} = (1/4, 1/9)$, vanishing
   Jeffreys-centered penalty gradient under Jeffreys' prior, determinant-prior cancellation
   $b_{\mathrm{CS}} + I(\theta_0)^{-1}\mathbf{a}(\theta_0) = 0$, local cubic derivative control,
   and exact finite-sample bias elimination for $n \ge 1$.

## Main declarations

* `PaperLib.Statistics.vecEstimatorBias`, `PaperLib.Statistics.vecEstimatorBias_def`,
  `PaperLib.Statistics.vecEstimatorBias_apply`,
  `PaperLib.Statistics.vecEstimatorBias_eq_integral_sub`.
* `PaperLib.Statistics.tendsto_integral_of_uniformIntegrable_tendstoInMeasure`,
  `PaperLib.Statistics.uniformIntegrable_one_of_sq_integral_le`.
* `PaperLib.Statistics.tendsto_integral_penalizedSubMLE_scaled`,
  `PaperLib.Statistics.tendsto_bias_sub_coxSnell_sub_penalty`,
  `PaperLib.Statistics.tendsto_bias_sub_coxSnell_sub_penalty_of_cubicBound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology Matrix

namespace PaperLib.Statistics

/-! ### 1. Vitali Convergence and $O(n^{-1})$ First-Order Bias Shift -/

section VitaliAndBiasExpansion

/-- Vector-valued estimator bias `Bias(θ_hat, θ₀; P) = ∫ ω, θ_hat ω - θ₀ ∂P` in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def vecEstimatorBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (θ_hat : Ω → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, θ_hat ω - θ₀ ∂P

/-- Definitional formula for `PaperLib.Statistics.vecEstimatorBias`. -/
theorem vecEstimatorBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) :
    vecEstimatorBias P θ_hat = fun θ₀ ↦ ∫ ω, θ_hat ω - θ₀ ∂P :=
  rfl

/-- Evaluation formula for `PaperLib.Statistics.vecEstimatorBias`. -/
@[simp, grind =]
theorem vecEstimatorBias_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (θ_hat : Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    vecEstimatorBias P θ_hat θ₀ = ∫ ω, θ_hat ω - θ₀ ∂P :=
  rfl

/-- On a probability space, `vecEstimatorBias P θ_hat θ₀` equals `(∫ ω, θ_hat ω ∂P) - θ₀`
whenever `θ_hat` is `P`-integrable. -/
theorem vecEstimatorBias_eq_integral_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {θ_hat : Ω → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (h_int : Integrable θ_hat P) :
    vecEstimatorBias P θ_hat θ₀ = (∫ ω, θ_hat ω ∂P) - θ₀ := by
  rw [vecEstimatorBias_apply, integral_sub h_int (integrable_const θ₀), integral_const,
    probReal_univ, one_smul]

/-- **Vitali $L^1$ convergence theorem for constant limits**: if `X` is `L^1`-uniformly
integrable on a probability space `(Ω, P)` and converges in measure to a constant vector `v`,
then `∫ ω, X n ω ∂P → v`. -/
theorem tendsto_integral_of_uniformIntegrable_tendstoInMeasure {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : ℕ → Ω → E} {v : E}
    (hUI : UniformIntegrable X 1 P)
    (hX : TendstoInMeasure P X atTop (fun _ ↦ v)) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 v) := by
  have hLp : Tendsto (fun n ↦ eLpNorm (X n - fun _ ↦ v) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n ↦ hUI.aestronglyMeasurable n) (memLp_const v) hUI.unifIntegrable hX
  have hInt : ∀ n, Integrable (X n) P := fun n ↦ memLp_one_iff_integrable.mp (hUI.memLp n)
  have hL1 := tendsto_integral_of_L1' (fun _ ↦ v) (Eventually.of_forall hInt) hLp
  rw [integral_const, probReal_univ, one_smul] at hL1
  exact hL1

/-- **Second-moment uniform integrability criterion**: on a finite measure space, a sequence of
a.e. strongly measurable functions with uniformly bounded second moments `∫ ‖X n ω‖^2 ∂P ≤ M` is
`L^1`-uniformly integrable. -/
theorem uniformIntegrable_one_of_sq_integral_le {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E]
    {X : ℕ → Ω → E} {M : ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hint2 : ∀ n, Integrable (fun ω ↦ ‖X n ω‖ ^ 2) P)
    (hbd : ∀ n, ∫ ω, ‖X n ω‖ ^ 2 ∂P ≤ M) :
    UniformIntegrable X 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hmeas fun ε hε ↦ ?_
  let δ : ℝ := (min ε 1).toReal
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hmin_lt_top : min ε 1 < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hmin_pos.ne' hmin_lt_top.ne
  have hδ_le : ENNReal.ofReal δ ≤ ε := by
    rw [ENNReal.ofReal_toReal hmin_lt_top.ne]
    exact min_le_left _ _
  let C : ℝ≥0 := ⟨max 1 (M / δ), by positivity⟩
  have hC_pos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M / δ))
  have hCM : M / δ ≤ C := le_max_right 1 (M / δ)
  have hinvM : (C : ℝ)⁻¹ * M ≤ δ := by
    have hM_le : M ≤ δ * C := (div_le_iff₀' hδ_pos).mp hCM
    calc (C : ℝ)⁻¹ * M ≤ (C : ℝ)⁻¹ * (δ * C) := mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = δ := by field_simp [hC_pos.ne']
  refine ⟨C, fun n ↦ ?_⟩
  have hind_meas : AEStronglyMeasurable ({ω | C ≤ ‖X n ω‖₊}.indicator (X n)) P :=
    (hmeas n).indicator₀
      (nullMeasurableSet_le aemeasurable_const (hmeas n).nnNorm.aemeasurable)
  rw [eLpNorm_one_eq_lintegral_eNorm hind_meas]
  have hpoint : ∀ ω, ‖{ω | C ≤ ‖X n ω‖₊}.indicator (X n) ω‖ₑ ≤
      ENNReal.ofReal ((C : ℝ)⁻¹ * ‖X n ω‖ ^ 2) := by
    intro ω
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hω : C ≤ ‖X n ω‖₊
    · have hC_le : (C : ℝ) ≤ ‖X n ω‖ := by simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hω
      rw [Set.indicator_of_mem hω]
      calc ‖X n ω‖ = (C : ℝ)⁻¹ * ((C : ℝ) * ‖X n ω‖) := by field_simp [hC_pos.ne']
        _ ≤ (C : ℝ)⁻¹ * (‖X n ω‖ * ‖X n ω‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
              (by positivity)
        _ = (C : ℝ)⁻¹ * ‖X n ω‖ ^ 2 := by ring
    · rw [Set.indicator_of_notMem hω, norm_zero]
      positivity
  calc ∫⁻ ω, ‖{ω | C ≤ ‖X n ω‖₊}.indicator (X n) ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((C : ℝ)⁻¹ * ‖X n ω‖ ^ 2) ∂P := lintegral_mono hpoint
    _ = ENNReal.ofReal (∫ ω, (C : ℝ)⁻¹ * ‖X n ω‖ ^ 2 ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hint2 n).const_mul _)
          (Eventually.of_forall fun _ ↦ by positivity)]
    _ = ENNReal.ofReal ((C : ℝ)⁻¹ * ∫ ω, ‖X n ω‖ ^ 2 ∂P) := by rw [integral_const_mul]
    _ ≤ ENNReal.ofReal ((C : ℝ)⁻¹ * M) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbd n) (by positivity))
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hinvM
    _ ≤ ε := hδ_le

/-- **Scaled expectation and bias-difference convergence**: if `n • (θ_pen n - θ_mle n)` is
`L^1`-uniformly integrable and converges in probability to `I₀⁻¹ a(θ₀)`, then
`∫ n • (θ_pen n - θ_mle n) dP → I₀⁻¹ a(θ₀)` and (for integrable `θ_mle`)
`n • (Bias(θ_pen n, θ₀) - Bias(θ_mle n, θ₀)) → I₀⁻¹ a(θ₀)`. -/
theorem tendsto_integral_penalizedSubMLE_scaled {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    (hUI : UniformIntegrable (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω)) 1 P)
    (h_inMeas : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)))
    (h_mle_int : ∀ᶠ n in atTop, Integrable (θ_mle n) P) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, (n : ℝ) • (θ_pen n ω - θ_mle n ω) ∂P)
      atTop (𝓝 (I₀⁻¹.toEuclideanLin (a θ₀))) ∧
    Tendsto (fun (n : ℕ) ↦
        (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ - vecEstimatorBias P (θ_mle n) θ₀))
      atTop (𝓝 (I₀⁻¹.toEuclideanLin (a θ₀))) := by
  have h_int_lim : Tendsto (fun (n : ℕ) ↦ ∫ ω, (n : ℝ) • (θ_pen n ω - θ_mle n ω) ∂P)
      atTop (𝓝 (I₀⁻¹.toEuclideanLin (a θ₀))) :=
    tendsto_integral_of_uniformIntegrable_tendstoInMeasure hUI h_inMeas
  refine ⟨h_int_lim, h_int_lim.congr' ?_⟩
  filter_upwards [h_mle_int, eventually_ge_atTop 1] with n hmle hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_scaled_int : Integrable (fun ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω)) P :=
    memLp_one_iff_integrable.mp (hUI.memLp n)
  have h_diff_int : Integrable (fun ω ↦ θ_pen n ω - θ_mle n ω) P := by
    have h1 := h_scaled_int.smul (n : ℝ)⁻¹
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have h_pen_int : Integrable (θ_pen n) P := by
    have h1 := hmle.add h_diff_int
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    abel
  have hmle_sub_int : Integrable (fun ω ↦ θ_mle n ω - θ₀) P := hmle.sub (integrable_const θ₀)
  have hpen_sub_int : Integrable (fun ω ↦ θ_pen n ω - θ₀) P := h_pen_int.sub (integrable_const θ₀)
  rw [vecEstimatorBias_apply, vecEstimatorBias_apply, ← integral_sub hpen_sub_int hmle_sub_int,
    ← integral_smul]
  congr 1 with ω
  simp only [sub_sub_sub_cancel_right]

/-- **$O(n^{-1})$ first-order bias shift**: combining `PaperLib.Statistics.vecEstimatorBias` with
`L^1`-uniform integrability and convergence in measure of `n • (θ_pen n - θ_mle n)` and the
Cox--Snell MLE bias expansion `n • Bias(θ_mle n, θ₀) - b_cs → 0`, both
`n • (Bias(θ_pen n, θ₀) - (Bias(θ_mle n, θ₀) + n⁻¹ • I₀⁻¹ a(θ₀))) → 0` and
`n • (Bias(θ_pen n, θ₀) - n⁻¹ • (b_cs + I₀⁻¹ a(θ₀))) → 0` hold. -/
theorem tendsto_bias_sub_coxSnell_sub_penalty {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ b_cs : EuclideanSpace ℝ (Fin d)} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    (hUI : UniformIntegrable (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω)) 1 P)
    (h_inMeas : TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
      atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (a θ₀)))
    (h_mle_int : ∀ᶠ n in atTop, Integrable (θ_mle n) P)
    (h_mle_bias : Tendsto (fun (n : ℕ) ↦
      (n : ℝ) • vecEstimatorBias P (θ_mle n) θ₀ - b_cs) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (vecEstimatorBias P (θ_mle n) θ₀ + (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (n : ℝ)⁻¹ • (b_cs + I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) := by
  have h_diff := (tendsto_integral_penalizedSubMLE_scaled hUI h_inMeas h_mle_int).2
  have h_part1 : Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (vecEstimatorBias P (θ_mle n) θ₀ + (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) := by
    have h_sub : Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
        vecEstimatorBias P (θ_mle n) θ₀) - I₀⁻¹.toEuclideanLin (a θ₀)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        h_diff.sub (tendsto_const_nhds (x := I₀⁻¹.toEuclideanLin (a θ₀)))
    refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul,
      sub_add_eq_sub_sub]
  refine ⟨h_part1, ?_⟩
  have h_sum : Tendsto (fun (n : ℕ) ↦
      ((n : ℝ) • vecEstimatorBias P (θ_mle n) θ₀ - b_cs) +
      (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
        (vecEstimatorBias P (θ_mle n) θ₀ + (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) := by
    simpa only [add_zero] using h_mle_bias.add h_part1
  refine h_sum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h_lhs : ((n : ℝ) • vecEstimatorBias P (θ_mle n) θ₀ - b_cs) +
      (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
        (vecEstimatorBias P (θ_mle n) θ₀ + (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀))) =
      (n : ℝ) • vecEstimatorBias P (θ_pen n) θ₀ - (b_cs + I₀⁻¹.toEuclideanLin (a θ₀)) := by
    rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
    abel
  have h_rhs : (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (n : ℝ)⁻¹ • (b_cs + I₀⁻¹.toEuclideanLin (a θ₀))) =
      (n : ℝ) • vecEstimatorBias P (θ_pen n) θ₀ - (b_cs + I₀⁻¹.toEuclideanLin (a θ₀)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  rw [h_lhs, h_rhs]

/-- **First-order bias shift under local third-derivative and second-moment bounds**:
combines `PaperLib.Statistics.tendsto_postInversion_taylorRemainder_of_cubicBound`,
`PaperLib.Statistics.uniformIntegrable_one_of_sq_integral_le`, and
`PaperLib.Statistics.tendsto_bias_sub_coxSnell_sub_penalty` directly from local cubic derivative
bounds and a uniform second-moment bound on `n • (θ_pen n - θ_mle n)`. -/
theorem tendsto_bias_sub_coxSnell_sub_penalty_of_cubicBound {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    {θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ b_cs : EuclideanSpace ℝ (Fin d)} {I₀ : Matrix (Fin d) (Fin d) ℝ}
    {r C M_bd : ℝ} (hr : 0 < r)
    (h_diff2 : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r, DifferentiableAt ℝ (gradient (ℓ n ω)) ϑ)
    (h_diff3 : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r,
      DifferentiableAt ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ)
    (h_cubic : ∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r,
      ‖fderiv ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ‖ ≤ C * (n : ℝ))
    (hI₀ : I₀.PosDef) (ha_cont : ContinuousAt a θ₀)
    (h_mle_score : ∀ n ω, gradient (ℓ n ω) (θ_mle n ω) = 0)
    (h_pen_score : ∀ n ω, gradient (ℓ n ω) (θ_pen n ω) + a (θ_pen n ω) = 0)
    (h_hess_conv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (ℓ n ω)) (θ_mle n ω))
      atTop (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) I₀))
    (h_mle_cons : TendstoInMeasure P θ_mle atTop (fun _ ↦ θ₀))
    (h_diff_cons : TendstoInMeasure P (fun n ω ↦ θ_pen n ω - θ_mle n ω) atTop 0)
    (h_diff_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω)) P)
    (h_diff_int2 : ∀ n : ℕ,
      Integrable (fun ω ↦ ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ ^ 2) P)
    (h_diff_sq_bd : ∀ n : ℕ, ∫ ω, ‖(n : ℝ) • (θ_pen n ω - θ_mle n ω)‖ ^ 2 ∂P ≤ M_bd)
    (h_mle_int : ∀ᶠ n in atTop, Integrable (θ_mle n) P)
    (h_mle_bias : Tendsto (fun (n : ℕ) ↦
      (n : ℝ) • vecEstimatorBias P (θ_mle n) θ₀ - b_cs) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (vecEstimatorBias P (θ_mle n) θ₀ + (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) ∧
    Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
      (n : ℝ)⁻¹ • (b_cs + I₀⁻¹.toEuclideanLin (a θ₀))))
      atTop (𝓝 0) :=
  tendsto_bias_sub_coxSnell_sub_penalty
    (uniformIntegrable_one_of_sq_integral_le h_diff_meas h_diff_int2 h_diff_sq_bd)
    (tendsto_postInversion_taylorRemainder_of_cubicBound hr h_diff2 h_diff3 h_cubic hI₀ ha_cont
      h_mle_score h_pen_score h_hess_conv h_mle_cons h_diff_cons).1
    h_mle_int h_mle_bias

end VitaliAndBiasExpansion

/-! ### 2. Active Two-Dimensional Anisotropic Witness -/

section NonVacuityWitness

private noncomputable def witnessProb : Measure (Bool × Bool) :=
  Measure.uniformOfFinset Finset.univ

private lemma witnessProb_isProbability : IsProbabilityMeasure witnessProb := ⟨by
  rw [witnessProb, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool]
  exact ENNReal.div_self (by simp) (by simp)⟩

private lemma witnessProb_real_singleton (ω : Bool × Bool) :
    witnessProb.real {ω} = 1 / 4 := by
  rw [witnessProb, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ ω)]
  norm_num [Fintype.card_prod]

private def radSign (ω : Bool × Bool) : Fin 2 → ℝ
  | 0 => if ω.1 then 1 else -1
  | 1 => if ω.2 then 1 else -1

private lemma radSign_abs_le (ω : Bool × Bool) (j : Fin 2) : |radSign ω j| ≤ 1 := by
  fin_cases j
  · by_cases h1 : ω.1 <;> simp [radSign, h1]
  · by_cases h2 : ω.2 <;> simp [radSign, h2]

private def witnessAlpha : Fin 2 → ℝ
  | 0 => 4
  | 1 => 9

private def witnessSigma : Fin 2 → ℝ
  | 0 => 2
  | 1 => 3

private lemma witnessSigma_sq (j : Fin 2) : witnessSigma j ^ 2 = witnessAlpha j := by
  fin_cases j <;> norm_num [witnessSigma, witnessAlpha]

private noncomputable def witnessYBar (n : ℕ) (ω : Bool × Bool) (j : Fin 2) : ℝ :=
  witnessAlpha j + (witnessSigma j / Real.sqrt (n : ℝ)) * radSign ω j

private lemma witnessYBar_bounds {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool) (j : Fin 2) :
    (1 / 2 : ℝ) * witnessAlpha j ≤ witnessYBar n ω j ∧
      witnessYBar n ω j ≤ (3 / 2 : ℝ) * witnessAlpha j := by
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsig_nn : 0 ≤ witnessSigma j := by fin_cases j <;> norm_num [witnessSigma]
  have hmul : |(witnessSigma j / Real.sqrt n) * radSign ω j| ≤ witnessSigma j := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (witnessSigma j / Real.sqrt n) * |radSign ω j|
        ≤ (witnessSigma j / Real.sqrt n) * 1 :=
          mul_le_mul_of_nonneg_left (radSign_abs_le ω j) (by positivity)
      _ = witnessSigma j / Real.sqrt n := mul_one _
      _ ≤ witnessSigma j := div_le_self hsig_nn hsqrt_ge
  have hbd := abs_le.mp hmul
  fin_cases j
  · dsimp [witnessYBar, witnessAlpha, witnessSigma] at hbd ⊢
    constructor <;> linarith
  · dsimp [witnessYBar, witnessAlpha, witnessSigma] at hbd ⊢
    constructor <;> linarith

private lemma witnessYBar_pos {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool) (j : Fin 2) :
    0 < witnessYBar n ω j := by
  have hbd := (witnessYBar_bounds hn ω j).1
  fin_cases j <;> dsimp [witnessAlpha] at hbd ⊢ <;> linarith

private noncomputable def witnessTheta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

private noncomputable def witnessLogLik1 (ω : Bool × Bool)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 2, (witnessAlpha j * Real.log (θ j) - witnessYBar 1 ω j * θ j)

private noncomputable def witnessLogLik (n : ℕ) (ω : Bool × Bool)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if n = 0 then -2 * ((θ 0 - 1) ^ 2 + (θ 1 - 1) ^ 2)
  else (n : ℝ) * ∑ j : Fin 2, (witnessAlpha j * Real.log (θ j) - witnessYBar n ω j * θ j)

private lemma witnessLogLik1_eq (ω : Bool × Bool) :
    witnessLogLik1 ω = witnessLogLik 1 ω := by
  funext ϑ; simp [witnessLogLik1, witnessLogLik]

private noncomputable def witnessInfo (θ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦ witnessAlpha j / (θ j) ^ 2

private noncomputable def witnessPriorFirth (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (witnessInfo θ).det

private noncomputable def witnessPriorJeffreys (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (witnessInfo θ).det

private noncomputable def witnessMLE (n : ℕ) (ω : Bool × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if n = 0 then witnessTheta0
  else WithLp.toLp 2 fun j : Fin 2 ↦ witnessAlpha j / witnessYBar n ω j

private noncomputable def witnessPen (n : ℕ) (ω : Bool × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if n = 0 then WithLp.toLp 2 ![1 / 2, 1 / 2]
  else WithLp.toLp 2 fun j : Fin 2 ↦
    ((n : ℝ) * witnessAlpha j - 1) / ((n : ℝ) * witnessYBar n ω j)

private lemma coord_pos_of_mem_ball {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ Metric.ball witnessTheta0 (1 / 2)) (j : Fin 2) :
    1 / 2 < θ j ∧ θ j < 3 / 2 := by
  have hdist : ‖θ - witnessTheta0‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
  have hcoord : |θ j - witnessTheta0 j| ≤ ‖θ - witnessTheta0‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ - witnessTheta0) j
  have h0 : witnessTheta0 j = 1 := by fin_cases j <;> rfl
  rw [h0] at hcoord
  obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp (hcoord.trans_lt hdist)
  exact ⟨by linarith, by linarith⟩

private lemma witnessMLE_coord_pos (n : ℕ) (ω : Bool × Bool) (j : Fin 2) :
    0 < witnessMLE n ω j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · fin_cases j <;> simp [witnessMLE, witnessTheta0]
  · simp only [witnessMLE, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply]
    refine div_pos ?_ (witnessYBar_pos hn ω j)
    fin_cases j <;> norm_num [witnessAlpha]

private lemma witnessPen_coord_pos (n : ℕ) (ω : Bool × Bool) (j : Fin 2) :
    0 < witnessPen n ω j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · fin_cases j <;> norm_num [witnessPen]
  · simp only [witnessPen, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum : 0 < (n : ℝ) * witnessAlpha j - 1 := by
      fin_cases j <;> dsimp [witnessAlpha] <;> linarith
    exact div_pos hnum (mul_pos (by linarith) (witnessYBar_pos hn ω j))

private lemma nhds_pos_coords {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    ∀ᶠ ϑ in 𝓝 θ, 0 < ϑ 0 ∧ 0 < ϑ 1 := by
  have h0 : ContinuousAt (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ ϑ 0) θ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt
  have h1 : ContinuousAt (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ ϑ 1) θ :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt
  exact (h0.eventually (Ioi_mem_nhds hθ0)).and (h1.eventually (Ioi_mem_nhds hθ1))

private lemma hasGradientAt_separable {f₀ f₁ : ℝ → ℝ} {g₀ g₁ : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)}
    (h0 : HasDerivAt f₀ g₀ (θ 0)) (h1 : HasDerivAt f₁ g₁ (θ 1)) :
    HasGradientAt (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ f₀ (ϑ 0) + f₁ (ϑ 1))
      (WithLp.toLp 2 ![g₀, g₁]) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd0 := h0.comp_hasFDerivAt θ
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hd1 := h1.comp_hasFDerivAt θ
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  refine (hd0.add hd1).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.proj]
  ring

private lemma hasGradientAt_witnessLogLik_pos {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    HasGradientAt (witnessLogLik n ω)
      (WithLp.toLp 2 fun j : Fin 2 ↦
        (n : ℝ) * (witnessAlpha j / θ j - witnessYBar n ω j)) θ := by
  have heq : witnessLogLik n ω = fun ϑ : EuclideanSpace ℝ (Fin 2) ↦
      ((n : ℝ) * (witnessAlpha 0 * Real.log (ϑ 0) - witnessYBar n ω 0 * ϑ 0)) +
      ((n : ℝ) * (witnessAlpha 1 * Real.log (ϑ 1) - witnessYBar n ω 1 * ϑ 1)) := by
    funext ϑ
    simp [witnessLogLik, Nat.ne_of_gt hn, Fin.sum_univ_two]
    ring
  have hf : ∀ j : Fin 2, 0 < θ j → HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * (witnessAlpha j * Real.log t - witnessYBar n ω j * t))
      ((n : ℝ) * (witnessAlpha j / θ j - witnessYBar n ω j)) (θ j) := by
    intro j hθj
    have hlog := (Real.hasDerivAt_log hθj.ne').const_mul (witnessAlpha j)
    have hlin := (hasDerivAt_id (θ j)).const_mul (witnessYBar n ω j)
    refine ((hlog.sub hlin).const_mul (n : ℝ)).congr_deriv ?_
    simp [div_eq_mul_inv]
  rw [heq]
  convert hasGradientAt_separable (hf 0 hθ0) (hf 1 hθ1) using 1
  ext j; fin_cases j <;> simp

private lemma hasGradientAt_witnessLogLik_zero (ω : Bool × Bool)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessLogLik 0 ω) (WithLp.toLp 2 fun j : Fin 2 ↦ -4 * (θ j - 1)) θ := by
  have heq : witnessLogLik 0 ω = fun ϑ : EuclideanSpace ℝ (Fin 2) ↦
      (-2 * (ϑ 0 - 1) ^ 2) + (-2 * (ϑ 1 - 1) ^ 2) := by
    funext ϑ; simp only [witnessLogLik, ↓reduceIte]; ring
  have hf : ∀ j : Fin 2, HasDerivAt (fun t : ℝ ↦ -2 * (t - 1) ^ 2)
      (-4 * (θ j - 1)) (θ j) := by
    intro j
    have h1 := (((hasDerivAt_id (θ j)).sub_const 1).pow 2).const_mul (-2 : ℝ)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
    simp; ring
  rw [heq]
  convert hasGradientAt_separable (hf 0) (hf 1) using 1
  ext j; fin_cases j <;> simp

private lemma gradient_witnessLogLik_eq_eventually {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    gradient (witnessLogLik n ω) =ᶠ[𝓝 θ] fun ϑ ↦
      ∑ j : Fin 2, ((n : ℝ) * (witnessAlpha j / ϑ j - witnessYBar n ω j)) •
        PiLp.basisFun 2 ℝ (Fin 2) j := by
  filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
  rw [(hasGradientAt_witnessLogLik_pos hn ω hϑ0 hϑ1).gradient]
  ext k; fin_cases k <;> simp [Fin.sum_univ_two, PiLp.basisFun_apply]

private lemma witnessInfo_posDef {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    (witnessInfo θ).PosDef := by
  rw [witnessInfo, Matrix.posDef_diagonal_iff]
  intro j; fin_cases j
  · exact div_pos (by norm_num [witnessAlpha]) (sq_pos_of_pos hθ0)
  · exact div_pos (by norm_num [witnessAlpha]) (sq_pos_of_pos hθ1)

private lemma witnessInfo_entry_diff {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (i j : Fin 2) :
    DifferentiableAt ℝ (fun ϑ ↦ witnessInfo ϑ i j) θ := by
  rcases eq_or_ne i j with rfl | hij
  · have hθi : θ i ≠ 0 := by fin_cases i <;> [exact hθ0.ne'; exact hθ1.ne']
    have heq : (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ witnessInfo ϑ i i) =
        (fun t : ℝ ↦ witnessAlpha i / t ^ 2) ∘
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      funext ϑ; simp [witnessInfo]
    rw [heq]
    have hf : DifferentiableAt ℝ (fun t : ℝ ↦ witnessAlpha i / t ^ 2) (θ i) :=
      (differentiableAt_const (witnessAlpha i)).div (differentiableAt_id.pow 2)
        (pow_ne_zero 2 hθi)
    exact hf.comp θ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  · have heq : (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ witnessInfo ϑ i j) = fun _ ↦ 0 := by
      funext ϑ; simp [witnessInfo, hij]
    rw [heq]
    exact differentiableAt_const 0

private lemma witnessInfo_continuousAt {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    ContinuousAt witnessInfo θ := by
  change ContinuousAt (fun ϑ i j ↦ witnessInfo ϑ i j) θ
  rw [continuousAt_pi]; intro i
  rw [continuousAt_pi]; intro j
  exact (witnessInfo_entry_diff hθ0 hθ1 i j).continuousAt

private lemma jeffreysCenteredPenaltyGrad_witnessPriorFirth {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo θ =
      WithLp.toLp 2 fun j : Fin 2 ↦ -1 / θ j := by
  have hpd := witnessInfo_posDef hθ0 hθ1
  have hcont := witnessInfo_continuousAt hθ0 hθ1
  rw [jeffreysCenteredPenaltyGrad_eq_half_logDet_of_det one_pos hpd.det_pos hcont
    (fun ϑ ↦ by simp [witnessPriorFirth])]
  have hev_log : (fun ϑ ↦ Real.log (witnessInfo ϑ).det) =ᶠ[𝓝 θ]
      fun ϑ ↦ Real.log 36 + (-2 * Real.log (ϑ 0) + -2 * Real.log (ϑ 1)) := by
    filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
    have hdet : (witnessInfo ϑ).det = 36 * ((ϑ 0) ^ 2 * (ϑ 1) ^ 2)⁻¹ := by
      simp [witnessInfo, Matrix.det_diagonal, Fin.prod_univ_two, witnessAlpha]
      ring
    rw [hdet, Real.log_mul (by norm_num) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hϑ0.ne')
      (pow_ne_zero 2 hϑ1.ne'))), Real.log_inv, Real.log_mul (pow_ne_zero 2 hϑ0.ne')
      (pow_ne_zero 2 hϑ1.ne'), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hg_sep : HasGradientAt
      (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ -2 * Real.log (ϑ 0) + -2 * Real.log (ϑ 1))
      (WithLp.toLp 2 ![-2 / θ 0, -2 / θ 1]) θ := by
    have hd : ∀ j : Fin 2, 0 < θ j → HasDerivAt (fun t : ℝ ↦ -2 * Real.log t)
        (-2 / θ j) (θ j) := fun j hj ↦ by
      refine ((Real.hasDerivAt_log hj.ne').const_mul (-2 : ℝ)).congr_deriv ?_
      simp [div_eq_mul_inv]
    convert hasGradientAt_separable (hd 0 hθ0) (hd 1 hθ1) using 1
  have hg_tot : HasGradientAt (fun ϑ ↦ Real.log (witnessInfo ϑ).det)
      (WithLp.toLp 2 ![-2 / θ 0, -2 / θ 1]) θ :=
    HasFDerivAt.congr_of_eventuallyEq (hg_sep.const_add (Real.log 36)) hev_log
  rw [hg_tot.gradient]
  ext j; fin_cases j <;> simp [smul_eq_mul] <;> ring

private lemma coordProj_opNorm_le (j : Fin 2) :
    ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa [one_mul] using PiLp.norm_apply_le v j

private lemma basisSMulProj_opNorm_le (j : Fin 2) :
    ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (PiLp.basisFun 2 ℝ (Fin 2) j)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, one_mul]
  have hbasis : ‖PiLp.basisFun 2 ℝ (Fin 2) j‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one j
  rw [hbasis, mul_one]
  exact (PiLp.norm_apply_le v j).trans_eq (by simp)

private lemma hasFDerivAt_gradient_witnessLogLik {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    HasFDerivAt (gradient (witnessLogLik n ω))
      (-(n : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessInfo θ)) θ := by
  let P : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (PiLp.basisFun 2 ℝ (Fin 2) j)
  have hθj : ∀ j : Fin 2, 0 < θ j := fun j ↦ by fin_cases j <;> assumption
  have hf1 : ∀ j : Fin 2, HasDerivAt
      (fun t : ℝ ↦ (n : ℝ) * (witnessAlpha j / t - witnessYBar n ω j))
      (-(n : ℝ) * witnessAlpha j / θ j ^ 2) (θ j) := by
    intro j
    have hinv := hasDerivAt_inv (hθj j).ne'
    have hdiv : HasDerivAt (fun t : ℝ ↦ witnessAlpha j / t)
        (-witnessAlpha j / θ j ^ 2) (θ j) :=
      (hinv.const_mul (witnessAlpha j)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv]) |>.congr_deriv
        (by simp [div_eq_mul_inv])
    exact ((hdiv.sub_const (witnessYBar n ω j)).const_mul (n : ℝ)).congr_deriv (by ring)
  have hhas1 : HasFDerivAt (fun ϑ ↦ ∑ j : Fin 2,
      ((n : ℝ) * (witnessAlpha j / ϑ j - witnessYBar n ω j)) •
        PiLp.basisFun 2 ℝ (Fin 2) j)
      (∑ j : Fin 2, (-(n : ℝ) * witnessAlpha j / θ j ^ 2) • P j) θ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hc := (hf1 j).comp_hasFDerivAt θ
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hsm := hc.smul_const (PiLp.basisFun 2 ℝ (Fin 2) j)
    refine hsm.congr_fderiv ?_
    ext v; simp [P, ContinuousLinearMap.smulRight_apply]
  have hmat : ∑ j : Fin 2, (-(n : ℝ) * witnessAlpha j / θ j ^ 2) • P j =
      -(n : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessInfo θ) := by
    ext v k
    fin_cases k <;> simp [P, Fin.sum_univ_two, PiLp.basisFun_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, witnessInfo, Matrix.mulVec, dotProduct] <;> ring
  rw [hmat] at hhas1
  exact hhas1.congr_of_eventuallyEq (gradient_witnessLogLik_eq_eventually hn ω hθ0 hθ1)

private noncomputable def toDualCLM2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearIsometry.toContinuousLinearMap

private lemma fderiv_fderiv_witnessLogLik_eq (ω : Bool × Bool)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (witnessLogLik 1 ω)) θ =
      toDualCLM2.comp (fderiv ℝ (gradient (witnessLogLik 1 ω)) θ) := by
  have hgrad_l : fderiv ℝ (witnessLogLik 1 ω) = fun ϑ ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient (witnessLogLik 1 ω) ϑ) :=
    funext fun ϑ ↦ by simp [toDual_gradient]
  rw [hgrad_l]
  by_cases hd : DifferentiableAt ℝ (gradient (witnessLogLik 1 ω)) θ
  · exact (toDualCLM2.hasFDerivAt.comp θ hd.hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.comp_zero,
      fderiv_zero_of_not_differentiableAt]
    intro hc
    have h1 := (((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.toLinearIsometry.toContinuousLinearMap).hasFDerivAt.comp
      θ hc.hasFDerivAt).differentiableAt
    exact hd (h1.congr_of_eventuallyEq (Eventually.of_forall fun ϑ ↦ by
      dsimp only [Function.comp_def]
      rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]))

private lemma witnessLogLik_second_third_deriv {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    DifferentiableAt ℝ (gradient (witnessLogLik n ω)) θ ∧
    fderiv ℝ (gradient (witnessLogLik n ω)) θ =
      -(n : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessInfo θ) ∧
    DifferentiableAt ℝ (fderiv ℝ (gradient (witnessLogLik n ω))) θ ∧
    ‖fderiv ℝ (fderiv ℝ (gradient (witnessLogLik n ω))) θ‖ ≤
      ∑ j : Fin 2, (n : ℝ) * (2 * witnessAlpha j / θ j ^ 3) := by
  let P : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (PiLp.basisFun 2 ℝ (Fin 2) j)
  have hθj : ∀ j : Fin 2, 0 < θ j := fun j ↦ by fin_cases j <;> assumption
  have hgrad_fderiv := hasFDerivAt_gradient_witnessLogLik hn ω hθ0 hθ1
  have hev_fderiv : fderiv ℝ (gradient (witnessLogLik n ω)) =ᶠ[𝓝 θ] fun ϑ ↦
      ∑ j : Fin 2, (-(n : ℝ) * witnessAlpha j / ϑ j ^ 2) • P j := by
    filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
    rw [(hasFDerivAt_gradient_witnessLogLik hn ω hϑ0 hϑ1).fderiv]
    ext v k
    fin_cases k <;> simp [P, Fin.sum_univ_two, PiLp.basisFun_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, witnessInfo, Matrix.mulVec, dotProduct] <;> ring
  have hf2 : ∀ j : Fin 2, HasDerivAt (fun t : ℝ ↦ -(n : ℝ) * witnessAlpha j / t ^ 2)
      ((n : ℝ) * (2 * witnessAlpha j / θ j ^ 3)) (θ j) := by
    intro j
    have hpow := (hasDerivAt_pow 2 (θ j)).inv (pow_ne_zero 2 (hθj j).ne')
    refine ((hpow.const_mul (-(n : ℝ) * witnessAlpha j)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp [(hθj j).ne']; ring
  have hhas2 : HasFDerivAt (fun ϑ ↦ ∑ j : Fin 2, (-(n : ℝ) * witnessAlpha j / ϑ j ^ 2) • P j)
      (∑ j : Fin 2, (((n : ℝ) * (2 * witnessAlpha j / θ j ^ 3)) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight (P j)) θ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact ((hf2 j).comp_hasFDerivAt θ
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).smul_const (P j)
  have hhas2' := hhas2.congr_of_eventuallyEq hev_fderiv
  refine ⟨hgrad_fderiv.differentiableAt, hgrad_fderiv.fderiv, hhas2'.differentiableAt, ?_⟩
  rw [hhas2'.fderiv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hα_nn : 0 ≤ witnessAlpha j := by fin_cases j <;> norm_num [witnessAlpha]
  have hθj_pos : 0 < θ j := hθj j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hproj : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = v j := rfl
  rw [hproj, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  calc ((n : ℝ) * (2 * witnessAlpha j / θ j ^ 3)) * |v j| * ‖P j‖
      ≤ ((n : ℝ) * (2 * witnessAlpha j / θ j ^ 3)) * ‖v‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvj (by positivity))
          (basisSMulProj_opNorm_le j) (norm_nonneg _) (by positivity)
    _ = (n : ℝ) * (2 * witnessAlpha j / θ j ^ 3) * ‖v‖ := mul_one _

private lemma witnessLogLik_zero_second_third (ω : Bool × Bool) (θ : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (gradient (witnessLogLik 0 ω)) θ ∧
    DifferentiableAt ℝ (fderiv ℝ (gradient (witnessLogLik 0 ω))) θ ∧
    ‖fderiv ℝ (fderiv ℝ (gradient (witnessLogLik 0 ω))) θ‖ ≤ 0 := by
  have hgrad : gradient (witnessLogLik 0 ω) = fun ϑ ↦ (-4 : ℝ) • (ϑ - witnessTheta0) := by
    funext ϑ; rw [(hasGradientAt_witnessLogLik_zero ω ϑ).gradient]
    ext j; fin_cases j <;> simp [witnessTheta0, smul_eq_mul]
  have hf1 : ∀ ϑ, HasFDerivAt (gradient (witnessLogLik 0 ω))
      ((-4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ϑ := fun ϑ ↦ by
    rw [hgrad]; exact ((hasFDerivAt_id ϑ).sub_const witnessTheta0).const_smul (-4 : ℝ)
  have hfderiv_const : fderiv ℝ (gradient (witnessLogLik 0 ω)) =
      fun _ ↦ (-4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    funext fun ϑ ↦ (hf1 ϑ).fderiv
  have hhas2 : HasFDerivAt (𝕜 := ℝ) (fderiv ℝ (gradient (witnessLogLik 0 ω))) 0 θ := by
    rw [hfderiv_const]
    exact hasFDerivAt_const ((-4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ
  refine ⟨(hf1 θ).differentiableAt, hhas2.differentiableAt, ?_⟩
  rw [hhas2.fderiv, norm_zero]

private lemma witnessLogLik1_fderiv2_entry (ω : Bool × Bool)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ (witnessLogLik 1 ω)) θ (PiLp.basisFun 2 ℝ (Fin 2) i)
      (PiLp.basisFun 2 ℝ (Fin 2) j) = (-witnessInfo θ) i j := by
  have h1 := (witnessLogLik_second_third_deriv le_rfl ω hθ0 hθ1).2.1
  rw [fderiv_fderiv_witnessLogLik_eq, ContinuousLinearMap.comp_apply]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (fderiv ℝ (gradient (witnessLogLik 1 ω)) θ (PiLp.basisFun 2 ℝ (Fin 2) i))
    (PiLp.basisFun 2 ℝ (Fin 2) j) = (-witnessInfo θ) i j
  rw [InnerProductSpace.toDual_apply_apply, h1]
  simp only [Nat.cast_one, neg_smul, one_smul, neg_apply,
    Matrix.toEuclideanCLM_apply, inner_neg_left, Matrix.neg_apply]
  congr 1
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.basisFun_apply, Matrix.toLpLin_apply, witnessInfo]

private lemma witness_expectedHessian {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 θ = -witnessInfo θ := by
  have hP := witnessProb_isProbability
  ext i j
  simp only [expectedHessianMat_apply, witnessLogLik1_eq, witnessLogLik1_fderiv2_entry _ hθ0 hθ1]
  simp [integral_const, probReal_univ]

private lemma witnessLogLik1_smooth_at :
    (∀ ω, ∀ᶠ ϑ in 𝓝 witnessTheta0, DifferentiableAt ℝ (witnessLogLik1 ω) ϑ) ∧
    (∀ ω, DifferentiableAt ℝ (fderiv ℝ (witnessLogLik1 ω)) witnessTheta0) := by
  have hθ0 : 0 < witnessTheta0 0 := by simp [witnessTheta0]
  have hθ1 : 0 < witnessTheta0 1 := by simp [witnessTheta0]
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
    rw [witnessLogLik1_eq]
    exact (hasGradientAt_witnessLogLik_pos le_rfl ω hϑ0 hϑ1).differentiableAt
  · rw [witnessLogLik1_eq]
    have hgrad_l : fderiv ℝ (witnessLogLik 1 ω) = fun ϑ ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (gradient (witnessLogLik 1 ω) ϑ) := funext fun ϑ ↦ by simp [toDual_gradient]
    rw [hgrad_l]
    exact (toDualCLM2.hasFDerivAt.comp witnessTheta0
      (witnessLogLik_second_third_deriv le_rfl ω hθ0 hθ1).1.hasFDerivAt).differentiableAt

private lemma witness_coxSnellBiasVec :
    coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 =
      WithLp.toLp 2 ![1 / 4, 1 / 9] := by
  have hP := witnessProb_isProbability
  have hθ0 : 0 < witnessTheta0 0 := by simp [witnessTheta0]
  have hθ1 : 0 < witnessTheta0 1 := by simp [witnessTheta0]
  obtain ⟨h1, h2⟩ := witnessLogLik1_smooth_at
  have hev_H :
      (fun ϑ ↦ expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 ϑ) =ᶠ[𝓝 witnessTheta0]
        fun ϑ ↦ -witnessInfo ϑ := by
    filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
    exact witness_expectedHessian hϑ0 hϑ1
  have hK0 : -expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 =
      Matrix.diagonal witnessAlpha := by
    rw [witness_expectedHessian hθ0 hθ1, neg_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessInfo, witnessTheta0]
  have hK0_inv : (-expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0)⁻¹ =
      Matrix.diagonal fun j ↦ (witnessAlpha j)⁻¹ := by
    rw [hK0]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAlpha]
  have hev_H_ij : ∀ i j : Fin 2,
      (fun ϑ ↦ expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 ϑ i j) =ᶠ[𝓝 witnessTheta0]
        fun ϑ ↦ (-witnessInfo ϑ) i j :=
    fun i j ↦ hev_H.mono fun ϑ hϑ ↦ congrFun (congrFun hϑ i) j
  have hderivH : ∀ i j l : Fin 2,
      derivExpectedHessian (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 i j l =
      if i = j ∧ j = l then 2 * witnessAlpha i else 0 := by
    intro i j l
    rw [derivExpectedHessian_apply, (hev_H_ij i j).fderiv_eq]
    rcases eq_or_ne i j with rfl | hij
    · have hfn : (fun ϑ ↦ (-witnessInfo ϑ) i i) =
          (fun t ↦ -(witnessAlpha i / t ^ 2)) ∘
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
        funext ϑ; simp [witnessInfo]
      have hθi : witnessTheta0 i ≠ 0 := by fin_cases i <;> simp [witnessTheta0]
      have hpow := (hasDerivAt_pow 2 (witnessTheta0 i)).inv (pow_ne_zero 2 hθi)
      have hd : HasDerivAt (fun t : ℝ ↦ -(witnessAlpha i / t ^ 2))
          (2 * witnessAlpha i / witnessTheta0 i ^ 3) (witnessTheta0 i) := by
        refine ((hpow.const_mul (-witnessAlpha i)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
        simp only [Nat.cast_ofNat]; field_simp [hθi]; ring
      have hfd := (hd.comp_hasFDerivAt witnessTheta0
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv
      rw [hfn, hfd, smul_apply, smul_eq_mul]
      have hbasis : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (PiLp.basisFun 2 ℝ (Fin 2) l) = if i = l then 1 else 0 := by
        fin_cases i <;> fin_cases l <;> simp [EuclideanSpace.proj, PiLp.basisFun_apply]
      rw [hbasis]
      fin_cases i <;> fin_cases l <;> simp [witnessTheta0]
    · have hfn : (fun ϑ ↦ (-witnessInfo ϑ) i j) = fun _ ↦ 0 := by
        funext ϑ; simp [witnessInfo, hij]
      rw [hfn, fderiv_const_apply, zero_apply]; simp [hij]
  have hthird : ∀ i j l : Fin 2,
      expectedThirdDeriv (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 i j l =
      if i = j ∧ j = l then 2 * witnessAlpha i else 0 := by
    intro i j l
    rw [expectedThirdDeriv_apply]
    have hpt : ∀ ω, coordPartial3 (witnessLogLik1 ω) i j l witnessTheta0 =
        if i = j ∧ j = l then 2 * witnessAlpha i else 0 := by
      intro ω
      have hd3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (witnessLogLik1 ω))) witnessTheta0 := by
        have heq_f2 : fderiv ℝ (fderiv ℝ (witnessLogLik1 ω)) = fun ϑ ↦
            toDualCLM2.comp (fderiv ℝ (gradient (witnessLogLik 1 ω)) ϑ) :=
          funext fun ϑ ↦ by rw [witnessLogLik1_eq, fderiv_fderiv_witnessLogLik_eq]
        rw [heq_f2]
        exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
          toDualCLM2).differentiableAt.comp witnessTheta0
          (witnessLogLik_second_third_deriv le_rfl ω hθ0 hθ1).2.2.1
      have hcomm : coordPartial3 (witnessLogLik1 ω) i j l witnessTheta0 =
          coordPartial3 (witnessLogLik1 ω) l i j witnessTheta0 := by
        have hf0 := h1 ω
        have hf1 : ∀ᶠ ϑ in 𝓝 witnessTheta0,
            DifferentiableAt ℝ (fderiv ℝ (witnessLogLik1 ω)) ϑ := by
          filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
          rw [witnessLogLik1_eq]
          have hgrad_l : fderiv ℝ (witnessLogLik 1 ω) = fun x ↦
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
                (gradient (witnessLogLik 1 ω) x) := funext fun x ↦ by simp [toDual_gradient]
          rw [hgrad_l]
          exact (toDualCLM2.hasFDerivAt.comp ϑ
            (witnessLogLik_second_third_deriv le_rfl ω hϑ0 hϑ1).1.hasFDerivAt).differentiableAt
        rw [coordPartial3_comm_right hf0 hf1 hd3 i j l,
          coordPartial3_comm_left hf1 hd3 i l j]
      rw [hcomm, ← coordPartial3_eq_fderiv_second hd3 i j l]
      have hev_ij : (fun ϑ ↦ fderiv ℝ (fderiv ℝ (witnessLogLik1 ω)) ϑ
          (PiLp.basisFun 2 ℝ (Fin 2) i) (PiLp.basisFun 2 ℝ (Fin 2) j)) =ᶠ[𝓝 witnessTheta0]
          fun ϑ ↦ (-witnessInfo ϑ) i j := by
        filter_upwards [nhds_pos_coords hθ0 hθ1] with ϑ ⟨hϑ0, hϑ1⟩
        rw [witnessLogLik1_eq, witnessLogLik1_fderiv2_entry ω hϑ0 hϑ1 i j]
      rw [hev_ij.fderiv_eq, ← (hev_H_ij i j).fderiv_eq, ← derivExpectedHessian_apply,
        hderivH i j l]
    simp only [hpt, integral_const, probReal_univ, one_smul]
  have h_cum : ∀ i j l : Fin 2,
      coxSnellCumulantEntry (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 i j l =
      if i = j ∧ j = l then witnessAlpha i else 0 := by
    intro i j l
    rw [coxSnellCumulantEntry_apply, hderivH i j l, hthird i j l]
    split_ifs <;> ring
  ext s
  rw [coxSnellBiasVec_coord (fun _ ↦ witnessProb) h1 h2 s, coxSnellBiasEntry_apply, hK0_inv]
  simp_rw [Fin.sum_univ_two, h_cum]
  fin_cases s <;> simp [witnessAlpha]

private lemma witnessMLE_sum_coord {n : ℕ} (hn : 1 ≤ n) (s : Fin 2) :
    ∑ ω : Bool × Bool, witnessMLE n ω s =
      4 * ((n : ℝ) * witnessAlpha s / ((n : ℝ) * witnessAlpha s - 1)) := by
  have hpos_n : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_ne : (n : ℝ) * witnessAlpha s - 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    fin_cases s <;> dsimp [witnessAlpha] <;> linarith
  have h_pair : witnessAlpha s / (witnessAlpha s + witnessSigma s / Real.sqrt n * 1) +
      witnessAlpha s / (witnessAlpha s + witnessSigma s / Real.sqrt n * (-1)) =
      2 * ((n : ℝ) * witnessAlpha s / ((n : ℝ) * witnessAlpha s - 1)) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hpos_n.le
    have hsig := witnessSigma_sq s
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hpos_n
    have h1 : witnessAlpha s * Real.sqrt n + witnessSigma s ≠ 0 := by
      have hα : 0 < witnessAlpha s := by fin_cases s <;> norm_num [witnessAlpha]
      have hσ : 0 ≤ witnessSigma s := by fin_cases s <;> norm_num [witnessSigma]
      positivity
    have h2 : witnessAlpha s * Real.sqrt n - witnessSigma s ≠ 0 := by
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      fin_cases s <;> dsimp [witnessAlpha, witnessSigma] <;> nlinarith
    have h_rew1 : witnessAlpha s / (witnessAlpha s + witnessSigma s / Real.sqrt n * 1) =
        witnessAlpha s * Real.sqrt n / (witnessAlpha s * Real.sqrt n + witnessSigma s) := by
      field_simp [hsqrt_pos.ne', h1]
    have h_rew2 : witnessAlpha s / (witnessAlpha s + witnessSigma s / Real.sqrt n * (-1)) =
        witnessAlpha s * Real.sqrt n / (witnessAlpha s * Real.sqrt n - witnessSigma s) := by
      rw [mul_neg, mul_one, ← sub_eq_add_neg]; field_simp [hsqrt_pos.ne', h2]
    rw [h_rew1, h_rew2, div_add_div _ _ h1 h2, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero h1 h2) hden_ne]
    calc (witnessAlpha s * Real.sqrt n * (witnessAlpha s * Real.sqrt n - witnessSigma s) +
          (witnessAlpha s * Real.sqrt n + witnessSigma s) * (witnessAlpha s * Real.sqrt n)) *
          ((n : ℝ) * witnessAlpha s - 1)
        = 2 * witnessAlpha s * (witnessAlpha s * Real.sqrt n ^ 2 *
            ((n : ℝ) * witnessAlpha s - 1)) := by ring
      _ = 2 * witnessAlpha s * (witnessAlpha s * (n : ℝ) *
            ((n : ℝ) * witnessAlpha s - 1)) := by rw [hsq]
      _ = (n : ℝ) * (2 * witnessAlpha s) *
            (witnessAlpha s ^ 2 * Real.sqrt n ^ 2 - witnessSigma s ^ 2) := by
          rw [hsq, hsig]; ring
      _ = (2 * ((n : ℝ) * witnessAlpha s)) *
            ((witnessAlpha s * Real.sqrt n + witnessSigma s) *
              (witnessAlpha s * Real.sqrt n - witnessSigma s)) := by ring
  fin_cases s <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, witnessMLE, Nat.ne_of_gt hn, ↓reduceIte,
        PiLp.toLp_apply, witnessYBar, radSign, Bool.false_eq_true]
      linarith [h_pair]

private lemma witnessProb_bias_coord (f : Bool × Bool → EuclideanSpace ℝ (Fin 2)) (s : Fin 2) :
    vecEstimatorBias witnessProb f witnessTheta0 s =
      (1 / 4 : ℝ) * ((∑ ω : Bool × Bool, f ω s) - 4) := by
  have hP := witnessProb_isProbability
  rw [vecEstimatorBias_apply, integral_fintype Integrable.of_finite]
  have heval : ∀ ω, witnessProb.real {ω} • (f ω - witnessTheta0) =
      (1 / 4 : ℝ) • (f ω - witnessTheta0) := fun ω ↦ by rw [witnessProb_real_singleton]
  simp only [heval, ← Finset.smul_sum, PiLp.smul_apply, smul_eq_mul]
  have hθs : witnessTheta0 s = 1 := by fin_cases s <;> rfl
  have hsum_apply : ∀ g : Bool × Bool → EuclideanSpace ℝ (Fin 2),
      (∑ ω, g ω) s = ∑ ω, g ω s := fun g ↦ by simp
  rw [Finset.sum_sub_distrib, PiLp.sub_apply, hsum_apply, hsum_apply]
  simp [hθs]

private lemma witness_mle_bias_exact {n : ℕ} (hn : 1 ≤ n) (s : Fin 2) :
    vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 s =
      1 / ((n : ℝ) * witnessAlpha s - 1) := by
  rw [witnessProb_bias_coord, witnessMLE_sum_coord hn s]
  have hden_ne : (n : ℝ) * witnessAlpha s - 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    fin_cases s <;> dsimp [witnessAlpha] <;> linarith
  field_simp [hden_ne]; ring

private lemma witness_pen_bias_zero {n : ℕ} (hn : 1 ≤ n) :
    vecEstimatorBias witnessProb (witnessPen n) witnessTheta0 = 0 := by
  ext s
  simp only [PiLp.zero_apply]
  have hα_ne : witnessAlpha s ≠ 0 := by fin_cases s <;> norm_num [witnessAlpha]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hden_ne : (n : ℝ) * witnessAlpha s - 1 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    fin_cases s <;> dsimp [witnessAlpha] <;> linarith
  have hrel : ∀ ω, witnessPen n ω s =
      (((n : ℝ) * witnessAlpha s - 1) / ((n : ℝ) * witnessAlpha s)) * witnessMLE n ω s := by
    intro ω
    have hy_ne : witnessYBar n ω s ≠ 0 := (witnessYBar_pos hn ω s).ne'
    simp only [witnessPen, witnessMLE, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply]
    field_simp [hα_ne, hn_ne, hy_ne]
  rw [witnessProb_bias_coord]
  simp_rw [hrel, ← Finset.mul_sum, witnessMLE_sum_coord hn s]
  field_simp [hα_ne, hn_ne, hden_ne]; ring

private lemma witnessYBar_ge_two {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool) (j : Fin 2) :
    2 ≤ witnessYBar n ω j := by
  have hy := (witnessYBar_bounds hn ω j).1
  have hα : 4 ≤ witnessAlpha j := by fin_cases j <;> norm_num [witnessAlpha]
  linarith

private lemma witnessMLE_sub_one_le {n : ℕ} (hn : 1 ≤ n) (ω : Bool × Bool) (j : Fin 2) :
    |witnessMLE n ω j - 1| ≤ 3 / (2 * Real.sqrt n) := by
  have hpos_y := witnessYBar_pos hn ω j
  have h_diff_eq : witnessMLE n ω j - 1 =
      -((witnessSigma j / Real.sqrt n) * radSign ω j) / witnessYBar n ω j := by
    simp only [witnessMLE, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply]
    rw [div_sub_one hpos_y.ne']
    dsimp [witnessYBar]; ring
  rw [h_diff_eq, abs_div, abs_neg, abs_of_pos hpos_y]
  have hsig_nn : 0 ≤ witnessSigma j := by fin_cases j <;> norm_num [witnessSigma]
  have hsig_le : witnessSigma j ≤ 3 := by fin_cases j <;> norm_num [witnessSigma]
  have hnum_le : |(witnessSigma j / Real.sqrt n) * radSign ω j| ≤ 3 / Real.sqrt n := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hsig_nn (Real.sqrt_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (radSign_abs_le ω j)
      (div_nonneg hsig_nn (Real.sqrt_nonneg _))).trans
      (by rw [mul_one]; exact div_le_div_of_nonneg_right hsig_le (Real.sqrt_nonneg _))
  calc |(witnessSigma j / Real.sqrt n) * radSign ω j| / witnessYBar n ω j
      ≤ (3 / Real.sqrt n) / 2 :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) (witnessYBar_ge_two hn ω j)
    _ = 3 / (2 * Real.sqrt n) := by ring

private lemma euclidean2_norm_le_sum (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ ∑ j : Fin 2, |v j| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) v, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hle_sq : ‖v‖ ^ 2 ≤ (∑ j : Fin 2, |v j|) ^ 2 := by
    rw [hsq, Fin.sum_univ_two]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  exact (Real.le_sqrt_of_sq_le hle_sq).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j)))

private lemma witnessDiagCLM_opNorm_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdiag : ∀ i j : Fin 2, i ≠ j → M i j = 0) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ |M 0 0| + |M 1 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h_apply : ∀ j : Fin 2, |(Matrix.toEuclideanCLM (𝕜 := ℝ) M v) j| ≤ |M j j| * ‖v‖ := by
    intro j
    have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hj_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) j = M j j * v j := by
      fin_cases j
      · simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hdiag 0 1 (by decide)]
      · simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hdiag 1 0 (by decide)]
    rw [hj_eq, abs_mul]
    exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
  have hnorm_sum := euclidean2_norm_le_sum (Matrix.toEuclideanCLM (𝕜 := ℝ) M v)
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M v‖
      ≤ ∑ j : Fin 2, |M j j| * ‖v‖ := hnorm_sum.trans (Finset.sum_le_sum fun j _ ↦ h_apply j)
    _ = (|M 0 0| + |M 1 1|) * ‖v‖ := by simp [Fin.sum_univ_two]; ring

/-- Private non-vacuity witness on a two-dimensional anisotropic Gamma-rate exponential family
over a four-point Rademacher product space, verifying non-vanishing Cox--Snell bias, Jeffreys prior
vanishing, determinant-prior equivalence and exact bias cancellation
`b_CS(θ₀) + I₀⁻¹ a(θ₀) = 0`, local third-derivative control, post-inversion score-difference
convergence, $O(n^{-1})$ bias shift, and exact finite-sample bias elimination
`Bias(θ_pen n, θ₀) = 0` for all `n ≥ 1`. -/
private theorem exists_coxSnell_and_bias_shift_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℓ₁ : Ω → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ℓ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → ℝ)
      (π_jeff π_firth : EuclideanSpace ℝ (Fin 2) → ℝ)
      (I : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (θ₀ : EuclideanSpace ℝ (Fin 2))
      (θ_mle θ_pen : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (I₀ : Matrix (Fin 2) (Fin 2) ℝ) (r C : ℝ),
      IsProbabilityMeasure P ∧ 0 < r ∧ I₀.PosDef ∧
      I₀ = I θ₀ ∧ I₀ = -expectedHessianMat (fun _ ↦ P) ℓ₁ θ₀ ∧
      coxSnellBiasVec (fun _ ↦ P) ℓ₁ θ₀ ≠ 0 ∧
      coxSnellBiasVec (fun _ ↦ P) ℓ₁ θ₀ =
        (WithLp.toLp 2 fun s ↦
          coxSnellBiasEntry (-expectedHessianMat (fun _ ↦ P) ℓ₁ θ₀)
            (coxSnellCumulantEntry (fun _ ↦ P) ℓ₁ θ₀) s) ∧
      jeffreysCenteredPenaltyGrad π_jeff I θ₀ = 0 ∧
      jeffreysCenteredPenaltyGrad π_firth I θ₀ ≠ 0 ∧
      jeffreysCenteredPenaltyGrad π_firth I θ₀ =
        (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (I ϑ).det) θ₀ ∧
      coxSnellBiasVec (fun _ ↦ P) ℓ₁ θ₀ +
        I₀⁻¹.toEuclideanLin (jeffreysCenteredPenaltyGrad π_firth I θ₀) = 0 ∧
      (∀ n ω, ∀ ϑ ∈ Metric.ball θ₀ r,
        DifferentiableAt ℝ (gradient (ℓ n ω)) ϑ ∧
        DifferentiableAt ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ ∧
        ‖fderiv ℝ (fderiv ℝ (gradient (ℓ n ω))) ϑ‖ ≤ C * (n : ℝ)) ∧
      (∀ n ω, gradient (ℓ n ω) (θ_mle n ω) = 0) ∧
      (∀ n ω, gradient (ℓ n ω) (θ_pen n ω) +
        jeffreysCenteredPenaltyGrad π_firth I (θ_pen n ω) = 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) • (θ_pen n ω - θ_mle n ω))
        atTop (fun _ ↦ I₀⁻¹.toEuclideanLin (jeffreysCenteredPenaltyGrad π_firth I θ₀)) ∧
      TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ) •
          (obsInfoCLM (ℓ n ω) (θ_mle n ω)).inverse
            (scoreTaylorRemainder (ℓ n ω) (θ_mle n ω) (θ_pen n ω)))
        atTop 0 ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) • vecEstimatorBias P (θ_mle n) θ₀ -
        coxSnellBiasVec (fun _ ↦ P) ℓ₁ θ₀) atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
        (vecEstimatorBias P (θ_mle n) θ₀ +
          (n : ℝ)⁻¹ • I₀⁻¹.toEuclideanLin (jeffreysCenteredPenaltyGrad π_firth I θ₀))))
        atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ (n : ℝ) • (vecEstimatorBias P (θ_pen n) θ₀ -
        (n : ℝ)⁻¹ • (coxSnellBiasVec (fun _ ↦ P) ℓ₁ θ₀ +
          I₀⁻¹.toEuclideanLin (jeffreysCenteredPenaltyGrad π_firth I θ₀))))
        atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → vecEstimatorBias P (θ_pen n) θ₀ = 0) := by
  have hP := witnessProb_isProbability
  let I₀ : Matrix (Fin 2) (Fin 2) ℝ := witnessInfo witnessTheta0
  have hθ₀0 : 0 < witnessTheta0 0 := by simp [witnessTheta0]
  have hθ₀1 : 0 < witnessTheta0 1 := by simp [witnessTheta0]
  have hI₀_pd : I₀.PosDef := witnessInfo_posDef hθ₀0 hθ₀1
  have hI₀_hess : I₀ =
      -expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 := by
    rw [witness_expectedHessian hθ₀0 hθ₀1, neg_neg]
  have hb_cs : coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 =
      WithLp.toLp 2 ![1 / 4, 1 / 9] :=
    witness_coxSnellBiasVec
  have hb_ne : coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    rw [hb_cs] at h0'
    norm_num at h0'
  have hb_coord : coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 =
      (WithLp.toLp 2 fun s ↦
        coxSnellBiasEntry (-expectedHessianMat (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0)
          (coxSnellCumulantEntry (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0) s) := by
    ext s
    obtain ⟨h1, h2⟩ := witnessLogLik1_smooth_at
    simp only [coxSnellBiasVec_coord (fun _ ↦ witnessProb) h1 h2 s]
  have hjeff : jeffreysCenteredPenaltyGrad witnessPriorJeffreys witnessInfo witnessTheta0 = 0 :=
    jeffreysCenteredPenaltyGrad_eq_zero_of_jeffreys one_pos hI₀_pd.det_pos
      (witnessInfo_continuousAt hθ₀0 hθ₀1) (fun ϑ ↦ by simp [witnessPriorJeffreys])
  have hfirth_eq : jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo witnessTheta0 =
      (1 / 2 : ℝ) • gradient (fun ϑ ↦ Real.log (witnessInfo ϑ).det) witnessTheta0 :=
    jeffreysCenteredPenaltyGrad_eq_half_logDet_of_det one_pos hI₀_pd.det_pos
      (witnessInfo_continuousAt hθ₀0 hθ₀1) (fun ϑ ↦ by simp [witnessPriorFirth])
  have hfirth_val : jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo witnessTheta0 =
      WithLp.toLp 2 ![-1, -1] := by
    rw [jeffreysCenteredPenaltyGrad_witnessPriorFirth hθ₀0 hθ₀1]
    ext j; fin_cases j <;> simp [witnessTheta0]
  have hfirth_ne : jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo witnessTheta0 ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    rw [hfirth_val] at h0'
    norm_num at h0'
  have hI₀_inv : I₀⁻¹ = Matrix.diagonal ![1 / 4, 1 / 9] := by
    rw [show I₀ = Matrix.diagonal witnessAlpha by
      ext i j; fin_cases i <;> fin_cases j <;> simp [I₀, witnessInfo, witnessTheta0]]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAlpha]
  have hcancel : coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0 +
      I₀⁻¹.toEuclideanLin
        (jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo witnessTheta0) = 0 := by
    rw [hb_cs, hfirth_val, hI₀_inv]
    ext s; fin_cases s <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_diff_and_cubic : ∀ n ω, ∀ ϑ ∈ Metric.ball witnessTheta0 (1 / 2),
      DifferentiableAt ℝ (gradient (witnessLogLik n ω)) ϑ ∧
      DifferentiableAt ℝ (fderiv ℝ (gradient (witnessLogLik n ω))) ϑ ∧
      ‖fderiv ℝ (fderiv ℝ (gradient (witnessLogLik n ω))) ϑ‖ ≤ 288 * (n : ℝ) := by
    intro n ω ϑ hϑ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨hd1, hd2, hbd⟩ := witnessLogLik_zero_second_third ω ϑ
      exact ⟨hd1, hd2, by simpa only [CharP.cast_eq_zero, mul_zero] using hbd⟩
    · have h0 := coord_pos_of_mem_ball hϑ 0
      have h1 := coord_pos_of_mem_ball hϑ 1
      obtain ⟨hd1, _, hd2, hbd⟩ :=
        witnessLogLik_second_third_deriv hn ω (by linarith) (by linarith)
      refine ⟨hd1, hd2, hbd.trans ?_⟩
      have h_term : ∀ j : Fin 2, (n : ℝ) * (2 * witnessAlpha j / ϑ j ^ 3) ≤ 144 * (n : ℝ) := by
        intro j
        have hϑj : (1 / 2 : ℝ) < ϑ j := (coord_pos_of_mem_ball hϑ j).1
        have hcube : (1 / 8 : ℝ) < ϑ j ^ 3 := by
          calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
            _ < ϑ j ^ 3 := pow_lt_pow_left₀ hϑj (by norm_num) (by norm_num : 3 ≠ 0)
        have hαj : witnessAlpha j ≤ 9 := by fin_cases j <;> norm_num [witnessAlpha]
        have hdiv : 2 * witnessAlpha j / ϑ j ^ 3 ≤ 144 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Fin.sum_univ_two]
      linarith [h_term 0, h_term 1]
  have h_mle_score : ∀ n ω, gradient (witnessLogLik n ω) (witnessMLE n ω) = 0 := by
    intro n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(hasGradientAt_witnessLogLik_zero ω (witnessMLE 0 ω)).gradient]
      ext j; fin_cases j <;> simp [witnessMLE, witnessTheta0]
    · have hm0 := witnessMLE_coord_pos n ω 0
      have hm1 := witnessMLE_coord_pos n ω 1
      rw [(hasGradientAt_witnessLogLik_pos hn ω hm0 hm1).gradient]
      ext j
      have hα_ne : witnessAlpha j ≠ 0 := by fin_cases j <;> norm_num [witnessAlpha]
      simp [witnessMLE, Nat.ne_of_gt hn, hα_ne]
  have h_pen_score : ∀ n ω, gradient (witnessLogLik n ω) (witnessPen n ω) +
      jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo (witnessPen n ω) = 0 := by
    intro n ω
    have hp0 := witnessPen_coord_pos n ω 0
    have hp1 := witnessPen_coord_pos n ω 1
    rw [jeffreysCenteredPenaltyGrad_witnessPriorFirth hp0 hp1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(hasGradientAt_witnessLogLik_zero ω (witnessPen 0 ω)).gradient]
      ext j; fin_cases j <;> norm_num [witnessPen]
    · rw [(hasGradientAt_witnessLogLik_pos hn ω hp0 hp1).gradient]
      ext j
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hy_ne : witnessYBar n ω j ≠ 0 := (witnessYBar_pos hn ω j).ne'
      have hnum_ne : (n : ℝ) * witnessAlpha j - 1 ≠ 0 := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        fin_cases j <;> dsimp [witnessAlpha] <;> linarith
      simp only [PiLp.add_apply, witnessPen, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply,
        PiLp.zero_apply]
      field_simp [hn_ne, hy_ne, hnum_ne]; ring
  have ha_cont : ContinuousAt
      (jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo) witnessTheta0 := by
    have hev_a : jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo =ᶠ[𝓝 witnessTheta0]
        fun ϑ ↦ WithLp.toLp 2 fun j : Fin 2 ↦ -1 / ϑ j := by
      filter_upwards [nhds_pos_coords hθ₀0 hθ₀1] with ϑ ⟨hϑ0, hϑ1⟩
      exact jeffreysCenteredPenaltyGrad_witnessPriorFirth hϑ0 hϑ1
    refine ContinuousAt.congr ?_ hev_a.symm
    have heq_sum : (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun j : Fin 2 ↦ -1 / ϑ j) =
        fun ϑ ↦ (-1 / ϑ 0) • PiLp.basisFun 2 ℝ (Fin 2) 0 +
          (-1 / ϑ 1) • PiLp.basisFun 2 ℝ (Fin 2) 1 := by
      funext ϑ; ext k; fin_cases k <;> simp [PiLp.basisFun_apply]
    rw [heq_sum]
    have hterm : ∀ j : Fin 2, ContinuousAt
        (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (-1 / ϑ j) • PiLp.basisFun 2 ℝ (Fin 2) j)
        witnessTheta0 := fun j ↦ by
      have hθj_ne : witnessTheta0 j ≠ 0 := by fin_cases j <;> simp [witnessTheta0]
      exact (continuousAt_const.div
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt)
        hθj_ne).smul continuousAt_const
    exact (hterm 0).add (hterm 1)
  have h_mle_cons : TendstoInMeasure witnessProb witnessMLE atTop (fun _ ↦ witnessTheta0) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ (3 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.1 ht).2 (ε / 2) (half_pos hε), eventually_ge_atTop 1]
      with n hsqrt hn
    have hemp : {ω : Bool × Bool | ε ≤ ‖witnessMLE n ω - witnessTheta0‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω
      have hcoord_bd : ∀ j : Fin 2,
          |witnessMLE n ω j - witnessTheta0 j| ≤ 3 / (2 * Real.sqrt n) := by
        intro j
        have hθj : witnessTheta0 j = 1 := by fin_cases j <;> rfl
        rw [hθj]
        exact witnessMLE_sub_one_le hn ω j
      have hnorm_le := euclidean2_norm_le_sum (witnessMLE n ω - witnessTheta0)
      have hle_tot : ‖witnessMLE n ω - witnessTheta0‖ ≤ 3 / Real.sqrt n := by
        calc ‖witnessMLE n ω - witnessTheta0‖
            ≤ ∑ j : Fin 2, |witnessMLE n ω j - witnessTheta0 j| := by
              simpa only [PiLp.sub_apply] using hnorm_le
          _ ≤ ∑ _j : Fin 2, (3 / (2 * Real.sqrt n)) := Finset.sum_le_sum fun j _ ↦ hcoord_bd j
          _ = 3 / Real.sqrt n := by simp; ring
      linarith
    change 0 = _; rw [hemp, measureReal_empty]
  have h_scaled_unif : ∀ {n : ℕ}, 1 ≤ n → ∀ ω,
      ‖(n : ℝ) • (witnessPen n ω - witnessMLE n ω)‖ ≤ 1 := by
    intro n hn ω
    have hcoord : ∀ j : Fin 2, |(n : ℝ) * (witnessPen n ω j - witnessMLE n ω j)| ≤ 1 / 2 := by
      intro j
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hy_pos := witnessYBar_pos hn ω j
      have hid : (n : ℝ) * (witnessPen n ω j - witnessMLE n ω j) = -(witnessYBar n ω j)⁻¹ := by
        simp only [witnessPen, witnessMLE, Nat.ne_of_gt hn, ↓reduceIte, PiLp.toLp_apply]
        field_simp [hn_ne, hy_pos.ne']; ring
      rw [hid, abs_neg, abs_of_pos (inv_pos.mpr hy_pos)]
      exact (inv_anti₀ (by norm_num) (witnessYBar_ge_two hn ω j)).trans_eq (by norm_num)
    have hnorm_le := euclidean2_norm_le_sum ((n : ℝ) • (witnessPen n ω - witnessMLE n ω))
    calc ‖(n : ℝ) • (witnessPen n ω - witnessMLE n ω)‖
        ≤ ∑ j : Fin 2, |(n : ℝ) * (witnessPen n ω j - witnessMLE n ω j)| := by
          simpa [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] using hnorm_le
      _ ≤ ∑ _j : Fin 2, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = 1 := by simp
  have h_diff_cons : TendstoInMeasure witnessProb
      (fun n ω ↦ witnessPen n ω - witnessMLE n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hemp : {ω : Bool × Bool | ε ≤ ‖(witnessPen n ω - witnessMLE n ω) - 0‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, sub_zero] at hω
      have hbd := h_scaled_unif hn1 ω
      rw [norm_smul, Real.norm_of_nonneg hn_pos.le] at hbd
      have hle_inv : ‖witnessPen n ω - witnessMLE n ω‖ ≤ 1 / (n : ℝ) :=
        (le_div_iff₀' hn_pos).mpr hbd
      have h_inv_lt : (1 : ℝ) / (n : ℝ) < ε := by
        have hN1 : (N + 1 : ℝ) ≤ n := by exact_mod_cast hn
        exact (one_div_le_one_div_of_le (by positivity) hN1).trans_lt hN
      linarith
    change 0 = _; simp only [Pi.zero_apply]; rw [hemp, measureReal_empty]
  have h_hess_conv : TendstoInMeasure witnessProb
      (fun (n : ℕ) ω ↦ -(n : ℝ)⁻¹ • fderiv ℝ (gradient (witnessLogLik n ω)) (witnessMLE n ω))
      atTop (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) I₀) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ (3 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    let δ : ℝ := min (1 / 2) (ε / 100)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [(tendsto_order.1 ht).2 (δ / 2) (half_pos hδ_pos), eventually_ge_atTop 1]
      with n hsqrt hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hemp : {ω : Bool × Bool | ε ≤
        ‖-(n : ℝ)⁻¹ • fderiv ℝ (gradient (witnessLogLik n ω)) (witnessMLE n ω) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) I₀‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq] at hω
      have hm0 := witnessMLE_coord_pos n ω 0
      have hm1 := witnessMLE_coord_pos n ω 1
      have hfderiv := (witnessLogLik_second_third_deriv hn ω hm0 hm1).2.1
      have h_eq : -(n : ℝ)⁻¹ • fderiv ℝ (gradient (witnessLogLik n ω)) (witnessMLE n ω) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) I₀ =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessInfo (witnessMLE n ω) - I₀) := by
        rw [hfderiv, smul_smul, neg_mul_neg, inv_mul_cancel₀ hn_ne, one_smul, ← map_sub]
      rw [h_eq] at hω
      have h_mat_le : ∀ j : Fin 2, |witnessInfo (witnessMLE n ω) j j - I₀ j j| < ε / 2 := by
        intro j
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        have hhalf_le : 3 / (2 * Real.sqrt n) ≤ 3 / Real.sqrt n :=
          div_le_div_of_nonneg_left (by norm_num) hsqrt_pos (by linarith)
        have hdm : |witnessMLE n ω j - 1| < δ / 2 :=
          (witnessMLE_sub_one_le hn ω j).trans_lt (hhalf_le.trans_lt hsqrt)
        have h_half : 1 / 2 ≤ witnessMLE n ω j := by
          linarith [(abs_lt.mp hdm).1, min_le_left (1 / 2) (ε / 100)]
        have h_top : witnessMLE n ω j ≤ 3 / 2 := by
          linarith [(abs_lt.mp hdm).2, min_le_left (1 / 2) (ε / 100)]
        have h_diff_id : witnessInfo (witnessMLE n ω) j j - I₀ j j =
            witnessAlpha j * ((1 - witnessMLE n ω j) * (1 + witnessMLE n ω j)) /
              (witnessMLE n ω j) ^ 2 := by
          have hθj : witnessTheta0 j = 1 := by fin_cases j <;> rfl
          simp only [I₀, witnessInfo, Matrix.diagonal_apply_eq]
          rw [hθj, one_pow, div_one]
          have hne : witnessMLE n ω j ≠ 0 := (witnessMLE_coord_pos n ω j).ne'
          field_simp [hne]; ring
        rw [h_diff_id, abs_div, abs_mul, abs_mul,
          abs_of_pos (sq_pos_of_pos (witnessMLE_coord_pos n ω j))]
        have hα_le : witnessAlpha j ≤ 9 := by fin_cases j <;> norm_num [witnessAlpha]
        have hα_pos : 0 < witnessAlpha j := by fin_cases j <;> norm_num [witnessAlpha]
        have hnum : |witnessAlpha j| * (|1 - witnessMLE n ω j| * |1 + witnessMLE n ω j|) ≤
            9 * ((δ / 2) * (5 / 2)) := by
          rw [abs_of_pos hα_pos]
          refine mul_le_mul hα_le (mul_le_mul (by rw [abs_sub_comm]; exact hdm.le)
            (by rw [abs_of_pos (by linarith)]; linarith) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
        have htot : |witnessAlpha j| * (|1 - witnessMLE n ω j| * |1 + witnessMLE n ω j|) /
            witnessMLE n ω j ^ 2 ≤ 45 * δ := by
          calc _ ≤ (9 * ((δ / 2) * (5 / 2))) / (1 / 4) :=
                div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
            _ = 45 * δ := by ring
        have hδε : δ ≤ ε / 100 := min_le_right _ _
        linarith
      have h_op_lt :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (witnessInfo (witnessMLE n ω) - I₀)‖ < ε := by
        have hle := witnessDiagCLM_opNorm_le (witnessInfo (witnessMLE n ω) - I₀) (fun i j hij ↦ by
          simp [I₀, witnessInfo, hij])
        simp only [Matrix.sub_apply] at hle
        exact hle.trans_lt (by linarith [h_mat_le 0, h_mat_le 1])
      exact hω.not_gt h_op_lt
    change 0 = _; rw [hemp, measureReal_empty]
  obtain ⟨h_scaled_inMeas, h_rem_inMeas⟩ :=
    @tendsto_postInversion_taylorRemainder_of_cubicBound 2 (Bool × Bool) _ witnessProb hP
      witnessLogLik witnessMLE witnessPen
      (jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo)
      witnessTheta0 I₀ (1 / 2) 288 (by norm_num)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).1)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).2.1)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).2.2)
      hI₀_pd ha_cont h_mle_score h_pen_score h_hess_conv h_mle_cons h_diff_cons
  have h_mle_bias : Tendsto (fun (n : ℕ) ↦
      (n : ℝ) • vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 -
        coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0) atTop (𝓝 0) := by
    have h_coord : ∀ s : Fin 2, Tendsto (fun (n : ℕ) ↦
        ((n : ℝ) * vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 s -
          (witnessAlpha s)⁻¹) • PiLp.basisFun 2 ℝ (Fin 2) s) atTop (𝓝 0) := by
      intro s
      have hlim : Tendsto (fun (n : ℕ) ↦
          (n : ℝ) / ((n : ℝ) * witnessAlpha s - 1) - (witnessAlpha s)⁻¹) atTop (𝓝 0) := by
        have hsub_eq : ∀ n : ℕ, 1 ≤ n →
            (n : ℝ) / ((n : ℝ) * witnessAlpha s - 1) - (witnessAlpha s)⁻¹ =
            1 / (witnessAlpha s * ((n : ℝ) * witnessAlpha s - 1)) := by
          intro n hn
          have hα_ne : witnessAlpha s ≠ 0 := by fin_cases s <;> norm_num [witnessAlpha]
          have hden_ne : (n : ℝ) * witnessAlpha s - 1 ≠ 0 := by
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            fin_cases s <;> dsimp [witnessAlpha] <;> linarith
          field_simp [hα_ne, hden_ne]; ring
        have ht : Tendsto (fun n : ℕ ↦ 1 / (witnessAlpha s * ((n : ℝ) * witnessAlpha s - 1)))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
          obtain ⟨N, hN⟩ := exists_nat_gt (max 0 b + 1)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hn_ge : max 0 b + 1 ≤ n := hN.le.trans (by exact_mod_cast hn)
          fin_cases s <;> dsimp [witnessAlpha] <;>
            linarith [le_max_left (0 : ℝ) b, le_max_right (0 : ℝ) b]
        exact ht.congr' (by
          filter_upwards [eventually_ge_atTop 1] with n hn; exact (hsub_eq n hn).symm)
      simpa only [zero_smul] using (hlim.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [witness_mle_bias_exact hn s, mul_one_div])).smul_const (PiLp.basisFun 2 ℝ (Fin 2) s)
    have h_vec_eq : (fun (n : ℕ) ↦
        (n : ℝ) • vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 -
          coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0) = fun (n : ℕ) ↦
        (((n : ℝ) * vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 0 -
          (witnessAlpha 0)⁻¹) • PiLp.basisFun 2 ℝ (Fin 2) 0) +
        (((n : ℝ) * vecEstimatorBias witnessProb (witnessMLE n) witnessTheta0 1 -
          (witnessAlpha 1)⁻¹) • PiLp.basisFun 2 ℝ (Fin 2) 1) := by
      funext n; ext j; rw [hb_cs]; fin_cases j <;> simp [PiLp.basisFun_apply, witnessAlpha]
    rw [h_vec_eq]
    simpa only [add_zero] using (h_coord 0).add (h_coord 1)
  have h_diff_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω ↦ (n : ℝ) • (witnessPen n ω - witnessMLE n ω)) witnessProb := fun n ↦
    (Integrable.of_finite :
      Integrable (fun ω ↦ (n : ℝ) • (witnessPen n ω - witnessMLE n ω))
        witnessProb).aestronglyMeasurable
  have h_diff_int2 : ∀ n : ℕ, Integrable
      (fun ω ↦ ‖(n : ℝ) • (witnessPen n ω - witnessMLE n ω)‖ ^ 2) witnessProb := fun _ ↦
    Integrable.of_finite
  have h_diff_sq_bd : ∀ n : ℕ,
      ∫ ω, ‖(n : ℝ) • (witnessPen n ω - witnessMLE n ω)‖ ^ 2 ∂witnessProb ≤ 1 := fun n ↦
    (integral_mono (h_diff_int2 n) (integrable_const 1) fun ω ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h1 := h_scaled_unif hn ω
        nlinarith [norm_nonneg ((n : ℝ) • (witnessPen n ω - witnessMLE n ω))]).trans_eq
      (by simp [integral_const, probReal_univ])
  have h_mle_int : ∀ᶠ n in atTop, Integrable (witnessMLE n) witnessProb :=
    Eventually.of_forall fun _ ↦ Integrable.of_finite
  obtain ⟨h_bias_shift1, h_bias_shift2⟩ :=
    @tendsto_bias_sub_coxSnell_sub_penalty_of_cubicBound 2 (Bool × Bool) _ witnessProb hP
      witnessLogLik witnessMLE witnessPen
      (jeffreysCenteredPenaltyGrad witnessPriorFirth witnessInfo)
      witnessTheta0 (coxSnellBiasVec (fun _ ↦ witnessProb) witnessLogLik1 witnessTheta0) I₀
      (1 / 2) 288 1 (by norm_num)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).1)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).2.1)
      (fun n ω ϑ hϑ ↦ (h_diff_and_cubic n ω ϑ hϑ).2.2)
      hI₀_pd ha_cont h_mle_score h_pen_score h_hess_conv h_mle_cons h_diff_cons
      h_diff_meas h_diff_int2 h_diff_sq_bd h_mle_int h_mle_bias
  exact ⟨Bool × Bool, inferInstance, witnessProb, witnessLogLik1, witnessLogLik,
    witnessPriorJeffreys, witnessPriorFirth, witnessInfo, witnessTheta0, witnessMLE, witnessPen,
    I₀, 1 / 2, 288, hP, by norm_num, hI₀_pd, rfl, hI₀_hess, hb_ne, hb_coord, hjeff, hfirth_ne,
    hfirth_eq, hcancel, h_diff_and_cubic, h_mle_score, h_pen_score, h_scaled_inMeas, h_rem_inMeas,
    h_mle_bias, h_bias_shift1, h_bias_shift2, fun _ hn ↦ witness_pen_bias_zero hn⟩

end NonVacuityWitness

end PaperLib.Statistics

end
