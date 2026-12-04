module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Survival.LTRC.ProductLimitAsymptotics

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi

/-!
# IPCW LTRC Kernels, Unbiasedness, Square-Integrability, and Perturbation Bounds

Definitions, global measurability, exact finite-sample expectation unbiasedness, square
integrability, and uniform weight-perturbation bounds for Inverse Probability of Censoring and
Truncation Weighted (IPCW) $U$-statistics under left truncation and right censoring:

1. **Marked and Unmarked IPCW LTRC Kernels, Influence Functions, and Variance Estimators**:
   `ProbabilityTheory.ltrcMarkedIPCWKernel`, `ProbabilityTheory.ltrcIPCWKernel`,
   `ProbabilityTheory.ltrcMarkedIPCWUStatistic`, `ProbabilityTheory.ltrcIPCWUStatistic`,
   first-order IPCW weight-estimation influence `ProbabilityTheory.ltrcMarkedIPCWInfluence` /
   `ProbabilityTheory.ltrcIPCWInfluence`, asymptotic variance
   $\sigma_c^2 = \sigma_1^2 + \sigma_2^2 + 2\sigma_{12}$
   (`ProbabilityTheory.ltrcMarkedIPCWAsympVar`, `ProbabilityTheory.ltrcIPCWAsympVar`), and
   plug-in variance estimators (`ProbabilityTheory.ltrcMarkedIPCWVarEst`,
   `ProbabilityTheory.ltrcIPCWVarEst`, `ProbabilityTheory.ltrcEmpInfluence`).
2. **Measurability and Population IPCW Identities**: global Borel measurability of
   `ProbabilityTheory.ltrcWeightFun` and product-limit estimators
   (`ProbabilityTheory.measurable_ltrcProductLimit_uncurry`,
   `ProbabilityTheory.measurable_ltrcCensoringProductLimit_uncurry`,
   `ProbabilityTheory.measurable_lyndenBellLeftLim_uncurry`), and marked IPCW expectation
   unbiasedness (`ProbabilityTheory.integrable_and_integral_ltrcMarkedIPCWKernel_pi`,
   `ProbabilityTheory.integral_ltrcMarkedIPCWUStatistic_pi`).
3. **Square-Integrability and Weight-Perturbation Bounds**: quantitative product and first-order
   Taylor product bounds (`ProbabilityTheory.abs_prod_sub_prod_le`,
   `ProbabilityTheory.abs_prod_sub_prod_sub_sum_le`), $L^2(P^{\otimes(r+1)})$ integrability
   (`ProbabilityTheory.memLp_two_ltrcMarkedIPCWKernel`), and deterministic uniform weight
   perturbation bounds (`ProbabilityTheory.abs_ltrcMarkedIPCWKernel_sub_le`,
   `ProbabilityTheory.abs_ltrcMarkedIPCWUStatistic_sub_le`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. IPCW LTRC Kernels, $U$-Statistics, Influence Functions, and Variance Estimators -/

section IPCWDefinitions

/-- Marked IPCW LTRC kernel of order `r + 1` for entry times `L`, observed exit times `T`,
uncensored indicators `δ`, auxiliary marks `M : Ω → β`, weight function `w : ℝ → ℝ`, and
symmetric kernel `h : (Fin (r + 1) → ℝ × β) → ℝ`. -/
noncomputable def ltrcMarkedIPCWKernel {Ω β : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) : ℝ :=
  h (fun i ↦ (T (z i), M (z i))) *
    ∏ i : Fin (r + 1),
      if δ (z i) = true ∧ L (z i) < T (z i) then (w (T (z i)))⁻¹ else 0

/-- Definitional expansion of `ProbabilityTheory.ltrcMarkedIPCWKernel`. -/
theorem ltrcMarkedIPCWKernel_def {Ω β : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcMarkedIPCWKernel L T δ M w h z =
      h (fun i ↦ (T (z i), M (z i))) *
        ∏ i : Fin (r + 1),
          if δ (z i) = true ∧ L (z i) < T (z i) then (w (T (z i)))⁻¹ else 0 := rfl

@[simp]
theorem ltrcMarkedIPCWKernel_apply {Ω β : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcMarkedIPCWKernel L T δ M w h z =
      h (fun i ↦ (T (z i), M (z i))) *
        ∏ i : Fin (r + 1),
          if δ (z i) = true ∧ L (z i) < T (z i) then (w (T (z i)))⁻¹ else 0 := rfl

/-- Symmetry of `ltrcMarkedIPCWKernel` whenever `h` is symmetric. -/
theorem isSymmetricKernel_ltrcMarkedIPCWKernel {Ω β : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (w : ℝ → ℝ)
    {h : (Fin (r + 1) → ℝ × β) → ℝ} (hh : IsSymmetricKernel h) :
    IsSymmetricKernel (ltrcMarkedIPCWKernel L T δ M w h) := by
  intro e z
  rw [ltrcMarkedIPCWKernel_def, ltrcMarkedIPCWKernel_def]
  congr 1
  · exact hh e (fun i ↦ (T (z i), M (z i)))
  · exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- Unmarked IPCW LTRC kernel of order `r + 1` for entry times `L`, observed exit times `T`,
uncensored indicators `δ`, weight function `w : ℝ → ℝ`, and symmetric kernel
`h : (Fin (r + 1) → ℝ) → ℝ`. -/
noncomputable def ltrcIPCWKernel {Ω : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) : ℝ :=
  ltrcMarkedIPCWKernel L T δ (fun _ : Ω ↦ ()) w (fun y ↦ h (fun i ↦ (y i).1)) z

/-- Definitional expansion of `ProbabilityTheory.ltrcIPCWKernel`. -/
theorem ltrcIPCWKernel_def {Ω : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcIPCWKernel L T δ w h z =
      h (fun i ↦ T (z i)) *
        ∏ i : Fin (r + 1),
          if δ (z i) = true ∧ L (z i) < T (z i) then (w (T (z i)))⁻¹ else 0 := rfl

@[simp]
theorem ltrcIPCWKernel_apply {Ω : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (w : ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcIPCWKernel L T δ w h z =
      h (fun i ↦ T (z i)) *
        ∏ i : Fin (r + 1),
          if δ (z i) = true ∧ L (z i) < T (z i) then (w (T (z i)))⁻¹ else 0 := rfl

/-- Symmetry of `ltrcIPCWKernel` whenever `h` is symmetric. -/
theorem isSymmetricKernel_ltrcIPCWKernel {Ω : Type*} {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (w : ℝ → ℝ)
    {h : (Fin (r + 1) → ℝ) → ℝ} (hh : IsSymmetricKernel h) :
    IsSymmetricKernel (ltrcIPCWKernel L T δ w h) :=
  isSymmetricKernel_ltrcMarkedIPCWKernel L T δ (fun _ ↦ ()) w fun e y ↦
    hh e (fun i ↦ (y i).1)

/-- Identification of `ltrcIPCWKernel` with `ltrcOracleKernel` when `T = min X C` and
`δ = decide (X < C)`. -/
theorem ltrcIPCWKernel_eq_ltrcOracleKernel {Ω : Type*} {r : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin (r + 1) → Ω) :
    ltrcIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) w h z =
      ltrcOracleKernel L X C w h z := by
  rw [ltrcIPCWKernel_def, ltrcOracleKernel_def]
  simp only [decide_eq_true_eq]

/-- Marked empirical IPCW LTRC $U$-statistic of order `r + 1` with data-dependent weight
estimator `What : (Fin n → Ω) → ℝ → ℝ`. -/
noncomputable def ltrcMarkedIPCWUStatistic {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) : ℝ :=
  orderedUStatistic (ltrcMarkedIPCWKernel L T δ M (What z) h) z

/-- Definitional expansion of `ProbabilityTheory.ltrcMarkedIPCWUStatistic`. -/
theorem ltrcMarkedIPCWUStatistic_def {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) :
    ltrcMarkedIPCWUStatistic L T δ M What h z =
      orderedUStatistic (ltrcMarkedIPCWKernel L T δ M (What z) h) z := rfl

@[simp]
theorem ltrcMarkedIPCWUStatistic_apply {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) :
    ltrcMarkedIPCWUStatistic L T δ M What h z =
      orderedUStatistic (ltrcMarkedIPCWKernel L T δ M (What z) h) z := rfl

/-- Unmarked empirical IPCW LTRC $U$-statistic of order `r + 1` with data-dependent weight
estimator `What : (Fin n → Ω) → ℝ → ℝ`. -/
noncomputable def ltrcIPCWUStatistic {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) : ℝ :=
  ltrcMarkedIPCWUStatistic L T δ (fun _ : Ω ↦ ()) What (fun y ↦ h (fun i ↦ (y i).1)) z

/-- Definitional expansion of `ProbabilityTheory.ltrcIPCWUStatistic`. -/
theorem ltrcIPCWUStatistic_def {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcIPCWUStatistic L T δ What h z =
      orderedUStatistic (ltrcIPCWKernel L T δ (What z) h) z := rfl

@[simp]
theorem ltrcIPCWUStatistic_apply {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (What : (Fin n → Ω) → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcIPCWUStatistic L T δ What h z =
      orderedUStatistic (ltrcIPCWKernel L T δ (What z) h) z := rfl

/-- Identification of `ltrcIPCWUStatistic` with a constant weight function `w` and
`ltrcOracleUStatistic`. -/
theorem ltrcIPCWUStatistic_eq_ltrcOracleUStatistic {Ω : Type*} {r n : ℕ}
    (L X C : Ω → ℝ) (w : ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcIPCWUStatistic L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω))
        (fun _ ↦ w) h z =
      ltrcOracleUStatistic L X C w h z := by
  rw [ltrcIPCWUStatistic_def, ltrcOracleUStatistic_def]
  congr 1; funext y
  exact ltrcIPCWKernel_eq_ltrcOracleKernel L X C w h y

/-- First-order IPCW weight-estimation influence function
`ψ_W(z) = -E_Y[K_W(Y) * η(z, T(Y_0)) / W(T(Y_0))]` for marked kernels. -/
noncomputable def ltrcMarkedIPCWInfluence {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Ω) : ℝ :=
  -∫ y : Fin (r + 1) → Ω,
    ltrcMarkedIPCWKernel L T δ M W h y * (η z (T (y 0)) / W (T (y 0)))
    ∂(Measure.pi fun _ : Fin (r + 1) ↦ P)

/-- Definitional expansion of `ProbabilityTheory.ltrcMarkedIPCWInfluence`. -/
theorem ltrcMarkedIPCWInfluence_def {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Ω) :
    ltrcMarkedIPCWInfluence L T δ M P W η h z =
      -∫ y : Fin (r + 1) → Ω,
        ltrcMarkedIPCWKernel L T δ M W h y * (η z (T (y 0)) / W (T (y 0)))
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) := rfl

@[simp]
theorem ltrcMarkedIPCWInfluence_apply {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Ω) :
    ltrcMarkedIPCWInfluence L T δ M P W η h z =
      -∫ y : Fin (r + 1) → Ω,
        ltrcMarkedIPCWKernel L T δ M W h y * (η z (T (y 0)) / W (T (y 0)))
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) := rfl

/-- First-order IPCW weight-estimation influence function for unmarked kernels. -/
noncomputable def ltrcIPCWInfluence {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Ω) : ℝ :=
  ltrcMarkedIPCWInfluence L T δ (fun _ : Ω ↦ ()) P W η
    (fun y ↦ h (fun i ↦ (y i).1)) z

/-- Definitional expansion of `ProbabilityTheory.ltrcIPCWInfluence`. -/
theorem ltrcIPCWInfluence_def {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Ω) :
    ltrcIPCWInfluence L T δ P W η h z =
      -∫ y : Fin (r + 1) → Ω,
        ltrcIPCWKernel L T δ W h y * (η z (T (y 0)) / W (T (y 0)))
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) := rfl

@[simp]
theorem ltrcIPCWInfluence_apply {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) (z : Ω) :
    ltrcIPCWInfluence L T δ P W η h z =
      -∫ y : Fin (r + 1) → Ω,
        ltrcIPCWKernel L T δ W h y * (η z (T (y 0)) / W (T (y 0)))
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P) := rfl

/-- Asymptotic variance factor `σ_c^2 = E[(g₁ + ψ_W)^2] = σ₁^2 + σ₂^2 + 2 σ₁₂` for marked IPCW
LTRC $U$-statistics. -/
noncomputable def ltrcMarkedIPCWAsympVar {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) : ℝ :=
  ∫ z : Ω,
    (uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h) z +
      ltrcMarkedIPCWInfluence L T δ M P W η h z) ^ 2 ∂P

/-- Definitional expansion of `ProbabilityTheory.ltrcMarkedIPCWAsympVar`. -/
theorem ltrcMarkedIPCWAsympVar_def {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) :
    ltrcMarkedIPCWAsympVar L T δ M P W η h =
      ∫ z : Ω,
        (uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h) z +
          ltrcMarkedIPCWInfluence L T δ M P W η h z) ^ 2 ∂P := rfl

@[simp]
theorem ltrcMarkedIPCWAsympVar_apply {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ) :
    ltrcMarkedIPCWAsympVar L T δ M P W η h =
      ∫ z : Ω,
        (uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h) z +
          ltrcMarkedIPCWInfluence L T δ M P W η h z) ^ 2 ∂P := rfl

/-- Asymptotic variance factor `σ_c^2 = σ₁^2 + σ₂^2 + 2 σ₁₂` for unmarked IPCW LTRC
$U$-statistics. -/
noncomputable def ltrcIPCWAsympVar {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) : ℝ :=
  ltrcMarkedIPCWAsympVar L T δ (fun _ : Ω ↦ ()) P W η (fun y ↦ h (fun i ↦ (y i).1))

/-- Definitional expansion of `ProbabilityTheory.ltrcIPCWAsympVar`. -/
theorem ltrcIPCWAsympVar_def {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) :
    ltrcIPCWAsympVar L T δ P W η h =
      ∫ z : Ω,
        (uStatProj1 P (ltrcIPCWKernel L T δ W h) z +
          ltrcIPCWInfluence L T δ P W η h z) ^ 2 ∂P := rfl

@[simp]
theorem ltrcIPCWAsympVar_apply {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ) → ℝ) :
    ltrcIPCWAsympVar L T δ P W η h =
      ∫ z : Ω,
        (uStatProj1 P (ltrcIPCWKernel L T δ W h) z +
          ltrcIPCWInfluence L T δ P W η h z) ^ 2 ∂P := rfl

/-- Decomposition of `ltrcMarkedIPCWAsympVar` into `σ₁^2 + σ₂^2 + 2 σ₁₂`. -/
theorem ltrcMarkedIPCWAsympVar_eq_add {Ω β : Type*} [MeasurableSpace Ω] {r : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β) (P : Measure Ω)
    (W : ℝ → ℝ) (η : Ω → ℝ → ℝ) (h : (Fin (r + 1) → ℝ × β) → ℝ)
    (hg₁ : MemLp (uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h)) 2 P)
    (hψ : MemLp (ltrcMarkedIPCWInfluence L T δ M P W η h) 2 P) :
    ltrcMarkedIPCWAsympVar L T δ M P W η h =
      (∫ z, uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h) z ^ 2 ∂P) +
        (∫ z, ltrcMarkedIPCWInfluence L T δ M P W η h z ^ 2 ∂P) +
        2 * ∫ z, uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h) z *
          ltrcMarkedIPCWInfluence L T δ M P W η h z ∂P := by
  let g₁ := uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h)
  let ψ := ltrcMarkedIPCWInfluence L T δ M P W η h
  have h1 : Integrable (fun z ↦ g₁ z ^ 2) P := hg₁.integrable_sq
  have h2 : Integrable (fun z ↦ ψ z ^ 2) P := hψ.integrable_sq
  have h12 : Integrable (fun z ↦ 2 * (g₁ z * ψ z)) P := (hg₁.integrable_mul hψ).const_mul 2
  rw [ltrcMarkedIPCWAsympVar_def]
  change (∫ z, (g₁ z + ψ z) ^ 2 ∂P) = _
  simp_rw [show ∀ z, (g₁ z + ψ z) ^ 2 = (g₁ z ^ 2 + ψ z ^ 2) + 2 * (g₁ z * ψ z) from
    fun _ ↦ by ring]
  rw [integral_add (f := fun z ↦ g₁ z ^ 2 + ψ z ^ 2) (g := fun z ↦ 2 * (g₁ z * ψ z))
      (h1.add h2) h12,
    integral_add (f := fun z ↦ g₁ z ^ 2) (g := fun z ↦ ψ z ^ 2) h1 h2,
    integral_const_mul]

/-- Plug-in empirical variance estimator `σ_hat_c^2 = n⁻¹ ∑ k, (g₁_hat_k + ψ_hat_k)^2` for
marked IPCW LTRC $U$-statistics. -/
noncomputable def ltrcMarkedIPCWVarEst {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) : ℝ :=
  let Uhat := ltrcMarkedIPCWUStatistic L T δ M What h z
  let KWhat := ltrcMarkedIPCWKernel L T δ M (What z) h
  (n : ℝ)⁻¹ * ∑ k : Fin n,
    (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, KWhat (Fin.cons (z k) (z ∘ j)) - Uhat) -
     ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
       KWhat (z ∘ e) * (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2

/-- Definitional expansion of `ProbabilityTheory.ltrcMarkedIPCWVarEst`. -/
theorem ltrcMarkedIPCWVarEst_def {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) :
    ltrcMarkedIPCWVarEst L T δ M What etahat h z =
      let Uhat := ltrcMarkedIPCWUStatistic L T δ M What h z
      let KWhat := ltrcMarkedIPCWKernel L T δ M (What z) h
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, KWhat (Fin.cons (z k) (z ∘ j)) - Uhat) -
         ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
           KWhat (z ∘ e) * (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2 := rfl

@[simp]
theorem ltrcMarkedIPCWVarEst_apply {Ω β : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool) (M : Ω → β)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω) :
    ltrcMarkedIPCWVarEst L T δ M What etahat h z =
      let Uhat := ltrcMarkedIPCWUStatistic L T δ M What h z
      let KWhat := ltrcMarkedIPCWKernel L T δ M (What z) h
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, KWhat (Fin.cons (z k) (z ∘ j)) - Uhat) -
         ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
           KWhat (z ∘ e) * (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2 := rfl

/-- Plug-in empirical variance estimator for unmarked IPCW LTRC $U$-statistics. -/
noncomputable def ltrcIPCWVarEst {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) : ℝ :=
  ltrcMarkedIPCWVarEst L T δ (fun _ : Ω ↦ ()) What etahat (fun y ↦ h (fun i ↦ (y i).1)) z

/-- Definitional expansion of `ProbabilityTheory.ltrcIPCWVarEst`. -/
theorem ltrcIPCWVarEst_def {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcIPCWVarEst L T δ What etahat h z =
      let Uhat := ltrcIPCWUStatistic L T δ What h z
      let KWhat := ltrcIPCWKernel L T δ (What z) h
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, KWhat (Fin.cons (z k) (z ∘ j)) - Uhat) -
         ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
           KWhat (z ∘ e) * (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2 := rfl

@[simp]
theorem ltrcIPCWVarEst_apply {Ω : Type*} {r n : ℕ}
    (L T : Ω → ℝ) (δ : Ω → Bool)
    (What : (Fin n → Ω) → ℝ → ℝ) (etahat : (Fin n → Ω) → Ω → ℝ → ℝ)
    (h : (Fin (r + 1) → ℝ) → ℝ) (z : Fin n → Ω) :
    ltrcIPCWVarEst L T δ What etahat h z =
      let Uhat := ltrcIPCWUStatistic L T δ What h z
      let KWhat := ltrcIPCWKernel L T δ (What z) h
      (n : ℝ)⁻¹ * ∑ k : Fin n,
        (((n : ℝ)⁻¹ ^ r * ∑ j : Fin r → Fin n, KWhat (Fin.cons (z k) (z ∘ j)) - Uhat) -
         ((n : ℝ)⁻¹ ^ (r + 1) * ∑ e : Fin (r + 1) → Fin n,
           KWhat (z ∘ e) * (etahat z (z k) (T (z (e 0))) / What z (T (z (e 0)))))) ^ 2 := rfl

/-- Data-driven empirical counting-process influence estimator `ξ_hat^{(a)}(E, T, δ; z, ω, x)`
for LTRC product-limit estimators on `[a, τ]`. -/
noncomputable def ltrcEmpInfluence {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (δ : Ω → Bool) (a : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) : ℝ :=
  (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true
    then (ltrcEmpAtRisk E T z (T ω))⁻¹ else 0) -
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
        E ω < T (z i) ∧ T (z i) ≤ T ω
      then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0

/-- Definitional expansion of `ProbabilityTheory.ltrcEmpInfluence`. -/
theorem ltrcEmpInfluence_def {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (δ : Ω → Bool) (a : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) :
    ltrcEmpInfluence E T δ a z ω x =
      (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true
        then (ltrcEmpAtRisk E T z (T ω))⁻¹ else 0) -
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
            E ω < T (z i) ∧ T (z i) ≤ T ω
          then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0 := rfl

@[simp]
theorem ltrcEmpInfluence_apply {Ω : Type*} {n : ℕ}
    (E T : Ω → ℝ) (δ : Ω → Bool) (a : ℝ) (z : Fin n → Ω) (ω : Ω) (x : ℝ) :
    ltrcEmpInfluence E T δ a z ω x =
      (if E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true
        then (ltrcEmpAtRisk E T z (T ω))⁻¹ else 0) -
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if E (z i) < T (z i) ∧ a < T (z i) ∧ T (z i) ≤ x ∧ δ (z i) = true ∧
            E ω < T (z i) ∧ T (z i) ≤ T ω
          then (ltrcEmpAtRisk E T z (T (z i)))⁻¹ ^ 2 else 0 := rfl

end IPCWDefinitions

/-! ### 2. Measurability and Population Marked IPCW Identities -/

section MeasurabilityAndPopulation

/-- Global Borel measurability of `ltrcWeightFun L C P` for any finite measure `P`. -/
theorem ltrcWeightFun_measurable {Ω : Type*} [MeasurableSpace Ω]
    {L C : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hL : Measurable L) (hC : Measurable C) :
    Measurable (ltrcWeightFun L C P) := by
  let μY : Measure (ℝ × ℝ) := P.map (fun ω ↦ (C ω, L ω))
  let S : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S then 1 else 0
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
  have hG : Measurable G := Measurable.ite hS measurable_const measurable_const
  have hint_meas : Measurable (fun x : ℝ ↦ ∫ y : ℝ × ℝ, G (x, y) ∂μY) :=
    (hG.stronglyMeasurable.integral_prod_right' (ν := μY)).measurable
  have heq : (fun x : ℝ ↦ ∫ y : ℝ × ℝ, G (x, y) ∂μY) = ltrcWeightFun L C P := by
    ext x
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ G (x, y)) = A.indicator (1 : ℝ × ℝ → ℝ) := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [G, S, A, hy]
    rw [hGx, integral_indicator_one hA, ltrcWeightFun_def, measureReal_def, measureReal_def,
      Measure.map_apply (hC.prodMk hL) hA]
    rfl
  exact heq ▸ hint_meas

/-- Representative-based formula for `ltrcProductLimit` on `Fin n` without `Finset.image` on `ℝ`,
yielding joint measurability in `(z, x) : (Fin n → Ω) × ℝ`. -/
theorem ltrcProductLimit_eq_prod_rep {n : ℕ} (L t : Fin n → ℝ) (δ : Fin n → Bool) (x : ℝ) :
    ltrcProductLimit L t δ x =
      ∏ i : Fin n,
        if L i < t i ∧ δ i = true ∧ t i ≤ x ∧
            (∀ j : Fin n, L j < t j → δ j = true → t j = t i → i ≤ j)
        then 1 - (ltrcEventCountAt L t δ (t i) : ℝ) / (ltrcAtRiskCount L t (t i) : ℝ)
        else 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ L i < t i ∧ δ i = true ∧ t i ≤ x
  let R : Finset (Fin n) := S.filter fun i ↦ ∀ j ∈ S, t j = t i → i ≤ j
  have hR_eq :
      (∏ i ∈ R, (1 - (ltrcEventCountAt L t δ (t i) : ℝ) / (ltrcAtRiskCount L t (t i) : ℝ))) =
      ∏ i : Fin n,
        if L i < t i ∧ δ i = true ∧ t i ≤ x ∧
            (∀ j : Fin n, L j < t j → δ j = true → t j = t i → i ≤ j)
        then 1 - (ltrcEventCountAt L t δ (t i) : ℝ) / (ltrcAtRiskCount L t (t i) : ℝ)
        else 1 := by
    rw [← Finset.prod_filter]
    congr 1; ext i
    simp only [R, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hLi, hδi, hti⟩, hmin⟩
      exact ⟨hLi, hδi, hti, fun j hLj hδj hji ↦ hmin j ⟨hLj, hδj, hji ▸ hti⟩ hji⟩
    · rintro ⟨hLi, hδi, hti, hmin⟩
      exact ⟨⟨hLi, hδi, hti⟩, fun j ⟨hLj, hδj, _⟩ hji ↦ hmin j hLj hδj hji⟩
  rw [← hR_eq, ltrcProductLimit_def]
  refine (Finset.prod_bij (fun i _ ↦ t i) ?_ ?_ ?_ ?_).symm
  · intro i hi
    obtain ⟨hiS, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨hLi, hδi, hti⟩ := (Finset.mem_filter.mp hiS).2
    exact Finset.mem_filter.mpr ⟨mem_ltrcEventTimeFinset_iff.mpr ⟨i, hLi, hδi, rfl⟩, hti⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨hi₁S, hmin₁⟩ := Finset.mem_filter.mp hi₁
    obtain ⟨hi₂S, hmin₂⟩ := Finset.mem_filter.mp hi₂
    exact le_antisymm (hmin₁ i₂ hi₂S heq.symm) (hmin₂ i₁ hi₁S heq)
  · intro u hu
    obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
    let F : Finset (Fin n) := S.filter fun i ↦ t i = u
    have hF_ne : F.Nonempty := by
      obtain ⟨i, hLi, hδi, htu⟩ := mem_ltrcEventTimeFinset_iff.mp huD
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLi, hδi, htu ▸ hux⟩, htu⟩⟩
    let i₀ : Fin n := F.min' hF_ne
    have hi₀F : i₀ ∈ F := Finset.min'_mem F hF_ne
    obtain ⟨hi₀S, hti₀⟩ := Finset.mem_filter.mp hi₀F
    refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, fun j hjS hji₀ ↦ ?_⟩, hti₀⟩
    exact F.min'_le j (Finset.mem_filter.mpr ⟨hjS, hji₀.trans hti₀⟩)
  · intro _ _; rfl

private lemma measurable_ltrcEventCountAt_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (i : Fin n) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      (ltrcEventCountAt (fun k ↦ L (p.1 k)) (fun k ↦ T (p.1 k))
        (fun k ↦ δ (p.1 k)) (T (p.1 i)) : ℝ)) := by
  simp_rw [ltrcEventCountAt_def, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hLj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ L (p.1 j)) :=
    hL.comp ((measurable_pi_apply j).comp measurable_fst)
  have hTj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 j)) :=
    hT.comp ((measurable_pi_apply j).comp measurable_fst)
  have hTi : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 i)) :=
    hT.comp ((measurable_pi_apply i).comp measurable_fst)
  have hδj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ δ (p.1 j)) :=
    hδ.comp ((measurable_pi_apply j).comp measurable_fst)
  exact Measurable.ite
    ((measurableSet_lt hLj hTj).inter
      ((measurableSet_eq_fun hTj hTi).inter (hδj (measurableSet_singleton true))))
    measurable_const measurable_const

private lemma measurable_ltrcAtRiskCount_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} (hL : Measurable L) (hT : Measurable T) (i : Fin n) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      (ltrcAtRiskCount (fun k ↦ L (p.1 k)) (fun k ↦ T (p.1 k)) (T (p.1 i)) : ℝ)) := by
  simp_rw [ltrcAtRiskCount_def, Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hLj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ L (p.1 j)) :=
    hL.comp ((measurable_pi_apply j).comp measurable_fst)
  have hTj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 j)) :=
    hT.comp ((measurable_pi_apply j).comp measurable_fst)
  have hTi : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 i)) :=
    hT.comp ((measurable_pi_apply i).comp measurable_fst)
  exact Measurable.ite ((measurableSet_lt hLj hTi).inter (measurableSet_le hTi hTj))
    measurable_const measurable_const

private lemma measurable_ltrcProductLimit_factor {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (i : Fin n) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      if L (p.1 i) < T (p.1 i) ∧ δ (p.1 i) = true ∧ T (p.1 i) ≤ p.2 ∧
          (∀ j : Fin n, L (p.1 j) < T (p.1 j) → δ (p.1 j) = true → T (p.1 j) = T (p.1 i) → i ≤ j)
      then 1 - (ltrcEventCountAt (fun k ↦ L (p.1 k)) (fun k ↦ T (p.1 k))
          (fun k ↦ δ (p.1 k)) (T (p.1 i)) : ℝ) /
        (ltrcAtRiskCount (fun k ↦ L (p.1 k)) (fun k ↦ T (p.1 k)) (T (p.1 i)) : ℝ)
      else 1) := by
  have hLi : Measurable (fun p : (Fin n → Ω) × ℝ ↦ L (p.1 i)) :=
    hL.comp ((measurable_pi_apply i).comp measurable_fst)
  have hTi : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 i)) :=
    hT.comp ((measurable_pi_apply i).comp measurable_fst)
  have hδi : Measurable (fun p : (Fin n → Ω) × ℝ ↦ δ (p.1 i)) :=
    hδ.comp ((measurable_pi_apply i).comp measurable_fst)
  have hB : ∀ j : Fin n, MeasurableSet {p : (Fin n → Ω) × ℝ |
      L (p.1 j) < T (p.1 j) ∧ δ (p.1 j) = true ∧ T (p.1 j) = T (p.1 i) ∧ ¬ i ≤ j} := fun j ↦ by
    have hLj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ L (p.1 j)) :=
      hL.comp ((measurable_pi_apply j).comp measurable_fst)
    have hTj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ T (p.1 j)) :=
      hT.comp ((measurable_pi_apply j).comp measurable_fst)
    have hδj : Measurable (fun p : (Fin n → Ω) × ℝ ↦ δ (p.1 j)) :=
      hδ.comp ((measurable_pi_apply j).comp measurable_fst)
    exact (measurableSet_lt hLj hTj).inter ((hδj (measurableSet_singleton true)).inter
      ((measurableSet_eq_fun hTj hTi).inter (MeasurableSet.const (¬ i ≤ j))))
  have h4 : MeasurableSet {p : (Fin n → Ω) × ℝ |
      ∀ j : Fin n, L (p.1 j) < T (p.1 j) → δ (p.1 j) = true → T (p.1 j) = T (p.1 i) → i ≤ j} := by
    have heq : {p : (Fin n → Ω) × ℝ |
        ∀ j : Fin n, L (p.1 j) < T (p.1 j) → δ (p.1 j) = true → T (p.1 j) = T (p.1 i) → i ≤ j} =
        ⋂ j : Fin n, ({p : (Fin n → Ω) × ℝ |
          L (p.1 j) < T (p.1 j) ∧ δ (p.1 j) = true ∧ T (p.1 j) = T (p.1 i) ∧ ¬ i ≤ j})ᶜ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not]
    exact heq ▸ MeasurableSet.iInter fun j ↦ (hB j).compl
  have hcond : MeasurableSet {p : (Fin n → Ω) × ℝ |
      L (p.1 i) < T (p.1 i) ∧ δ (p.1 i) = true ∧ T (p.1 i) ≤ p.2 ∧
      ∀ j : Fin n, L (p.1 j) < T (p.1 j) → δ (p.1 j) = true → T (p.1 j) = T (p.1 i) → i ≤ j} :=
    (measurableSet_lt hLi hTi).inter ((hδi (measurableSet_singleton true)).inter
      ((measurableSet_le hTi measurable_snd).inter h4))
  exact Measurable.ite hcond (measurable_const.sub
    ((measurable_ltrcEventCountAt_eval hL hT hδ i).div
      (measurable_ltrcAtRiskCount_eval hL hT i))) (measurable_const (a := (1 : ℝ)))

/-- Joint measurability of `ltrcProductLimit` on `(Fin n → Ω) × ℝ`. -/
theorem measurable_ltrcProductLimit_uncurry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      ltrcProductLimit (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i)) (fun i ↦ δ (p.1 i)) p.2) := by
  simp_rw [ltrcProductLimit_eq_prod_rep]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_ltrcProductLimit_factor hL hT hδ i

/-- Joint measurability of `ltrcCensoringProductLimit` on `(Fin n → Ω) × ℝ`. -/
theorem measurable_ltrcCensoringProductLimit_uncurry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      ltrcCensoringProductLimit (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i))
        (fun i ↦ δ (p.1 i)) p.2) := by
  have heq :
      (fun p : (Fin n → Ω) × ℝ ↦
        ltrcCensoringProductLimit (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i))
          (fun i ↦ δ (p.1 i)) p.2) =
      fun p : (Fin n → Ω) × ℝ ↦
        ltrcProductLimit (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i))
          (fun i ↦ !δ (p.1 i)) p.2 :=
    funext fun p ↦ ltrcCensoringProductLimit_def _ _ _ _
  have hnot : Measurable (fun ω ↦ !δ ω) := by
    have hite : (fun ω ↦ !δ ω) = fun ω ↦ if δ ω = true then false else true :=
      funext fun ω ↦ by cases δ ω <;> rfl
    exact hite ▸ Measurable.ite (hδ (measurableSet_singleton true))
      (measurable_const (a := false)) (measurable_const (a := true))
  rw [heq]
  exact measurable_ltrcProductLimit_uncurry (L := L) (T := T) (δ := fun ω ↦ !δ ω) hL hT hnot

/-- Joint measurability of `lyndenBellLeftLim` on `(Fin n → Ω) × ℝ`. -/
theorem measurable_lyndenBellLeftLim_uncurry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L T : Ω → ℝ} (hL : Measurable L) (hT : Measurable T) :
    Measurable (fun p : (Fin n → Ω) × ℝ ↦
      lyndenBellLeftLim (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i)) p.2) := by
  have heq :
      (fun p : (Fin n → Ω) × ℝ ↦
        lyndenBellLeftLim (fun i ↦ L (p.1 i)) (fun i ↦ T (p.1 i)) p.2) =
      fun p : (Fin n → Ω) × ℝ ↦
        ltrcProductLimit (fun i ↦ -T (p.1 i)) (fun i ↦ -L (p.1 i))
          (fun _ ↦ true) (-p.2) :=
    funext fun p ↦ lyndenBellLeftLim_def _ _ _
  rw [heq]
  exact (measurable_ltrcProductLimit_uncurry
      (L := fun ω ↦ -T ω) (T := fun ω ↦ -L ω) (δ := fun _ ↦ true)
      hT.neg hL.neg measurable_const).comp
    (measurable_fst.prodMk measurable_snd.neg)

private def piProdEquivMarked {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (m : ℕ) :
    (Fin m → α × β) ≃ᵐ (Fin m → α) × (Fin m → β) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv | (_, _) => rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private lemma measurePreserving_piProdMarked {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ m : ℕ, MeasurePreserving (piProdEquivMarked m)
      (Measure.pi fun _ : Fin m ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))
  | 0 => by
    refine ⟨(piProdEquivMarked 0).measurable, ?_⟩
    ext s _
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
      subst huniv; simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  | m + 1 => by
    have ih := measurePreserving_piProdMarked μ ν m
    let eZ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0
    let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm
    let eB := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
    have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ.prod ν) 0
    have mp2 := (MeasurePreserving.id (μ.prod ν)).prod ih
    let swapMid : (α × β) × ((Fin m → α) × (Fin m → β)) ≃ᵐ
        (α × (Fin m → α)) × (β × (Fin m → β)) :=
      { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun | ((_, _), (_, _)) => rfl
        right_inv := fun | ((_, _), (_, _)) => rfl
        measurable_toFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun :=
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    have mp3 : MeasurePreserving swapMid
        ((μ.prod ν).prod ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν)))
        ((μ.prod (Measure.pi fun _ : Fin m ↦ μ)).prod (ν.prod (Measure.pi fun _ : Fin m ↦ ν))) := by
      refine ⟨swapMid.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
      rw [Measure.map_apply swapMid.measurable (hs.prod ht)]
      let f : α × (Fin m → α) → ℝ≥0∞ := s.indicator 1
      let g : β × (Fin m → β) → ℝ≥0∞ := t.indicator 1
      have hf_m : Measurable f := measurable_const.indicator hs
      have hg_m : Measurable g := measurable_const.indicator ht
      have hpre : (⇑swapMid ⁻¹' (s ×ˢ t)).indicator
          (1 : (α × β) × ((Fin m → α) × (Fin m → β)) → ℝ≥0∞) =
          fun p ↦ f (p.1.1, p.2.1) * g (p.1.2, p.2.2) := by
        ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
        by_cases ha : (a₁, a₂) ∈ s <;> by_cases hb : (b₁, b₂) ∈ t <;>
          simp [f, g, swapMid, ha, hb]
      rw [← lintegral_indicator_one (swapMid.measurable (hs.prod ht)), hpre,
        lintegral_prod
          (fun p : (α × β) × ((Fin m → α) × (Fin m → β)) ↦ f (p.1.1, p.2.1) * g (p.1.2, p.2.2))
          ((hf_m.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))).mul (hg_m.comp
            ((measurable_snd.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd)))).aemeasurable]
      have hin : ∀ p₁ : α × β,
          (∫⁻ p₂ : (Fin m → α) × (Fin m → β), f (p₁.1, p₂.1) * g (p₁.2, p₂.2)
            ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))) =
          (∫⁻ a₂, f (p₁.1, a₂) ∂(Measure.pi fun _ : Fin m ↦ μ)) *
            (∫⁻ b₂, g (p₁.2, b₂) ∂(Measure.pi fun _ : Fin m ↦ ν)) := fun p₁ ↦
        lintegral_prod_mul (hf_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (hg_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hin]
      rw [lintegral_prod_mul (Measurable.lintegral_prod_right' hf_m).aemeasurable
          (Measurable.lintegral_prod_right' hg_m).aemeasurable,
        ← lintegral_prod f hf_m.aemeasurable, ← lintegral_prod g hg_m.aemeasurable,
        lintegral_indicator_one hs, lintegral_indicator_one ht]
    have mp4 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm.prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hcomp : ⇑(piProdEquivMarked (m + 1) (α := α) (β := β)) =
        Prod.map eA eB ∘ ⇑swapMid ∘ Prod.map id ⇑(piProdEquivMarked m) ∘ ⇑eZ := by
      ext z i
      · refine Fin.cases ?_ ?_ i
        · simp [piProdEquivMarked, eZ, eA, swapMid]
        · intro j; simp [piProdEquivMarked, eZ, eA, swapMid, Fin.tail]
      · refine Fin.cases ?_ ?_ i
        · simp [piProdEquivMarked, eZ, eB, swapMid]
        · intro j; simp [piProdEquivMarked, eZ, eB, swapMid, Fin.tail]
    rw [hcomp]
    exact mp4.comp (mp3.comp (mp2.comp mp1))

private lemma integral_pi_prod_eq_prod_marked {γ : Type*} [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] :
    ∀ {m : ℕ} (f : Fin m → γ → ℝ),
      (∀ i, Integrable (f i) ν) →
      (∫ y : Fin m → γ, (∏ i : Fin m, f i (y i)) ∂(Measure.pi fun _ : Fin m ↦ ν)) =
        ∏ i : Fin m, ∫ u, f i u ∂ν
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ γ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hpt : (fun p : γ × (Fin m → γ) ↦ ∏ i : Fin (m + 1), f i (e p i)) =
        fun p ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := funext fun p ↦ by
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.prod_univ_succ]; simp
    rw [← hmp.integral_comp' (g := fun y : Fin (m + 1) → γ ↦ ∏ i : Fin (m + 1), f i (y i)), hpt]
    rw [integral_prod_mul (f 0) (fun u : Fin m → γ ↦ ∏ j : Fin m, f j.succ (u j)),
      integral_pi_prod_eq_prod_marked ν (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_prod_eq_prod_marked {γ : Type*} [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] :
    ∀ {m : ℕ} (f : Fin m → γ → ℝ≥0∞),
      (∀ i, AEMeasurable (f i) ν) →
      (∫⁻ y : Fin m → γ, (∏ i : Fin m, f i (y i)) ∂(Measure.pi fun _ : Fin m ↦ ν)) =
        ∏ i : Fin m, ∫⁻ u, f i u ∂ν
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    let πm : Measure (Fin m → γ) := Measure.pi fun _ : Fin m ↦ ν
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ γ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    have hpt : (fun p : γ × (Fin m → γ) ↦ ∏ i : Fin (m + 1), f i (e p i)) =
        fun p ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := funext fun p ↦ by
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.prod_univ_succ]; simp
    let g0 : γ → ℝ≥0∞ := (hf 0).mk (f 0)
    let gt : Fin m → γ → ℝ≥0∞ := fun j ↦ (hf j.succ).mk (f j.succ)
    have hmeas_tail : Measurable (fun u : Fin m → γ ↦ ∏ j : Fin m, gt j (u j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (hf j.succ).measurable_mk.comp (measurable_pi_apply j)
    have htail_ae : (fun u : Fin m → γ ↦ ∏ j : Fin m, f j.succ (u j)) =ᵐ[πm]
        fun u : Fin m → γ ↦ ∏ j : Fin m, gt j (u j) :=
      (ae_all_iff.mpr fun j ↦
        (measurePreserving_eval (fun _ : Fin m ↦ ν) j).quasiMeasurePreserving.ae
          (hf j.succ).ae_eq_mk).mono fun u hu ↦ Finset.prod_congr rfl fun j _ ↦ hu j
    have hprod_ae :
        (fun p : γ × (Fin m → γ) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) =ᵐ[ν.prod πm]
        fun p : γ × (Fin m → γ) ↦ g0 p.1 * ∏ j : Fin m, gt j (p.2 j) :=
      (Measure.quasiMeasurePreserving_fst.ae (hf 0).ae_eq_mk).mp
        ((Measure.quasiMeasurePreserving_snd.ae htail_ae).mono fun p hp2 hp1 ↦
          congrArg₂ (· * ·) hp1 hp2)
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding, hpt]
    rw [lintegral_congr_ae hprod_ae,
      lintegral_prod_mul (hf 0).measurable_mk.aemeasurable hmeas_tail.aemeasurable,
      ← lintegral_congr_ae (hf 0).ae_eq_mk, ← lintegral_congr_ae htail_ae,
      lintegral_pi_prod_eq_prod_marked ν (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Fin.prod_univ_succ]

/-- Integrability and exact expectation identity for `ltrcMarkedIPCWKernel` under
`(C, L) ⟂ᵢ (X, M)`: when `T = min X C`, `δ = decide (X < C)`, `0 < ltrcWeightFun L C P (X ω)` a.e.,
and `h` is integrable under `(P.map (fun ω ↦ (X ω, M ω)))^{⊗ (r + 1)}`,
`ltrcMarkedIPCWKernel L T δ M (ltrcWeightFun L C P) h` is integrable under `P^{⊗ (r + 1)}` with
expectation equal to `∫ u, h u ∂(P.map (fun ω ↦ (X ω, M ω)))^{⊗ (r + 1)}`. -/
theorem integrable_and_integral_ltrcMarkedIPCWKernel_pi {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))) :
    Integrable
        (ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M
          (ltrcWeightFun L C P) h)
        (Measure.pi fun _ : Fin (r + 1) ↦ P) ∧
      (∫ z : Fin (r + 1) → Ω,
          ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M
            (ltrcWeightFun L C P) h z
          ∂(Measure.pi fun _ : Fin (r + 1) ↦ P)) =
        ∫ u : Fin (r + 1) → ℝ × β, h u
          ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))) := by
  let XM : Ω → ℝ × β := fun ω ↦ (X ω, M ω)
  let Y : Ω → ℝ × ℝ := fun ω ↦ (C ω, L ω)
  let μXM : Measure (ℝ × β) := P.map XM
  let μY : Measure (ℝ × ℝ) := P.map Y
  let πXM : Measure (Fin (r + 1) → ℝ × β) := Measure.pi fun _ : Fin (r + 1) ↦ μXM
  let πY : Measure (Fin (r + 1) → ℝ × ℝ) := Measure.pi fun _ : Fin (r + 1) ↦ μY
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let w : ℝ → ℝ := ltrcWeightFun L C P
  have hXM_meas : Measurable XM := hX.prodMk hM
  have hprod : HasLaw (fun ω ↦ (XM ω, Y ω)) (μXM.prod μY) P :=
    hIndep.hasLaw_prod (hasLaw_map hXM_meas.aemeasurable) (hasLaw_map hCL.aemeasurable)
  have hpi_map :
      πP.map (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (XM (z i), Y (z i))) =
      Measure.pi fun _ : Fin (r + 1) ↦ μXM.prod μY := by
    rw [Measure.pi_map_pi fun _ ↦ hprod.aemeasurable]
    exact congrArg Measure.pi (funext fun _ ↦ hprod.map_eq)
  have hsplit_meas :
      Measurable (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ XM (z i), fun i ↦ Y (z i))) :=
    (measurable_pi_iff.mpr fun i ↦ hXM_meas.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ hCL.comp (measurable_pi_apply i))
  have hsplit_law :
      HasLaw (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ XM (z i), fun i ↦ Y (z i)))
        (πXM.prod πY) πP := by
    refine ⟨hsplit_meas.aemeasurable, ?_⟩
    have hmeas_z : Measurable (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (XM (z i), Y (z i))) :=
      measurable_pi_iff.mpr fun i ↦
        (hXM_meas.comp (measurable_pi_apply i)).prodMk (hCL.comp (measurable_pi_apply i))
    rw [show (fun z : Fin (r + 1) → Ω ↦ (fun i ↦ XM (z i), fun i ↦ Y (z i))) =
        ⇑(piProdEquivMarked (r + 1)) ∘
          (fun (z : Fin (r + 1) → Ω) (i : Fin (r + 1)) ↦ (XM (z i), Y (z i))) from rfl,
      ← Measure.map_map (piProdEquivMarked (r + 1)).measurable hmeas_z,
      hpi_map, (measurePreserving_piProdMarked μXM μY (r + 1)).map_eq]
  have hw_meas : Measurable w :=
    ltrcWeightFun_measurable (measurable_snd.comp hCL) (measurable_fst.comp hCL)
  have hw_pos_μXM : ∀ᵐ u ∂μXM, 0 < w u.1 :=
    (ae_map_iff hXM_meas.aemeasurable
      (measurableSet_lt measurable_const (hw_meas.comp measurable_fst))).mpr hw_pos
  have hw_pos_πXM : ∀ᵐ u ∂πXM, ∀ i : Fin (r + 1), 0 < w (u i).1 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin (r + 1) ↦ μXM) i).quasiMeasurePreserving.ae hw_pos_μXM
  let S₂ : Set (ℝ × (ℝ × ℝ)) := {p | p.2.2 < p.1 ∧ p.1 < p.2.1}
  let g₂ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ if p ∈ S₂ then (w p.1)⁻¹ else 0
  have hg₂_meas : Measurable g₂ :=
    Measurable.ite ((measurableSet_lt (measurable_snd.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)))
      (hw_meas.inv.comp measurable_fst) measurable_const
  let g : ℝ → ℝ × ℝ → ℝ := fun x y ↦ g₂ (x, y)
  have hg_meas : Measurable (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2) := hg₂_meas
  let K : (Fin (r + 1) → ℝ × β) × (Fin (r + 1) → ℝ × ℝ) → ℝ :=
    fun p ↦ h p.1 * ∏ i : Fin (r + 1), g₂ ((p.1 i).1, p.2 i)
  have hK_meas : Measurable K :=
    (hh_meas.comp measurable_fst).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦
        hg₂_meas.comp ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd)))
  have hK_eq : ∀ z : Fin (r + 1) → Ω,
      ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M w h z =
        K (fun i ↦ XM (z i), fun i ↦ Y (z i)) := fun z ↦ by
    dsimp only [ltrcMarkedIPCWKernel, K, g₂, S₂, XM, Y]
    simp_rw [decide_eq_true_eq]
    by_cases hall : ∀ i : Fin (r + 1), X (z i) < C (z i) ∧ L (z i) < min (X (z i)) (C (z i))
    · have hmin : (fun i ↦ (min (X (z i)) (C (z i)), M (z i))) =
          fun i ↦ (X (z i), M (z i)) :=
        funext fun i ↦ Prod.ext (min_eq_left (hall i).1.le) rfl
      rw [hmin]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hxc := (hall i).1
      have hlx : L (z i) < X (z i) := min_eq_left hxc.le ▸ (hall i).2
      simp [hxc, hlx, min_eq_left hxc.le]
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hnot : (X (z i₀), (C (z i₀), L (z i₀))) ∉
          {p : ℝ × ℝ × ℝ | p.2.2 < p.1 ∧ p.1 < p.2.1} := fun hmem ↦
        (hi₀ hmem.2).not_gt ((min_eq_left hmem.2.le).symm ▸ hmem.1)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          by_cases h1 : X (z i₀) < C (z i₀) ∧ L (z i₀) < min (X (z i₀)) (C (z i₀))
          · exact absurd (hi₀ h1.1) h1.2.not_ge
          · simp only [h1, ↓reduceIte]),
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hnot, ↓reduceIte]),
        mul_zero, mul_zero]
  have hinner_enorm : ∀ x : ℝ, 0 < w x → (∫⁻ y : ℝ × ℝ, ‖g x y‖ₑ ∂μY) = 1 := fun x hxpos ↦ by
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hpt : (fun y : ℝ × ℝ ↦ ‖g x y‖ₑ) = A.indicator (fun _ ↦ ‖(w x)⁻¹‖ₑ) := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [g, g₂, S₂, A, hy]
    rw [hpt, lintegral_indicator hA, setLIntegral_const]
    have hμYA : μY A = ENNReal.ofReal (w x) := by
      rw [← ofReal_measureReal]
      congr 1
      exact (measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl : (μY.real A) = w x)
    rw [hμYA, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hxpos),
      ENNReal.ofReal_inv_of_pos hxpos, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hxpos).ne'
        ENNReal.ofReal_ne_top]
  have hK_int : Integrable K (πXM.prod πY) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hK_meas.eNorm.aemeasurable]
    have houter : ∀ᵐ u ∂πXM, (∫⁻ y : Fin (r + 1) → ℝ × ℝ, ‖K (u, y)‖ₑ ∂πY) = ‖h u‖ₑ := by
      filter_upwards [hw_pos_πXM] with u hxpos
      have hpt : (fun y : Fin (r + 1) → ℝ × ℝ ↦ ‖K (u, y)‖ₑ) =
          fun y ↦ ‖h u‖ₑ * ∏ i : Fin (r + 1), ‖g (u i).1 (y i)‖ₑ := by
        ext y
        simp only [K, g, eNorm_mul]
        congr 1
        induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eNorm_mul, ih]
      have hprod_meas : Measurable
          (fun y : Fin (r + 1) → ℝ × ℝ ↦ ∏ i : Fin (r + 1), ‖g (u i).1 (y i)‖ₑ) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm.comp (measurable_pi_apply i)
      rw [hpt, lintegral_const_mul _ hprod_meas,
        lintegral_pi_prod_eq_prod_marked μY (fun i v ↦ ‖g (u i).1 v‖ₑ) fun i ↦
          (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable,
        Finset.prod_eq_one fun i _ ↦ hinner_enorm (u i).1 (hxpos i), mul_one]
    rw [lintegral_congr_ae houter]
    exact hh_int.hasFiniteIntegral
  have hK_fun : ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω))
      (fun ω ↦ decide (X ω < C ω)) M w h =
      fun z ↦ K (fun i ↦ XM (z i), fun i ↦ Y (z i)) :=
    funext hK_eq
  have hint_P : Integrable
      (ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M w h) πP := by
    rw [hK_fun]
    exact (integrable_map_measure hK_meas.aestronglyMeasurable hsplit_law.aemeasurable).mp
      (hsplit_law.map_eq.symm ▸ hK_int)
  refine ⟨hint_P, ?_⟩
  rw [hK_fun]
  refine (hsplit_law.integral_comp hK_meas.aestronglyMeasurable).trans ?_
  dsimp only [πXM, πY] at hK_int ⊢
  rw [integral_prod K hK_int]
  have hinner_real : ∀ x : ℝ, 0 < w x → (∫ y : ℝ × ℝ, g x y ∂μY) = 1 := fun x hxpos ↦ by
    let A : Set (ℝ × ℝ) := {y : ℝ × ℝ | y.2 < x ∧ x < y.1}
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt measurable_const measurable_fst)
    have hGx : (fun y : ℝ × ℝ ↦ g x y) = fun y ↦ (w x)⁻¹ * A.indicator (1 : ℝ × ℝ → ℝ) y := by
      ext y; by_cases hy : y.2 < x ∧ x < y.1 <;> simp [g, g₂, S₂, A, hy]
    rw [hGx, integral_const_mul, integral_indicator_one hA]
    have hμYA : μY.real A = w x :=
      measureReal_def _ _ ▸ Measure.map_apply hCL hA ▸ rfl
    rw [hμYA, inv_mul_cancel₀ hxpos.ne']
  have houter_real : ∀ᵐ u ∂πXM,
      (∫ y : Fin (r + 1) → ℝ × ℝ, K (u, y) ∂(Measure.pi fun _ : Fin (r + 1) ↦ μY)) = h u := by
    filter_upwards [hw_pos_πXM] with u hxpos
    have hpt : (fun y : Fin (r + 1) → ℝ × ℝ ↦ K (u, y)) =
        fun y ↦ h u * ∏ i : Fin (r + 1), g (u i).1 (y i) := rfl
    rw [hpt, integral_const_mul, integral_pi_prod_eq_prod_marked μY (fun i v ↦ g (u i).1 v) fun i ↦
      ⟨(hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, by
        rw [HasFiniteIntegral, hinner_enorm (u i).1 (hxpos i)]; exact ENNReal.one_lt_top⟩,
      Finset.prod_eq_one fun i _ ↦ hinner_real (u i).1 (hxpos i), mul_one]
  exact integral_congr_ae houter_real

/-- Exact finite-sample unbiasedness of the marked oracle IPCW $U$-statistic for all `n ≥ r + 1`. -/
theorem integral_ltrcMarkedIPCWUStatistic_pi {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {r n : ℕ} (hrn : r + 1 ≤ n) {h : (Fin (r + 1) → ℝ × β) → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))) :
    (∫ z : Fin n → Ω,
        ltrcMarkedIPCWUStatistic L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M
          (fun _ ↦ ltrcWeightFun L C P) h z
        ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ u : Fin (r + 1) → ℝ × β, h u
        ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))) := by
  obtain ⟨hker_int, hker_eq⟩ :=
    integrable_and_integral_ltrcMarkedIPCWKernel_pi hX hM hCL hIndep hw_pos hh_meas hh_int
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  change (∫ z : Fin n → Ω,
      orderedUStatistic
        (ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω)) (fun ω ↦ decide (X ω < C ω)) M
          (ltrcWeightFun L C P) h) z
      ∂(Measure.pi fun _ : Fin n ↦ P)) = _
  rw [integral_orderedUStatistic_pi hne P hker_int, hker_eq]

end MeasurabilityAndPopulation

/-! ### 3. Product-Weight Perturbation Bounds and IPCW $U$-Statistic Consistency -/

section ConsistencyAndPerturbations

private lemma fin_prod_le_prod :
    ∀ (m : ℕ) (f g : Fin m → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
      ∏ i, f i ≤ ∏ i, g i
  | 0, _, _, _, _ => by simp
  | k + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0)
      (fin_prod_le_prod k (fun i ↦ f i.succ) (fun i ↦ g i.succ)
        (fun i ↦ hf i.succ) (fun i ↦ hfg i.succ))
      (Finset.prod_nonneg fun i _ ↦ hf i.succ) ((hf 0).trans (hfg 0))

private lemma abs_prod_sub_prod_aux :
    ∀ (m : ℕ) (a b : Fin m → ℝ) (Ca ε : ℝ), 0 ≤ Ca → 0 ≤ ε →
      (∀ i, |a i| ≤ Ca) → (∀ i, |b i - a i| ≤ ε) →
      |∏ i, b i - ∏ i, a i| ≤ (m : ℝ) * (Ca + ε) ^ (m - 1) * ε
  | 0, _, _, _, _, _, _, _, _ => by simp
  | m + 1, a, b, Ca, ε, hCa, hε, ha, hab => by
    have ih := abs_prod_sub_prod_aux m (fun j ↦ a j.succ) (fun j ↦ b j.succ)
      Ca ε hCa hε (fun j ↦ ha j.succ) (fun j ↦ hab j.succ)
    have hsplit : ∏ i : Fin (m + 1), b i - ∏ i : Fin (m + 1), a i =
        b 0 * (∏ j : Fin m, b j.succ - ∏ j : Fin m, a j.succ) +
          (b 0 - a 0) * ∏ j : Fin m, a j.succ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; ring
    have hb0 : |b 0| ≤ Ca + ε :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (ha 0)).1, (abs_le.mp (hab 0)).1],
        by linarith [(abs_le.mp (ha 0)).2, (abs_le.mp (hab 0)).2]⟩
    have hprod_a : |∏ j : Fin m, a j.succ| ≤ Ca ^ m := by
      rw [Finset.abs_prod]
      have hle : (∏ j : Fin m, |a j.succ|) ≤ ∏ _ : Fin m, Ca :=
        fin_prod_le_prod m (fun j ↦ |a j.succ|) (fun _ ↦ Ca)
          (fun _ ↦ abs_nonneg _) (fun j ↦ ha j.succ)
      simpa using hle
    have hCa_le : Ca ^ m ≤ (Ca + ε) ^ m :=
      pow_le_pow_left₀ hCa (le_add_of_nonneg_right hε) m
    rcases m with _ | k
    · simpa using hab 0
    · rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |b 0| * |∏ j : Fin (k + 1), b j.succ - ∏ j : Fin (k + 1), a j.succ| ≤
          ((k + 1 : ℕ) : ℝ) * (Ca + ε) ^ (k + 1) * ε := by
        calc |b 0| * |∏ j : Fin (k + 1), b j.succ - ∏ j : Fin (k + 1), a j.succ|
            ≤ (Ca + ε) * (((k + 1 : ℕ) : ℝ) * (Ca + ε) ^ k * ε) :=
              mul_le_mul hb0 ih (abs_nonneg _) (add_nonneg hCa hε)
          _ = ((k + 1 : ℕ) : ℝ) * (Ca + ε) ^ (k + 1) * ε := by rw [pow_succ]; ring
      have h2 : |b 0 - a 0| * |∏ j : Fin (k + 1), a j.succ| ≤
          1 * (Ca + ε) ^ (k + 1) * ε := by
        calc |b 0 - a 0| * |∏ j : Fin (k + 1), a j.succ|
            ≤ ε * (Ca + ε) ^ (k + 1) :=
              mul_le_mul (hab 0) (hprod_a.trans hCa_le) (abs_nonneg _) hε
          _ = 1 * (Ca + ε) ^ (k + 1) * ε := by ring
      refine (add_le_add h1 h2).trans_eq ?_
      simp only [Nat.add_sub_cancel]; push_cast; ring

/-- Quantitative product difference bound on `Fin (r + 1)`. -/
theorem abs_prod_sub_prod_le {r : ℕ} (a b : Fin (r + 1) → ℝ) {Ca ε : ℝ}
    (hCa : 0 ≤ Ca) (hε : 0 ≤ ε) (ha : ∀ i, |a i| ≤ Ca) (hab : ∀ i, |b i - a i| ≤ ε) :
    |∏ i, b i - ∏ i, a i| ≤ (r + 1 : ℝ) * (Ca + ε) ^ r * ε := by
  simpa using abs_prod_sub_prod_aux (r + 1) a b Ca ε hCa hε ha hab

/-- Quantitative first-order Taylor product error bound on `Fin (r + 1)`. -/
theorem abs_prod_sub_prod_sub_sum_le :
    ∀ (r : ℕ) (a b : Fin (r + 1) → ℝ) (Ca ε : ℝ), 1 ≤ Ca → 0 ≤ ε →
      (∀ i, |a i| ≤ Ca) → (∀ i, |b i - a i| ≤ ε) →
      |∏ i, b i - ∏ i, a i -
          ∑ j : Fin (r + 1), (∏ i : Fin r, a (j.succAbove i)) * (b j - a j)| ≤
        (r + 1 : ℝ) ^ 2 * (Ca + ε) ^ r * ε ^ 2
  | 0, a, b, Ca, ε, _, hε, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.cast_zero, zero_add,
      one_pow]
    have h0 : (∏ i : Fin 1, b i - ∏ i : Fin 1, a i - ∑ j : Fin 1, (b j - a j)) = 0 := by
      simp
    rw [h0, abs_zero]
    positivity
  | k + 1, a, b, Ca, ε, hCa, hε, ha, hab => by
    have ih := abs_prod_sub_prod_sub_sum_le k (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      Ca ε hCa hε (fun i ↦ ha i.succ) (fun i ↦ hab i.succ)
    have hsum :
        (∑ j : Fin (k + 2), (∏ i : Fin (k + 1), a (j.succAbove i)) * (b j - a j)) =
        (∏ i : Fin (k + 1), a i.succ) * (b 0 - a 0) +
          a 0 * ∑ j' : Fin (k + 1),
            (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ) := by
      rw [Fin.sum_univ_succ]
      have hp0 : (∏ i : Fin (k + 1), a ((0 : Fin (k + 1 + 1)).succAbove i)) =
          ∏ i : Fin (k + 1), a i.succ :=
        Finset.prod_congr rfl fun i _ ↦ by simp [Fin.succAbove]
      rw [hp0]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hprod_succ : (∏ i : Fin (k + 1), a (j'.succ.succAbove i)) =
          a 0 * ∏ i : Fin k, a (j'.succAbove i).succ := by
        rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ congrArg a ?_
        dsimp only [Fin.succAbove]
        ext
        simp only [apply_ite Fin.val, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      rw [hprod_succ]; ring
    have hsplit :
        (∏ i : Fin (k + 2), b i - ∏ i : Fin (k + 2), a i -
          ∑ j : Fin (k + 2), (∏ i : Fin (k + 1), a (j.succAbove i)) * (b j - a j)) =
        b 0 * (∏ i : Fin (k + 1), b i.succ - ∏ i : Fin (k + 1), a i.succ -
          ∑ j' : Fin (k + 1),
            (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ)) +
        (b 0 - a 0) * ∑ j' : Fin (k + 1),
          (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ) := by
      have hpB : ∏ i : Fin (k + 2), b i = b 0 * ∏ i : Fin (k + 1), b i.succ := Fin.prod_univ_succ b
      have hpA : ∏ i : Fin (k + 2), a i = a 0 * ∏ i : Fin (k + 1), a i.succ := Fin.prod_univ_succ a
      rw [hpB, hpA, hsum]; ring
    have hb0 : |b 0| ≤ Ca + ε :=
      abs_le.mpr ⟨by linarith [(abs_le.mp (ha 0)).1, (abs_le.mp (hab 0)).1],
        by linarith [(abs_le.mp (ha 0)).2, (abs_le.mp (hab 0)).2]⟩
    have hterm_le : ∀ j' : Fin (k + 1),
        |(∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ)| ≤
          (Ca + ε) ^ (k + 1) * ε := fun j' ↦ by
      rw [abs_mul, Finset.abs_prod]
      have hp1 : (∏ i : Fin k, |a (j'.succAbove i).succ|) ≤ Ca ^ k := by
        have hle : (∏ i : Fin k, |a (j'.succAbove i).succ|) ≤ ∏ _ : Fin k, Ca :=
          fin_prod_le_prod k (fun i ↦ |a (j'.succAbove i).succ|) (fun _ ↦ Ca)
            (fun _ ↦ abs_nonneg _) (fun i ↦ ha (j'.succAbove i).succ)
        simpa using hle
      have hp2 : Ca ^ k ≤ (Ca + ε) ^ (k + 1) := by
        calc Ca ^ k ≤ Ca ^ (k + 1) := pow_le_pow_right₀ hCa (Nat.le_succ k)
          _ ≤ (Ca + ε) ^ (k + 1) :=
            pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hε) (k + 1)
      exact mul_le_mul (hp1.trans hp2) (hab j'.succ) (abs_nonneg _) (by positivity)
    have hsum_le :
        |∑ j' : Fin (k + 1), (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ)| ≤
          (k + 1 : ℝ) * (Ca + ε) ^ (k + 1) * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j' _ ↦ hterm_le j').trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hA : |b 0| * |∏ i : Fin (k + 1), b i.succ - ∏ i : Fin (k + 1), a i.succ -
        ∑ j' : Fin (k + 1),
          (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ)| ≤
        (k + 1 : ℝ) ^ 2 * (Ca + ε) ^ (k + 1) * ε ^ 2 := by
      calc _ ≤ (Ca + ε) * ((k + 1 : ℝ) ^ 2 * (Ca + ε) ^ k * ε ^ 2) :=
            mul_le_mul hb0 ih (abs_nonneg _) (by positivity)
        _ = (k + 1 : ℝ) ^ 2 * (Ca + ε) ^ (k + 1) * ε ^ 2 := by rw [pow_succ]; ring
    have hB : |b 0 - a 0| * |∑ j' : Fin (k + 1),
        (∏ i : Fin k, a (j'.succAbove i).succ) * (b j'.succ - a j'.succ)| ≤
        (k + 1 : ℝ) * (Ca + ε) ^ (k + 1) * ε ^ 2 := by
      calc _ ≤ ε * ((k + 1 : ℝ) * (Ca + ε) ^ (k + 1) * ε) :=
            mul_le_mul (hab 0) hsum_le (abs_nonneg _) hε
        _ = (k + 1 : ℝ) * (Ca + ε) ^ (k + 1) * ε ^ 2 := by ring
    refine (add_le_add hA hB).trans ?_
    have hcoeff : (k + 1 : ℝ) ^ 2 + (k + 1 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (Ca + ε) ^ (k + 1) * ε ^ 2 := by positivity
    calc (k + 1 : ℝ) ^ 2 * (Ca + ε) ^ (k + 1) * ε ^ 2 +
          (k + 1 : ℝ) * (Ca + ε) ^ (k + 1) * ε ^ 2
        = ((k + 1 : ℝ) ^ 2 + (k + 1 : ℝ)) * ((Ca + ε) ^ (k + 1) * ε ^ 2) := by ring
      _ ≤ (k + 2 : ℝ) ^ 2 * ((Ca + ε) ^ (k + 1) * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = ((k + 1 : ℕ) + 1 : ℝ) ^ 2 * (Ca + ε) ^ (k + 1) * ε ^ 2 := by push_cast; ring

/-- Pointwise bound on `|ltrcMarkedIPCWKernel|` in terms of the unit-weight absolute kernel. -/
theorem abs_ltrcMarkedIPCWKernel_le {Ω β : Type*} {r : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W : ℝ → ℝ}
    {a τ cW : ℝ} (hcW : 0 < cW)
    (hsupp : ∀ ω, δ ω = true → L ω < T ω → T ω ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) :
    |ltrcMarkedIPCWKernel L T δ M W h z| ≤
      ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) z * (cW⁻¹) ^ (r + 1) := by
  simp only [ltrcMarkedIPCWKernel_def, inv_one]
  by_cases hall : ∀ i : Fin (r + 1), δ (z i) = true ∧ L (z i) < T (z i)
  · have hprod1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
    rw [hprod1, mul_one, abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : (∏ i : Fin (r + 1),
        |if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0|) ≤
        ∏ _ : Fin (r + 1), cW⁻¹ := by
      refine fin_prod_le_prod (r + 1) _ _ (fun _ ↦ abs_nonneg _) fun i ↦ ?_
      rw [ite_eq_left (hall i)]
      have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ (hsupp _ (hall i).1 (hall i).2))
      rw [abs_of_nonneg (inv_nonneg.mpr hWpos.le)]
      exact inv_anti₀ hcW (hw_lb _ (hsupp _ (hall i).1 (hall i).2))
    simpa using hle
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnot : ¬ (δ (z i₀) = true ∧ L (z i₀) < T (z i₀)) := fun h ↦ absurd h.2 (hi₀ h.1).not_gt
    have hz1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    have hz2 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    rw [hz1, hz2, mul_zero, abs_zero, mul_zero, zero_mul]

/-- Square-integrability of `ltrcMarkedIPCWKernel` under `P^{⊗ (r + 1)}` whenever
`h ∈ L^2((P.map (X, M))^{⊗ (r + 1)})` and `W ≥ cW > 0` on the active observation window. -/
theorem memLp_two_ltrcMarkedIPCWKernel {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW : ℝ} (hcW : 0 < cW)
    (hsupp : ∀ ω, X ω < C ω → L ω < min (X ω) (C ω) → min (X ω) (C ω) ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ} (hh_meas : Measurable h)
    (hh_mem2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))) :
    MemLp (ltrcMarkedIPCWKernel L (fun ω ↦ min (X ω) (C ω))
      (fun ω ↦ decide (X ω < C ω)) M (ltrcWeightFun L C P) h) 2
      (Measure.pi fun _ : Fin (r + 1) ↦ P) := by
  let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
  let W : ℝ → ℝ := ltrcWeightFun L C P
  obtain ⟨hint1, _⟩ := integrable_and_integral_ltrcMarkedIPCWKernel_pi
    hX hM hCL hIndep hw_pos hh_meas (hh_mem2.integrable one_le_two)
  obtain ⟨hint_sq, _⟩ := integrable_and_integral_ltrcMarkedIPCWKernel_pi
    hX hM hCL hIndep hw_pos (hh_meas.pow_const 2) hh_mem2.integrable_sq
  refine (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr ?_
  refine (hint_sq.const_mul ((cW⁻¹) ^ (r + 1))).mono'
    (hint1.aestronglyMeasurable.pow 2) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [ltrcMarkedIPCWKernel_def, decide_eq_true_eq]
  by_cases hall : ∀ i : Fin (r + 1), X (z i) < C (z i) ∧ L (z i) < T (z i)
  · have hprod_sq :
        (h (fun i ↦ (T (z i), M (z i))) *
          ∏ i : Fin (r + 1),
            if X (z i) < C (z i) ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) ^ 2 =
        h (fun i ↦ (T (z i), M (z i))) ^ 2 *
          ∏ i : Fin (r + 1), (W (T (z i)))⁻¹ ^ 2 := by
      rw [mul_pow, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by rw [ite_eq_left (hall i)]
    have hprod_le : (∏ i : Fin (r + 1), (W (T (z i)))⁻¹ ^ 2) ≤
        (cW⁻¹) ^ (r + 1) * ∏ i : Fin (r + 1), (W (T (z i)))⁻¹ := by
      have hconst : (cW⁻¹) ^ (r + 1) = ∏ _ : Fin (r + 1), cW⁻¹ := by simp
      rw [hconst, ← Finset.prod_mul_distrib]
      refine fin_prod_le_prod (r + 1) _ _ (fun _ ↦ sq_nonneg _) fun i ↦ ?_
      have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ (hsupp _ (hall i).1 (hall i).2))
      have hWinv : (W (T (z i)))⁻¹ ≤ cW⁻¹ := inv_anti₀ hcW (hw_lb _ (hsupp _ (hall i).1 (hall i).2))
      rw [sq, mul_comm]
      exact mul_le_mul_of_nonneg_right hWinv (inv_nonneg.mpr hWpos.le)
    have hpos_prod :
        (∏ i : Fin (r + 1), if X (z i) < C (z i) ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) =
        ∏ i : Fin (r + 1), (W (T (z i)))⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    rw [hprod_sq, hpos_prod]
    calc h (fun i ↦ (T (z i), M (z i))) ^ 2 * ∏ i : Fin (r + 1), (W (T (z i)))⁻¹ ^ 2
        ≤ h (fun i ↦ (T (z i), M (z i))) ^ 2 *
            ((cW⁻¹) ^ (r + 1) * ∏ i : Fin (r + 1), (W (T (z i)))⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      _ = (cW⁻¹) ^ (r + 1) *
            (h (fun i ↦ (T (z i), M (z i))) ^ 2 * ∏ i : Fin (r + 1), (W (T (z i)))⁻¹) := by ring
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnot1 : ¬ (X (z i₀) < C (z i₀) ∧ L (z i₀) < T (z i₀)) :=
      fun h ↦ absurd h.2 (hi₀ h.1).not_gt
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot1)]
    simp

/-- Pointwise perturbation bound on `ltrcMarkedIPCWKernel` under uniform weight approximation
`|What x - W x| ≤ ε_W ≤ cW / 2` on `[a, τ]`. -/
theorem abs_ltrcMarkedIPCWKernel_sub_le {Ω β : Type*} {r : ℕ}
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W What : ℝ → ℝ}
    {a τ cW ε_W : ℝ} (hcW : 0 < cW) (hε0 : 0 ≤ ε_W) (hε_half : ε_W ≤ cW / 2)
    (hsupp : ∀ ω, δ ω = true → L ω < T ω → T ω ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (hWhat_err : ∀ x ∈ Set.Icc a τ, |What x - W x| ≤ ε_W)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin (r + 1) → Ω) :
    |ltrcMarkedIPCWKernel L T δ M What h z - ltrcMarkedIPCWKernel L T δ M W h z| ≤
      ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) z *
        ((r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)) := by
  simp only [ltrcMarkedIPCWKernel_def, inv_one]
  by_cases hall : ∀ i : Fin (r + 1), δ (z i) = true ∧ L (z i) < T (z i)
  · have hprod1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
    rw [hprod1, mul_one, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    let a' : Fin (r + 1) → ℝ := fun i ↦ (W (T (z i)))⁻¹
    let b' : Fin (r + 1) → ℝ := fun i ↦ (What (T (z i)))⁻¹
    have hpa : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) = ∏ i, a' i :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    have hpb : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (What (T (z i)))⁻¹ else 0) = ∏ i, b' i :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    rw [hpa, hpb]
    refine abs_prod_sub_prod_le a' b' (inv_nonneg.mpr hcW.le) (by positivity)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have hmem := hsupp _ (hall i).1 (hall i).2
      have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ hmem)
      rw [abs_of_nonneg (inv_nonneg.mpr hWpos.le)]
      exact inv_anti₀ hcW (hw_lb _ hmem)
    · have hmem := hsupp _ (hall i).1 (hall i).2
      have hWpos : 0 < W (T (z i)) := hcW.trans_le (hw_lb _ hmem)
      have hWhat_lb : cW / 2 ≤ What (T (z i)) := by
        linarith [hw_lb _ hmem, (abs_le.mp (hWhat_err _ hmem)).1]
      have hWhat_pos : 0 < What (T (z i)) := (half_pos hcW).trans_le hWhat_lb
      have hinv_eq : (What (T (z i)))⁻¹ - (W (T (z i)))⁻¹ =
          -(What (T (z i)) - W (T (z i))) / (What (T (z i)) * W (T (z i))) := by
        rw [inv_sub_inv hWhat_pos.ne' hWpos.ne']; ring
      dsimp only [a', b']
      rw [hinv_eq, abs_div, abs_neg, abs_of_pos (mul_pos hWhat_pos hWpos)]
      have hden : cW ^ 2 / 2 ≤ What (T (z i)) * W (T (z i)) := by
        calc cW ^ 2 / 2 = (cW / 2) * cW := by ring
          _ ≤ What (T (z i)) * W (T (z i)) :=
            mul_le_mul hWhat_lb (hw_lb _ hmem) hcW.le hWhat_pos.le
      calc |What (T (z i)) - W (T (z i))| / (What (T (z i)) * W (T (z i)))
          ≤ ε_W / (cW ^ 2 / 2) :=
            div_le_div₀ hε0 (hWhat_err _ hmem) (by positivity) hden
        _ = 2 * cW⁻¹ ^ 2 * ε_W := by field_simp [hcW.ne']
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hnot : ¬ (δ (z i₀) = true ∧ L (z i₀) < T (z i₀)) := fun h ↦ absurd h.2 (hi₀ h.1).not_gt
    have hz1 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (What (T (z i)))⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    have hz2 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (W (T (z i)))⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    have hz3 : (∏ i : Fin (r + 1),
        if δ (z i) = true ∧ L (z i) < T (z i) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
    rw [hz1, hz2, hz3]
    simp

/-- Deterministic uniform perturbation bound for `ltrcMarkedIPCWUStatistic`. -/
theorem abs_ltrcMarkedIPCWUStatistic_sub_le {Ω β : Type*} {r n : ℕ} (hrn : r + 1 ≤ n)
    {L T : Ω → ℝ} {δ : Ω → Bool} {M : Ω → β} {W : ℝ → ℝ} {What : (Fin n → Ω) → ℝ → ℝ}
    {a τ cW ε_W : ℝ} (hcW : 0 < cW) (hε0 : 0 ≤ ε_W) (hε_half : ε_W ≤ cW / 2)
    (hsupp : ∀ ω, δ ω = true → L ω < T ω → T ω ∈ Set.Icc a τ)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ W x)
    (h : (Fin (r + 1) → ℝ × β) → ℝ) (z : Fin n → Ω)
    (hWhat_err : ∀ x ∈ Set.Icc a τ, |What z x - W x| ≤ ε_W) :
    |ltrcMarkedIPCWUStatistic L T δ M What h z -
        orderedUStatistic (ltrcMarkedIPCWKernel L T δ M W h) z| ≤
      orderedUStatistic (ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|)) z *
        ((r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)) := by
  have hne : Nonempty (Fin (r + 1) ↪ Fin n) := ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
  let N : ℝ := (Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  rw [ltrcMarkedIPCWUStatistic_def, orderedUStatistic_def, orderedUStatistic_def,
    orderedUStatistic_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  let Cfac : ℝ := (r + 1 : ℝ) * (cW⁻¹ + 2 * cW⁻¹ ^ 2 * ε_W) ^ r * (2 * cW⁻¹ ^ 2 * ε_W)
  calc N⁻¹ * |∑ e : Fin (r + 1) ↪ Fin n,
        (ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
          ltrcMarkedIPCWKernel L T δ M W h (z ∘ e))|
      ≤ N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          |ltrcMarkedIPCWKernel L T δ M (What z) h (z ∘ e) -
            ltrcMarkedIPCWKernel L T δ M W h (z ∘ e)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) (z ∘ e) * Cfac :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
          abs_ltrcMarkedIPCWKernel_sub_le hcW hε0 hε_half hsupp hw_lb hWhat_err h (z ∘ e))
          (inv_nonneg.mpr hNpos.le)
    _ = (N⁻¹ * ∑ e : Fin (r + 1) ↪ Fin n,
          ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) (z ∘ e)) * Cfac := by
        rw [← Finset.sum_mul]; ring


end ConsistencyAndPerturbations

end ProbabilityTheory
