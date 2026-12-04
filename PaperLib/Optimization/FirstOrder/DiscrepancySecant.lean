/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Spectral Discrepancy Secant Method for Tikhonov Penalty Selection

Given a finite nonnegative measure `μ` on a measurable space `Ω` and a nonnegative spectral weight
`q : Ω → ℝ≥0` (for example the multiplier spectrum of `(L* L)⁻¹ (A* A)` in weighted Tikhonov
regularization `min_w ‖L w - d‖² + β ‖A w‖²`), this module formalizes the spectral reduced objective
`Optimization.spectralReducedObj`, normalized data misfit `Optimization.spectralMisfit`, dispersion
penalty `Optimization.spectralPenalty`, and the Fu–Symes rational secant iteration
`Optimization.discrepancySecantStep` and `Optimization.discrepancySecantSeq`:

$$\beta_{k+1} = \beta_k + \frac{e_+ - e(\beta_k)}{2\,g(\beta_k)}, \qquad
e(\beta) = \int_\Omega \left(\frac{\beta q(x)}{1 + \beta q(x)}\right)^2 d\mu(x), \quad
g(\beta) = \int_\Omega \frac{q(x)}{(1 + \beta q(x))^2}\,d\mu(x).$$

Because the pointwise increment of $(\beta q / (1 + \beta q))^2$ over $[\beta, \beta + \Delta]$ is
strictly bounded above by $2\Delta q / (1 + \beta q)^2$ whenever $q > 0$, each secant update from
$e(\beta_k) < e_+$ preserves the strict upper bound $e(\beta_{k+1}) < e_+$. The sequence
$(\beta_k)$ is strictly increasing and satisfies the sharp convergence dichotomy
$e(\beta_k) \to \min(e_+, \mu(\{q > 0\}))$ as $k \to \infty$: whenever
$e_- < e_+ < \mu(\{q > 0\})$, $(\beta_k)$ converges to the unique $\beta_* > \beta_0$ solving
$e(\beta_*) = e_+$ and enters $(e_-, e_+)$ in finitely many iterations; whereas when
$\mu(\{q > 0\}) \le e_-$, no parameter $\beta \ge 0$ attains $e(\beta) \in (e_-, e_+)$.

## Main declarations

* `Optimization.spectralMisfit`, `Optimization.spectralPenalty`,
  `Optimization.spectralReducedObj`, `Optimization.discrepancySecantStep`,
  `Optimization.discrepancySecantSeq`: spectral Tikhonov functionals and discrepancy secant
  iteration.
* `Optimization.spectralMisfit_add_mul_spectralPenalty`: envelope identity
  `spectralMisfit μ q β + β * spectralPenalty μ q β = spectralReducedObj μ q β`.
* `Optimization.strictMonoOn_spectralMisfit`, `Optimization.strictAntiOn_spectralPenalty`,
  `Optimization.continuousOn_spectralMisfit`, `Optimization.continuousOn_spectralPenalty`,
  `Optimization.hasDerivAt_spectralReducedObj`, `Optimization.hasDerivAt_spectralMisfit`:
  monotonicity, continuity, differentiability, and the envelope derivative identity
  `d/dβ (spectralReducedObj) = spectralPenalty`.
* `Optimization.tendsto_spectralMisfit_atTop`, `Optimization.tendsto_spectralPenalty_atTop`:
  asymptotic saturation limits as `β → ∞`.
* `Optimization.spectralMisfit_discrepancySecantStep_lt`: strict upper invariance
  `spectralMisfit μ q (discrepancySecantStep μ q ePlus β) < ePlus`.
* `Optimization.tendsto_spectralMisfit_discrepancySecantSeq`,
  `Optimization.tendsto_discrepancySecantSeq_of_lt`,
  `Optimization.exists_spectralMisfit_discrepancySecantSeq_mem_Ioo`,
  `Optimization.exists_spectralMisfit_discrepancySecantSeq_mem_Ioo_zero`,
  `Optimization.exists_spectralMisfit_discrepancySecantSeq_mem_Ioo_pos`: global convergence
  dichotomy, target limit attainment, and finite-step entry into `(eMinus, ePlus)`.
* `Optimization.not_exists_spectralMisfit_mem_Ioo_of_measure_le`: infeasibility when
  `μ.real {x | 0 < q x} ≤ eMinus`.
* `Optimization.dirac_discrepancySecantSeq_attains`,
  `Optimization.dirac_discrepancySecantSeq_infeasible`: concrete Dirac spectral witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Optimization

section Functionals

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spectral Tikhonov data misfit functional
`∫ x, (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2 ∂μ` for `β ≥ 0` and spectral weights
`q : Ω → ℝ≥0`. -/
@[expose]
def spectralMisfit (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) : ℝ :=
  ∫ x, (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2 ∂μ

/-- Definitional unfolding of `Optimization.spectralMisfit`. -/
theorem spectralMisfit_def (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) :
    spectralMisfit μ q β = ∫ x, (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2 ∂μ := rfl

/-- Spectral Tikhonov dispersion penalty functional
`∫ x, (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2 ∂μ` for `β ≥ 0` and spectral weights `q : Ω → ℝ≥0`
(at `β = 0`, theorems require `q ∈ L¹(μ)` to guard against the totalized zero default). -/
@[expose]
def spectralPenalty (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) : ℝ :=
  ∫ x, (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2 ∂μ

/-- Definitional unfolding of `Optimization.spectralPenalty`. -/
theorem spectralPenalty_def (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) :
    spectralPenalty μ q β = ∫ x, (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2 ∂μ := rfl

/-- Spectral reduced Tikhonov objective functional
`∫ x, β * (q x : ℝ) / (1 + β * (q x : ℝ)) ∂μ` for `β ≥ 0` and spectral weights
`q : Ω → ℝ≥0`. -/
@[expose]
def spectralReducedObj (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) : ℝ :=
  ∫ x, β * (q x : ℝ) / (1 + β * (q x : ℝ)) ∂μ

/-- Definitional unfolding of `Optimization.spectralReducedObj`. -/
theorem spectralReducedObj_def (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) :
    spectralReducedObj μ q β = ∫ x, β * (q x : ℝ) / (1 + β * (q x : ℝ)) ∂μ := rfl

/-- One step `β + (ePlus - spectralMisfit μ q β) / (2 * spectralPenalty μ q β)` of the
spectral discrepancy secant iteration toward upper error target `ePlus`. -/
@[expose]
def discrepancySecantStep (μ : Measure Ω) (q : Ω → ℝ≥0) (ePlus β : ℝ) : ℝ :=
  β + (ePlus - spectralMisfit μ q β) / (2 * spectralPenalty μ q β)

/-- Definitional unfolding of `Optimization.discrepancySecantStep`. -/
theorem discrepancySecantStep_def (μ : Measure Ω) (q : Ω → ℝ≥0) (ePlus β : ℝ) :
    discrepancySecantStep μ q ePlus β =
      β + (ePlus - spectralMisfit μ q β) / (2 * spectralPenalty μ q β) := rfl

/-- The spectral discrepancy secant sequence starting at `β₀` toward upper target `ePlus`. -/
@[expose]
def discrepancySecantSeq (μ : Measure Ω) (q : Ω → ℝ≥0) (ePlus β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => discrepancySecantStep μ q ePlus (discrepancySecantSeq μ q ePlus β₀ k)

@[simp]
theorem spectralMisfit_zero (μ : Measure Ω) (q : Ω → ℝ≥0) :
    spectralMisfit μ q 0 = 0 := by
  simp [spectralMisfit]

@[simp]
theorem spectralMisfit_zero_measure (q : Ω → ℝ≥0) (β : ℝ) :
    spectralMisfit (0 : Measure Ω) q β = 0 := by
  simp [spectralMisfit]

@[simp]
theorem spectralPenalty_zero (μ : Measure Ω) (q : Ω → ℝ≥0) :
    spectralPenalty μ q 0 = ∫ x, (q x : ℝ) ∂μ := by
  simp [spectralPenalty]

@[simp]
theorem spectralPenalty_zero_measure (q : Ω → ℝ≥0) (β : ℝ) :
    spectralPenalty (0 : Measure Ω) q β = 0 := by
  simp [spectralPenalty]

@[simp]
theorem spectralReducedObj_zero (μ : Measure Ω) (q : Ω → ℝ≥0) :
    spectralReducedObj μ q 0 = 0 := by
  simp [spectralReducedObj]

@[simp]
theorem spectralReducedObj_zero_measure (q : Ω → ℝ≥0) (β : ℝ) :
    spectralReducedObj (0 : Measure Ω) q β = 0 := by
  simp [spectralReducedObj]

@[simp]
theorem discrepancySecantSeq_zero (μ : Measure Ω) (q : Ω → ℝ≥0) (ePlus β₀ : ℝ) :
    discrepancySecantSeq μ q ePlus β₀ 0 = β₀ := rfl

@[simp]
theorem discrepancySecantSeq_succ (μ : Measure Ω) (q : Ω → ℝ≥0) (ePlus β₀ : ℝ) (k : ℕ) :
    discrepancySecantSeq μ q ePlus β₀ (k + 1) =
      discrepancySecantStep μ q ePlus (discrepancySecantSeq μ q ePlus β₀ k) := rfl

/-- Nonnegativity of `Optimization.spectralMisfit`. -/
theorem spectralMisfit_nonneg (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) :
    0 ≤ spectralMisfit μ q β :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `Optimization.spectralPenalty`. -/
theorem spectralPenalty_nonneg (μ : Measure Ω) (q : Ω → ℝ≥0) (β : ℝ) :
    0 ≤ spectralPenalty μ q β :=
  integral_nonneg fun x ↦ div_nonneg (NNReal.coe_nonneg (q x)) (sq_nonneg _)

/-- Nonnegativity of `Optimization.spectralReducedObj` for `β ≥ 0`. -/
theorem spectralReducedObj_nonneg (μ : Measure Ω) (q : Ω → ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ spectralReducedObj μ q β := by
  refine integral_nonneg fun x ↦ div_nonneg (mul_nonneg hβ (NNReal.coe_nonneg (q x))) ?_
  linarith [mul_nonneg hβ (NNReal.coe_nonneg (q x))]

end Functionals

section AnalyticProperties

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma one_add_mul_pos {q : ℝ≥0} {β : ℝ} (hβ : 0 ≤ β) :
    0 < 1 + β * (q : ℝ) := by
  linarith [mul_nonneg hβ (NNReal.coe_nonneg q)]

private lemma scalar_ratio_nonneg {q : ℝ≥0} {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ β * (q : ℝ) / (1 + β * (q : ℝ)) :=
  div_nonneg (mul_nonneg hβ (NNReal.coe_nonneg q)) (one_add_mul_pos hβ).le

private lemma scalar_ratio_lt_one {q : ℝ≥0} {β : ℝ} (hβ : 0 ≤ β) :
    β * (q : ℝ) / (1 + β * (q : ℝ)) < 1 :=
  (div_lt_one (one_add_mul_pos hβ)).mpr (lt_one_add _)

private lemma scalar_penalty_le_inv {q : ℝ≥0} {β : ℝ} (hβ : 0 < β) :
    (q : ℝ) / (1 + β * (q : ℝ)) ^ 2 ≤ (4 * β)⁻¹ := by
  have h1 : 0 < 1 + β * (q : ℝ) := one_add_mul_pos hβ.le
  have hsq : 4 * (β * (q : ℝ)) ≤ (1 + β * (q : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (1 - β * (q : ℝ))]
  have hdiv : (q : ℝ) / (1 + β * (q : ℝ)) ^ 2 ≤ 1 / (4 * β) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos (by norm_num) hβ)]
    nlinarith
  simpa only [one_div] using hdiv

private lemma scalar_misfit_deriv_le_inv_sq {q : ℝ≥0} {β : ℝ} (hβ : 0 < β) :
    (2 * β * (q : ℝ) ^ 2) / (1 + β * (q : ℝ)) ^ 3 ≤ 2 * β⁻¹ := by
  have h1 : 0 < 1 + β * (q : ℝ) := one_add_mul_pos hβ.le
  have hq_nn : 0 ≤ (q : ℝ) := NNReal.coe_nonneg q
  have hsq : (β * (q : ℝ)) ^ 2 ≤ (1 + β * (q : ℝ)) ^ 3 := by
    have hpow : 1 ≤ (1 + β * (q : ℝ)) := le_add_of_nonneg_right (mul_nonneg hβ.le hq_nn)
    have h2 : (β * (q : ℝ)) ^ 2 ≤ (1 + β * (q : ℝ)) ^ 2 := by
      gcongr
      linarith
    nlinarith
  have hdiv : (2 * β * (q : ℝ) ^ 2) / (1 + β * (q : ℝ)) ^ 3 ≤ 2 / β := by
    rw [div_le_div_iff₀ (pow_pos h1 3) hβ]
    calc
      2 * β * (q : ℝ) ^ 2 * β = 2 * (β * (q : ℝ)) ^ 2 := by ring
      _ ≤ 2 * (1 + β * (q : ℝ)) ^ 3 := by linarith
  simpa only [div_eq_mul_inv] using hdiv

private lemma scalar_misfit_increment_strict_lt {q : ℝ≥0} (hq : 0 < q)
    {β Δ : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) :
    (((β + Δ) * (q : ℝ) / (1 + (β + Δ) * (q : ℝ))) ^ 2 -
        (β * (q : ℝ) / (1 + β * (q : ℝ))) ^ 2) <
      2 * Δ * ((q : ℝ) / (1 + β * (q : ℝ)) ^ 2) := by
  set B : ℝ := β * (q : ℝ)
  set A : ℝ := (β + Δ) * (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := NNReal.coe_pos.mpr hq
  have hB_nn : 0 ≤ B := mul_nonneg hβ hq_pos.le
  have hBA : B < A := by
    dsimp only [A, B]
    nlinarith
  have h1B : 0 < 1 + B := by linarith
  have h1A : 0 < 1 + A := by linarith
  have hrA_lt : A / (1 + A) < 1 := (div_lt_one h1A).mpr (lt_one_add A)
  have hrB_lt : B / (1 + B) < 1 := (div_lt_one h1B).mpr (lt_one_add B)
  have hdiff_id : A / (1 + A) - B / (1 + B) = (A - B) / ((1 + A) * (1 + B)) := by
    field_simp [h1A.ne', h1B.ne']
    ring
  have hAB_eq : A - B = Δ * (q : ℝ) := by
    dsimp only [A, B]
    ring
  have hsq_diff : (A / (1 + A)) ^ 2 - (B / (1 + B)) ^ 2 =
      (A - B) / ((1 + A) * (1 + B)) * (A / (1 + A) + B / (1 + B)) := by
    calc
      (A / (1 + A)) ^ 2 - (B / (1 + B)) ^ 2
          = (A / (1 + A) - B / (1 + B)) * (A / (1 + A) + B / (1 + B)) := by ring
      _ = (A - B) / ((1 + A) * (1 + B)) * (A / (1 + A) + B / (1 + B)) := by
        rw [hdiff_id]
  have hfac1 : (A - B) / ((1 + A) * (1 + B)) < (A - B) / (1 + B) ^ 2 := by
    rw [show (1 + B) ^ 2 = (1 + B) * (1 + B) by ring]
    exact div_lt_div_of_pos_left (sub_pos.mpr hBA) (mul_pos h1B h1B) (by nlinarith)
  have hfac1_pos : 0 < (A - B) / ((1 + A) * (1 + B)) :=
    div_pos (sub_pos.mpr hBA) (mul_pos h1A h1B)
  have hfac2 : A / (1 + A) + B / (1 + B) < 2 := by linarith
  calc
    (A / (1 + A)) ^ 2 - (B / (1 + B)) ^ 2
        = (A - B) / ((1 + A) * (1 + B)) * (A / (1 + A) + B / (1 + B)) := hsq_diff
    _ < (A - B) / ((1 + A) * (1 + B)) * 2 := mul_lt_mul_of_pos_left hfac2 hfac1_pos
    _ < (A - B) / (1 + B) ^ 2 * 2 := mul_lt_mul_of_pos_right hfac1 zero_lt_two
    _ = 2 * Δ * ((q : ℝ) / (1 + B) ^ 2) := by
      rw [hAB_eq]
      ring

private lemma nullMeasurableSet_pos {μ : Measure Ω} {q : Ω → ℝ≥0}
    (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    NullMeasurableSet {x | 0 < q x} μ := by
  have heq : {x | 0 < q x} = (fun x ↦ (q x : ℝ)) ⁻¹' Ioi 0 := by
    ext x
    simp [NNReal.coe_pos]
  rw [heq]
  exact measurableSet_Ioi.preimage hq.nullMeasurable

private lemma aestronglyMeasurable_misfit {μ : Measure Ω} {q : Ω → ℝ≥0}
    (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (β : ℝ) :
    AEStronglyMeasurable (fun x ↦ (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2) μ :=
  (((hq.const_mul β).div ((hq.const_mul β).const_add 1)).pow_const 2).aestronglyMeasurable

private lemma aestronglyMeasurable_penalty {μ : Measure Ω} {q : Ω → ℝ≥0}
    (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (β : ℝ) :
    AEStronglyMeasurable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ :=
  (hq.div (((hq.const_mul β).const_add 1).pow_const 2)).aestronglyMeasurable

private lemma aestronglyMeasurable_reducedObj {μ : Measure Ω} {q : Ω → ℝ≥0}
    (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (β : ℝ) :
    AEStronglyMeasurable (fun x ↦ β * (q x : ℝ) / (1 + β * (q x : ℝ))) μ :=
  ((hq.const_mul β).div ((hq.const_mul β).const_add 1)).aestronglyMeasurable

/-- Integrability of the spectral misfit integrand for `β ≥ 0` on a finite measure space. -/
theorem integrable_spectralMisfit_integrand {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun x ↦ (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2) μ := by
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_misfit hq β) ?_
  filter_upwards with x
  have hr0 := scalar_ratio_nonneg (q := q x) hβ
  have hr1 := (scalar_ratio_lt_one (q := q x) hβ).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Integrability of the reduced spectral objective integrand for `β ≥ 0` on a finite measure
space. -/
theorem integrable_spectralReducedObj_integrand {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun x ↦ β * (q x : ℝ) / (1 + β * (q x : ℝ))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_reducedObj hq β) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (scalar_ratio_nonneg hβ)]
  exact (scalar_ratio_lt_one hβ).le

/-- Integrability of the spectral penalty integrand for `β > 0` on a finite measure space (no
moment integrability assumption on `q` is needed when `β > 0`). -/
theorem integrable_spectralPenalty_integrand_of_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ := by
  refine (integrable_const ((4 * β)⁻¹ : ℝ)).mono' (aestronglyMeasurable_penalty hq β) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
  exact scalar_penalty_le_inv hβ

/-- Integrability of the spectral penalty integrand at `β' ≥ β` whenever it holds at `β ≥ 0`. -/
theorem integrable_spectralPenalty_integrand_of_le {μ : Measure Ω}
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β β' : ℝ}
    (hβ : 0 ≤ β) (hββ' : β ≤ β')
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ) :
    Integrable (fun x ↦ (q x : ℝ) / (1 + β' * (q x : ℝ)) ^ 2) μ := by
  refine hint.mono' (aestronglyMeasurable_penalty hq β') ?_
  filter_upwards with x
  have hnn : 0 ≤ (q x : ℝ) / (1 + β' * (q x : ℝ)) ^ 2 :=
    div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have h2 : 1 + β * (q x : ℝ) ≤ 1 + β' * (q x : ℝ) := by
    gcongr
  exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) (sq_pos_of_pos (one_add_mul_pos hβ))
    (pow_le_pow_left₀ (one_add_mul_pos hβ).le h2 2)

private lemma integrable_pos_indicator_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    Integrable ({x | 0 < q x}.indicator (fun _ ↦ (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (nullMeasurableSet_pos hq)

private lemma integral_pos_indicator_one {μ : Measure Ω}
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    ∫ x, {x | 0 < q x}.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real {x | 0 < q x} := by
  rw [integral_indicator₀ (nullMeasurableSet_pos hq), setIntegral_const, smul_eq_mul, mul_one]

/-- Envelope decomposition identity:
`spectralMisfit μ q β + β * spectralPenalty μ q β = spectralReducedObj μ q β`. -/
theorem spectralMisfit_add_mul_spectralPenalty {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 ≤ β)
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ) :
    spectralMisfit μ q β + β * spectralPenalty μ q β = spectralReducedObj μ q β := by
  rw [spectralMisfit_def, spectralPenalty_def, spectralReducedObj_def, ← integral_const_mul,
    ← integral_add (integrable_spectralMisfit_integrand hq hβ) (hint.const_mul β)]
  refine integral_congr_ae ?_
  filter_upwards with x
  have h1 : 1 + β * (q x : ℝ) ≠ 0 := (one_add_mul_pos hβ).ne'
  field_simp [h1]
  ring

/-- Upper bound `spectralMisfit μ q β ≤ μ.real {x | 0 < q x}` for `β ≥ 0`. -/
theorem spectralMisfit_le_measure_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 ≤ β) :
    spectralMisfit μ q β ≤ μ.real {x | 0 < q x} := by
  rw [spectralMisfit_def, ← integral_pos_indicator_one hq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_pos_indicator_one hq) (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < q x
  · rw [indicator_of_mem hx]
    have hr0 := scalar_ratio_nonneg (q := q x) hβ
    have hr1 := (scalar_ratio_lt_one (q := q x) hβ).le
    nlinarith
  · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
    simp [hq0]

/-- Strict upper bound `spectralMisfit μ q β < μ.real {x | 0 < q x}` whenever `β ≥ 0` and
`0 < μ {x | 0 < q x}`. -/
theorem spectralMisfit_lt_measure_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 ≤ β)
    (hpos : 0 < μ {x | 0 < q x}) :
    spectralMisfit μ q β < μ.real {x | 0 < q x} := by
  let g : Ω → ℝ := fun x ↦
    {x | 0 < q x}.indicator (fun _ ↦ (1 : ℝ)) x -
      (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : 0 < q x
    · rw [indicator_of_mem hx]
      have hr0 := scalar_ratio_nonneg (q := q x) hβ
      have hr1 := scalar_ratio_lt_one (q := q x) hβ
      nlinarith
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hg_int : Integrable g μ :=
    (integrable_pos_indicator_one hq).sub (integrable_spectralMisfit_integrand hq hβ)
  have hsupp : Function.support g = {x | 0 < q x} := by
    ext x
    simp only [Function.mem_support, g, mem_ofPred_eq]
    by_cases hx : 0 < q x
    · rw [indicator_of_mem hx]
      have hr0 := scalar_ratio_nonneg (q := q x) hβ
      have hr1 := scalar_ratio_lt_one (q := q x) hβ
      have hsub : 0 < 1 - (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2 := by nlinarith
      exact iff_of_true hsub.ne' hx
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hg_pos : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (Pi.le_def.mpr hg_nonneg) hg_int, hsupp]
    exact hpos
  have hdiff : ∫ x, g x ∂μ = μ.real {x | 0 < q x} - spectralMisfit μ q β := by
    dsimp only [g]
    rw [integral_sub (integrable_pos_indicator_one hq)
      (integrable_spectralMisfit_integrand hq hβ),
      integral_pos_indicator_one hq, spectralMisfit_def]
  linarith

/-- Strict positivity of `Optimization.spectralPenalty` when `0 ≤ β`, `0 < μ {x | 0 < q x}`,
and the penalty integrand is integrable at `β`. -/
theorem spectralPenalty_pos {μ : Measure Ω} {q : Ω → ℝ≥0} {β : ℝ} (hβ : 0 ≤ β)
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x}) :
    0 < spectralPenalty μ q β := by
  rw [spectralPenalty_def, integral_pos_iff_support_of_nonneg
    (fun x ↦ div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) hint]
  convert hpos using 2
  ext x
  simp only [Function.mem_support, ne_eq, mem_ofPred_eq]
  constructor
  · intro hne
    by_contra hx
    have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
    simp [hq0] at hne
  · intro hx
    exact (div_pos (NNReal.coe_pos.mpr hx) (sq_pos_of_pos (one_add_mul_pos hβ))).ne'

/-- Strict monotonicity of `Optimization.spectralMisfit` for `0 ≤ β₁ < β₂` when
`0 < μ {x | 0 < q x}`. -/
theorem spectralMisfit_lt_spectralMisfit {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hlt : β₁ < β₂) (hpos : 0 < μ {x | 0 < q x}) :
    spectralMisfit μ q β₁ < spectralMisfit μ q β₂ := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hlt.le
  let g : Ω → ℝ := fun x ↦
    (β₂ * (q x : ℝ) / (1 + β₂ * (q x : ℝ))) ^ 2 -
      (β₁ * (q x : ℝ) / (1 + β₁ * (q x : ℝ))) ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    have hr1 : β₁ * (q x : ℝ) / (1 + β₁ * (q x : ℝ)) ≤
        β₂ * (q x : ℝ) / (1 + β₂ * (q x : ℝ)) := by
      rw [div_le_div_iff₀ (one_add_mul_pos hβ₁) (one_add_mul_pos hβ₂)]
      nlinarith [NNReal.coe_nonneg (q x)]
    nlinarith [scalar_ratio_nonneg (q := q x) hβ₁, scalar_ratio_nonneg (q := q x) hβ₂]
  have hg_int : Integrable g μ :=
    (integrable_spectralMisfit_integrand hq hβ₂).sub
      (integrable_spectralMisfit_integrand hq hβ₁)
  have hsupp : Function.support g = {x | 0 < q x} := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_ofPred_eq, g]
    by_cases hx : 0 < q x
    · have hq_pos : (0 : ℝ) < (q x : ℝ) := NNReal.coe_pos.mpr hx
      have hr_lt : β₁ * (q x : ℝ) / (1 + β₁ * (q x : ℝ)) <
          β₂ * (q x : ℝ) / (1 + β₂ * (q x : ℝ)) := by
        rw [div_lt_div_iff₀ (one_add_mul_pos hβ₁) (one_add_mul_pos hβ₂)]
        nlinarith
      have hsq_lt : (β₁ * (q x : ℝ) / (1 + β₁ * (q x : ℝ))) ^ 2 <
          (β₂ * (q x : ℝ) / (1 + β₂ * (q x : ℝ))) ^ 2 := by
        nlinarith [scalar_ratio_nonneg (q := q x) hβ₁, scalar_ratio_nonneg (q := q x) hβ₂]
      exact iff_of_true (sub_pos.mpr hsq_lt).ne' hx
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hpos_int : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (Pi.le_def.mpr hg_nn) hg_int, hsupp]
    exact hpos
  rw [spectralMisfit_def, spectralMisfit_def]
  have hsub : ∫ x, g x ∂μ =
      ∫ x, (β₂ * (q x : ℝ) / (1 + β₂ * (q x : ℝ))) ^ 2 ∂μ -
        ∫ x, (β₁ * (q x : ℝ) / (1 + β₁ * (q x : ℝ))) ^ 2 ∂μ :=
    integral_sub (integrable_spectralMisfit_integrand hq hβ₂)
      (integrable_spectralMisfit_integrand hq hβ₁)
  linarith

/-- `Optimization.spectralMisfit` is strictly increasing on `[0, ∞)` whenever
`0 < μ {x | 0 < q x}`. -/
theorem strictMonoOn_spectralMisfit {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (hpos : 0 < μ {x | 0 < q x}) :
    StrictMonoOn (spectralMisfit μ q) (Ici 0) :=
  fun _ hβ₁ _ _ hlt ↦ spectralMisfit_lt_spectralMisfit hq hβ₁ hlt hpos

/-- Strict antitoneness of `Optimization.spectralPenalty` for `0 ≤ β₁ < β₂` assuming
integrability at `β₁`. -/
theorem spectralPenalty_lt_spectralPenalty {μ : Measure Ω}
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hlt : β₁ < β₂)
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β₁ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x}) :
    spectralPenalty μ q β₂ < spectralPenalty μ q β₁ := by
  have hint₂ := integrable_spectralPenalty_integrand_of_le hq hβ₁ hlt.le hint
  let g : Ω → ℝ := fun x ↦
    (q x : ℝ) / (1 + β₁ * (q x : ℝ)) ^ 2 - (q x : ℝ) / (1 + β₂ * (q x : ℝ)) ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    have h1 := one_add_mul_pos (q := q x) hβ₁
    have h2 : 1 + β₁ * (q x : ℝ) ≤ 1 + β₂ * (q x : ℝ) := by
      gcongr
    exact sub_nonneg.mpr <| div_le_div_of_nonneg_left (NNReal.coe_nonneg _)
      (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le h2 2)
  have hsupp : Function.support g = {x | 0 < q x} := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_ofPred_eq, g]
    by_cases hx : 0 < q x
    · have hq_pos : (0 : ℝ) < (q x : ℝ) := NNReal.coe_pos.mpr hx
      have h1 := one_add_mul_pos (q := q x) hβ₁
      have h2 : 1 + β₁ * (q x : ℝ) < 1 + β₂ * (q x : ℝ) := by nlinarith
      have hsq : (1 + β₁ * (q x : ℝ)) ^ 2 < (1 + β₂ * (q x : ℝ)) ^ 2 := by nlinarith
      have hlt_q : (q x : ℝ) / (1 + β₂ * (q x : ℝ)) ^ 2 <
          (q x : ℝ) / (1 + β₁ * (q x : ℝ)) ^ 2 :=
        div_lt_div_of_pos_left hq_pos (sq_pos_of_pos h1) hsq
      exact iff_of_true (sub_pos.mpr hlt_q).ne' hx
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hpos_int : 0 < ∫ x, g x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (Pi.le_def.mpr hg_nn) (hint.sub hint₂), hsupp]
    exact hpos
  rw [spectralPenalty_def, spectralPenalty_def]
  have hsub : ∫ x, g x ∂μ =
      ∫ x, (q x : ℝ) / (1 + β₁ * (q x : ℝ)) ^ 2 ∂μ -
        ∫ x, (q x : ℝ) / (1 + β₂ * (q x : ℝ)) ^ 2 ∂μ := integral_sub hint hint₂
  linarith

/-- `Optimization.spectralPenalty` is strictly decreasing on `(0, ∞)` whenever
`0 < μ {x | 0 < q x}`. -/
theorem strictAntiOn_spectralPenalty {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (hpos : 0 < μ {x | 0 < q x}) :
    StrictAntiOn (spectralPenalty μ q) (Ioi 0) :=
  fun _ hβ₁ _ _ hlt ↦ spectralPenalty_lt_spectralPenalty hq (le_of_lt hβ₁) hlt
    (integrable_spectralPenalty_integrand_of_pos hq hβ₁) hpos

/-- Continuity of `Optimization.spectralMisfit` on `[0, ∞)`. -/
theorem continuousOn_spectralMisfit {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    ContinuousOn (spectralMisfit μ q) (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun β _ ↦ aestronglyMeasurable_misfit hq β)
    (fun β hβ ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun x ↦ ?_)
  · have hr0 := scalar_ratio_nonneg (q := q x) hβ
    have hr1 := (scalar_ratio_lt_one (q := q x) hβ).le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  · refine ContinuousOn.pow (ContinuousOn.div (continuous_id.mul continuous_const).continuousOn
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun β hβ ↦
        (one_add_mul_pos hβ).ne') 2

/-- Continuity of `Optimization.spectralPenalty` on `(0, ∞)`. -/
theorem continuousOn_spectralPenalty_Ioi {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    ContinuousOn (spectralPenalty μ q) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨β₀, hβ₀⟩ ↦ ?_
  have hβ₀_pos : 0 < β₀ := hβ₀
  have hmain : ContinuousOn (spectralPenalty μ q) (Ici (β₀ / 2)) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ (2 * β₀)⁻¹)
      (fun β _ ↦ aestronglyMeasurable_penalty hq β)
      (fun β hβ ↦ Eventually.of_forall fun x ↦ ?_)
      (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
      have hpos : 0 < β₀ / 2 := half_pos hβ₀_pos
      have hle := scalar_penalty_le_inv (q := q x) (hpos.trans_le hβ)
      have hinv : (4 * β)⁻¹ ≤ (2 * β₀)⁻¹ := by
        rw [inv_le_inv₀ (mul_pos (by norm_num) (hpos.trans_le hβ)) (mul_pos (by norm_num) hβ₀_pos)]
        linarith [show β₀ / 2 ≤ β from hβ]
      exact hle.trans hinv
    · refine continuousOn_const.div
        ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
        fun β hβ ↦ pow_ne_zero 2 (one_add_mul_pos ((half_pos hβ₀_pos).le.trans hβ)).ne'
  have hmem : β₀ ∈ Ici (β₀ / 2) := by
    change β₀ / 2 ≤ β₀
    linarith
  have hnhds : Ici (β₀ / 2) ∈ 𝓝 β₀ := Ici_mem_nhds (by linarith : β₀ / 2 < β₀)
  exact ((hmain.continuousWithinAt hmem).continuousAt hnhds).comp continuousAt_subtype_val

/-- Continuity of `Optimization.spectralPenalty` on `[0, ∞)` assuming `q ∈ L¹(μ)`. -/
theorem continuousOn_spectralPenalty {μ : Measure Ω} {q : Ω → ℝ≥0}
    (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) (hint : Integrable (fun x ↦ (q x : ℝ)) μ) :
    ContinuousOn (spectralPenalty μ q) (Ici 0) := by
  refine continuousOn_of_dominated (bound := fun x ↦ (q x : ℝ))
    (fun β _ ↦ aestronglyMeasurable_penalty hq β)
    (fun β hβ ↦ Eventually.of_forall fun x ↦ ?_) hint (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
    exact div_le_self (NNReal.coe_nonneg _) (by nlinarith [mul_nonneg hβ (NNReal.coe_nonneg (q x))])
  · refine continuousOn_const.div
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn
      fun β hβ ↦ pow_ne_zero 2 (one_add_mul_pos hβ).ne'

/-- Envelope derivative identity: for `β > 0`,
`HasDerivAt (spectralReducedObj μ q) (spectralPenalty μ q β) β`. -/
theorem hasDerivAt_spectralReducedObj {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (spectralReducedObj μ q) (spectralPenalty μ q β) β := by
  let F : ℝ → Ω → ℝ := fun b x ↦ b * (q x : ℝ) / (1 + b * (q x : ℝ))
  let F' : ℝ → Ω → ℝ := fun b x ↦ (q x : ℝ) / (1 + b * (q x : ℝ)) ^ 2
  have hs : Ioo (β / 2) (3 * β / 2) ∈ 𝓝 β := Ioo_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable (F b) μ :=
    Eventually.of_forall fun b ↦ aestronglyMeasurable_reducedObj hq b
  have hint : Integrable (F β) μ := integrable_spectralReducedObj_integrand hq hβ.le
  have hmeas' : AEStronglyMeasurable (F' β) μ := aestronglyMeasurable_penalty hq β
  have hbound : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (β / 2) (3 * β / 2), ‖F' b x‖ ≤ (2 * β)⁻¹ := by
    filter_upwards with x
    intro b hb
    rw [Real.norm_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
    have hb_pos : 0 < b := lt_trans (half_pos hβ) hb.1
    have hle := scalar_penalty_le_inv (q := q x) hb_pos
    have hinv : (4 * b)⁻¹ ≤ (2 * β)⁻¹ := by
      rw [inv_le_inv₀ (mul_pos (by norm_num) hb_pos) (mul_pos (by norm_num) hβ)]
      linarith [hb.1]
    exact hle.trans hinv
  have hdiff : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (β / 2) (3 * β / 2), HasDerivAt (F · x) (F' b x) b := by
    filter_upwards with x
    intro b hb
    have hb_pos : 0 < b := lt_trans (half_pos hβ) hb.1
    have h1 : 1 + b * (q x : ℝ) ≠ 0 := (one_add_mul_pos hb_pos.le).ne'
    have hd1 := (hasDerivAt_id b).mul_const (q x : ℝ)
    have hd2 := hd1.const_add (1 : ℝ)
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_div hd1 hd2 h1) ?_
    dsimp only [F']
    field_simp [h1]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint hmeas' hbound
    (integrable_const _) hdiff).2

/-- Derivative of `Optimization.spectralMisfit` for `β > 0`. -/
theorem hasDerivAt_spectralMisfit {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (spectralMisfit μ q)
      (∫ x, 2 * β * (q x : ℝ) ^ 2 / (1 + β * (q x : ℝ)) ^ 3 ∂μ) β := by
  let F : ℝ → Ω → ℝ := fun b x ↦ (b * (q x : ℝ) / (1 + b * (q x : ℝ))) ^ 2
  let F' : ℝ → Ω → ℝ := fun b x ↦ 2 * b * (q x : ℝ) ^ 2 / (1 + b * (q x : ℝ)) ^ 3
  have hs : Ioo (β / 2) (3 * β / 2) ∈ 𝓝 β := Ioo_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ᶠ b in 𝓝 β, AEStronglyMeasurable (F b) μ :=
    Eventually.of_forall fun b ↦ aestronglyMeasurable_misfit hq b
  have hint : Integrable (F β) μ := integrable_spectralMisfit_integrand hq hβ.le
  have hmeas' : AEStronglyMeasurable (F' β) μ :=
    (((hq.pow_const 2).const_mul (2 * β)).div
      (((hq.const_mul β).const_add 1).pow_const 3)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (β / 2) (3 * β / 2), ‖F' b x‖ ≤ 4 * β⁻¹ := by
    filter_upwards with x
    intro b hb
    have hb_pos : 0 < b := lt_trans (half_pos hβ) hb.1
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (pow_pos (one_add_mul_pos hb_pos.le) 3).le)]
    have hle := scalar_misfit_deriv_le_inv_sq (q := q x) hb_pos
    have hinv : 2 * b⁻¹ ≤ 4 * β⁻¹ := by
      have hbb : β / 2 < b := hb.1
      have h1 : b⁻¹ < (β / 2)⁻¹ := inv_strictAnti₀ (half_pos hβ) hbb
      rw [inv_div] at h1
      have h2 : (2 : ℝ) * (2 / β) = 4 * β⁻¹ := by ring
      linarith
    exact hle.trans hinv
  have hdiff : ∀ᵐ x ∂μ, ∀ b ∈ Ioo (β / 2) (3 * β / 2), HasDerivAt (F · x) (F' b x) b := by
    filter_upwards with x
    intro b hb
    have hb_pos : 0 < b := lt_trans (half_pos hβ) hb.1
    have h1 : 1 + b * (q x : ℝ) ≠ 0 := (one_add_mul_pos hb_pos.le).ne'
    have hd1 := (hasDerivAt_id b).mul_const (q x : ℝ)
    have hd2 := hd1.const_add (1 : ℝ)
    have hdr := HasDerivAt.fun_div hd1 hd2 h1
    refine HasDerivAt.congr_deriv (HasDerivAt.fun_pow hdr 2) ?_
    simp only [F', id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [h1]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint hmeas' hbound
    (integrable_const _) hdiff).2

/-- Asymptotic limit `spectralMisfit μ q β → μ.real {x | 0 < q x}` as `β → ∞`. -/
theorem tendsto_spectralMisfit_atTop {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    Tendsto (spectralMisfit μ q) atTop (𝓝 (μ.real {x | 0 < q x})) := by
  rw [← integral_pos_indicator_one hq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun β ↦ aestronglyMeasurable_misfit hq β)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun β hβ ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun x ↦ ?_)
  · have hr0 := scalar_ratio_nonneg (q := q x) hβ
    have hr1 := (scalar_ratio_lt_one (q := q x) hβ).le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  · by_cases hx : 0 < q x
    · rw [indicator_of_mem hx]
      have hq_pos : (0 : ℝ) < (q x : ℝ) := NNReal.coe_pos.mpr hx
      have hratio : Tendsto (fun β : ℝ ↦ β * (q x : ℝ) / (1 + β * (q x : ℝ))) atTop (𝓝 1) := by
        have hlim : Tendsto (fun β : ℝ ↦ 1 - (1 + β * (q x : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub <| tendsto_inv_atTop_zero.comp <|
            tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_mul_const hq_pos)
        rw [sub_zero] at hlim
        refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun β hβ ↦ ?_)
        have h1 : 1 + β * (q x : ℝ) ≠ 0 := (one_add_mul_pos hβ.le).ne'
        field_simp [h1]
        ring
      simpa only [one_pow] using hratio.pow 2
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]

/-- Asymptotic limit `spectralPenalty μ q β → 0` as `β → ∞`. -/
theorem tendsto_spectralPenalty_atTop {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) :
    Tendsto (spectralPenalty μ q) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun β ↦ aestronglyMeasurable_penalty hq β)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun β hβ ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))]
    exact (scalar_penalty_le_inv (lt_of_lt_of_le zero_lt_one hβ)).trans (by
      rw [inv_le_one_iff₀]
      right
      linarith)
  · by_cases hx : 0 < q x
    · have hq_pos : (0 : ℝ) < (q x : ℝ) := NNReal.coe_pos.mpr hx
      have hden : Tendsto (fun β : ℝ ↦ (1 + β * (q x : ℝ)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp <|
          tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_mul_const hq_pos)
      have hlim : Tendsto (fun β : ℝ ↦ (q x : ℝ) * ((1 + β * (q x : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_inv_atTop_zero.comp hden).const_mul (q x : ℝ)
      simpa only [div_eq_mul_inv] using hlim
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]

end AnalyticProperties

section DiscrepancyIteration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each step of `Optimization.discrepancySecantStep` strictly increases `β` when
`spectralMisfit μ q β < ePlus` and `0 < spectralPenalty μ q β`. -/
theorem lt_discrepancySecantStep {μ : Measure Ω} {q : Ω → ℝ≥0}
    {ePlus β : ℝ} (hβ : 0 ≤ β)
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt : spectralMisfit μ q β < ePlus) :
    β < discrepancySecantStep μ q ePlus β := by
  rw [discrepancySecantStep_def]
  have hg_pos : 0 < spectralPenalty μ q β := spectralPenalty_pos hβ hint hpos
  have hstep_pos : 0 < (ePlus - spectralMisfit μ q β) / (2 * spectralPenalty μ q β) :=
    div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two hg_pos)
  linarith

/-- **Strict upper invariance**: whenever `spectralMisfit μ q β < ePlus` and
`0 < μ {x | 0 < q x}` (with penalty integrability at `β ≥ 0`), one secant step
`β' = discrepancySecantStep μ q ePlus β` preserves `spectralMisfit μ q β' < ePlus`. -/
theorem spectralMisfit_discrepancySecantStep_lt {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β : ℝ} (hβ : 0 ≤ β)
    (hint : Integrable (fun x ↦ (q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt : spectralMisfit μ q β < ePlus) :
    spectralMisfit μ q (discrepancySecantStep μ q ePlus β) < ePlus := by
  let Δ : ℝ := (ePlus - spectralMisfit μ q β) / (2 * spectralPenalty μ q β)
  have hg_pos : 0 < spectralPenalty μ q β := spectralPenalty_pos hβ hint hpos
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hlt) (mul_pos zero_lt_two hg_pos)
  have hstep_eq : discrepancySecantStep μ q ePlus β = β + Δ := rfl
  let f : Ω → ℝ := fun x ↦
    2 * Δ * ((q x : ℝ) / (1 + β * (q x : ℝ)) ^ 2) -
      (((β + Δ) * (q x : ℝ) / (1 + (β + Δ) * (q x : ℝ))) ^ 2 -
        (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    by_cases hx : 0 < q x
    · exact sub_nonneg.mpr (scalar_misfit_increment_strict_lt hx hβ hΔ_pos).le
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hint_diff : Integrable (fun x ↦
      ((β + Δ) * (q x : ℝ) / (1 + (β + Δ) * (q x : ℝ))) ^ 2 -
        (β * (q x : ℝ) / (1 + β * (q x : ℝ))) ^ 2) μ :=
    (integrable_spectralMisfit_integrand hq (add_nonneg hβ hΔ_pos.le)).sub
      (integrable_spectralMisfit_integrand hq hβ)
  have hf_int : Integrable f μ := (hint.const_mul (2 * Δ)).sub hint_diff
  have hsupp : Function.support f = {x | 0 < q x} := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_ofPred_eq, f]
    by_cases hx : 0 < q x
    · exact iff_of_true (sub_pos.mpr (scalar_misfit_increment_strict_lt hx hβ hΔ_pos)).ne' hx
    · have hq0 : q x = 0 := not_lt.mp hx |> le_zero_iff.mp
      simp [hq0]
  have hf_pos : 0 < ∫ x, f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (Pi.le_def.mpr hf_nn) hf_int, hsupp]
    exact hpos
  have hsub_int : ∫ x, f x ∂μ =
      2 * Δ * spectralPenalty μ q β -
        (spectralMisfit μ q (β + Δ) - spectralMisfit μ q β) := by
    dsimp only [f]
    rw [integral_sub (hint.const_mul (2 * Δ)) hint_diff, integral_const_mul,
      integral_sub (integrable_spectralMisfit_integrand hq (add_nonneg hβ hΔ_pos.le))
        (integrable_spectralMisfit_integrand hq hβ)]
    simp only [spectralPenalty_def, spectralMisfit_def]
  have hcancel : 2 * Δ * spectralPenalty μ q β = ePlus - spectralMisfit μ q β := by
    dsimp only [Δ]
    field_simp [hg_pos.ne']
  rw [hstep_eq]
  linarith

/-- Joint invariant of `Optimization.discrepancySecantSeq`: along every iterate `k`,
`β₀ ≤ seq k`, `spectralMisfit μ q (seq k) < ePlus`, `seq k < seq (k + 1)`, and the penalty
integrand remains integrable. -/
theorem discrepancySecantSeq_lt_succ {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus) :
    ∀ k : ℕ,
      β₀ ≤ discrepancySecantSeq μ q ePlus β₀ k ∧
      spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus ∧
      discrepancySecantSeq μ q ePlus β₀ k < discrepancySecantSeq μ q ePlus β₀ (k + 1) := by
  let S : ℕ → Prop := fun k ↦
    β₀ ≤ discrepancySecantSeq μ q ePlus β₀ k ∧
      spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus
  have hS : ∀ k, S k := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hlt₀⟩
    | succ k ih =>
      rcases ih with ⟨hk_le, hk_lt⟩
      have hk_int := integrable_spectralPenalty_integrand_of_le hq hβ₀ hk_le hint₀
      have hsucc_gt : discrepancySecantSeq μ q ePlus β₀ k <
          discrepancySecantSeq μ q ePlus β₀ (k + 1) := by
        rw [discrepancySecantSeq_succ]
        exact lt_discrepancySecantStep (hβ₀.trans hk_le) hk_int hpos hk_lt
      refine ⟨hk_le.trans hsucc_gt.le, ?_⟩
      rw [discrepancySecantSeq_succ]
      exact spectralMisfit_discrepancySecantStep_lt hq (hβ₀.trans hk_le) hk_int hpos hk_lt
  intro k
  rcases hS k with ⟨hk_le, hk_lt⟩
  have hk_int := integrable_spectralPenalty_integrand_of_le hq hβ₀ hk_le hint₀
  refine ⟨hk_le, hk_lt, ?_⟩
  rw [discrepancySecantSeq_succ]
  exact lt_discrepancySecantStep (hβ₀.trans hk_le) hk_int hpos hk_lt

/-- Strict monotonicity of the iterate sequence `Optimization.discrepancySecantSeq`. -/
theorem strictMono_discrepancySecantSeq {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus) :
    StrictMono (discrepancySecantSeq μ q ePlus β₀) :=
  strictMono_nat_of_lt_succ fun k ↦
    (discrepancySecantSeq_lt_succ hq hβ₀ hint₀ hpos hlt₀ k).2.2

/-- Strict upper bound `spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus` for
every iterate `k : ℕ`. -/
theorem spectralMisfit_discrepancySecantSeq_lt {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus) (k : ℕ) :
    spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus :=
  (discrepancySecantSeq_lt_succ hq hβ₀ hint₀ hpos hlt₀ k).2.1

/-- **Global convergence dichotomy** for `Optimization.discrepancySecantSeq`:
`spectralMisfit μ q (seq k)` converges strictly monotonically to
`min ePlus (μ.real {x | 0 < q x})`. -/
theorem tendsto_spectralMisfit_discrepancySecantSeq {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus) :
    Tendsto (fun k ↦ spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k))
      atTop (𝓝 (min ePlus (μ.real {x | 0 < q x}))) := by
  let seq := discrepancySecantSeq μ q ePlus β₀
  have hinv := discrepancySecantSeq_lt_succ hq hβ₀ hint₀ hpos hlt₀
  have hmono : Monotone seq := (strictMono_discrepancySecantSeq hq hβ₀ hint₀ hpos hlt₀).monotone
  rcases tendsto_atTop_of_monotone hmono with htop | ⟨βStar, hβ_lim⟩
  · have he_lim : Tendsto (fun k ↦ spectralMisfit μ q (seq k)) atTop
        (𝓝 (μ.real {x | 0 < q x})) :=
      (tendsto_spectralMisfit_atTop hq).comp htop
    have hle_ePlus : μ.real {x | 0 < q x} ≤ ePlus :=
      le_of_tendsto he_lim (Eventually.of_forall fun k ↦ (hinv k).2.1.le)
    rw [min_eq_right hle_ePlus]
    exact he_lim
  · have hβ_ge : β₀ ≤ βStar := ge_of_tendsto hβ_lim (Eventually.of_forall fun k ↦ (hinv k).1)
    have hβ_lt : β₀ < βStar :=
      (hinv 0).2.2.trans_le (ge_of_tendsto hβ_lim (eventually_atTop.mpr ⟨1, fun _ hk ↦ hmono hk⟩))
    have hint_lim : Integrable (fun x ↦ (q x : ℝ) / (1 + βStar * (q x : ℝ)) ^ 2) μ :=
      integrable_spectralPenalty_integrand_of_pos hq (hβ₀.trans_lt hβ_lt)
    have hg_lim_pos : 0 < spectralPenalty μ q βStar :=
      spectralPenalty_pos (hβ₀.trans hβ_ge) hint_lim hpos
    have he_lim : Tendsto (fun k ↦ spectralMisfit μ q (seq k)) atTop
        (𝓝 (spectralMisfit μ q βStar)) :=
      ((continuousOn_spectralMisfit hq).continuousWithinAt (hβ₀.trans hβ_ge)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_lim
          (Eventually.of_forall fun k ↦ hβ₀.trans (hinv k).1))
    have hg_cont : ContinuousAt (spectralPenalty μ q) βStar :=
      ((continuousOn_spectralPenalty_Ioi hq).continuousWithinAt
        (hβ₀.trans_lt hβ_lt)).continuousAt (Ioi_mem_nhds (hβ₀.trans_lt hβ_lt))
    have hg_lim : Tendsto (fun k ↦ spectralPenalty μ q (seq k)) atTop
        (𝓝 (spectralPenalty μ q βStar)) := hg_cont.tendsto.comp hβ_lim
    have hstep_lim : Tendsto (fun k ↦ seq (k + 1) - seq k) atTop (𝓝 0) := by
      have hsucc : Tendsto (fun k ↦ seq (k + 1)) atTop (𝓝 βStar) :=
        hβ_lim.comp (tendsto_add_atTop_nat 1)
      simpa only [sub_self] using hsucc.sub hβ_lim
    have hrhs_lim : Tendsto (fun k ↦
        (ePlus - spectralMisfit μ q (seq k)) / (2 * spectralPenalty μ q (seq k))) atTop
        (𝓝 ((ePlus - spectralMisfit μ q βStar) / (2 * spectralPenalty μ q βStar))) :=
      (tendsto_const_nhds.sub he_lim).div (tendsto_const_nhds.mul hg_lim)
        (mul_pos zero_lt_two hg_lim_pos).ne'
    have hcongr : (fun k ↦ seq (k + 1) - seq k) =
        fun k ↦ (ePlus - spectralMisfit μ q (seq k)) / (2 * spectralPenalty μ q (seq k)) :=
      funext fun k ↦ by
        simp only [seq, discrepancySecantSeq_succ, discrepancySecantStep_def]
        ring
    have heq_zero : (ePlus - spectralMisfit μ q βStar) / (2 * spectralPenalty μ q βStar) = 0 :=
      tendsto_nhds_unique hrhs_lim (hcongr ▸ hstep_lim)
    have he_eq : spectralMisfit μ q βStar = ePlus := by
      have hnum : ePlus - spectralMisfit μ q βStar = 0 :=
        (div_eq_zero_iff.mp heq_zero).resolve_right (mul_pos zero_lt_two hg_lim_pos).ne'
      linarith
    have hlt_meas : ePlus < μ.real {x | 0 < q x} := by
      rw [← he_eq]
      exact spectralMisfit_lt_measure_pos hq (hβ₀.trans hβ_ge) hpos
    rw [min_eq_left hlt_meas.le]
    simpa only [he_eq] using he_lim

/-- When `ePlus < μ.real {x | 0 < q x}`, the secant sequence `Optimization.discrepancySecantSeq`
converges to the unique solution `βStar > β₀` of `spectralMisfit μ q βStar = ePlus`, and the
misfit converges to `ePlus`. -/
theorem tendsto_discrepancySecantSeq_of_lt {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus)
    (hePlus_lt : ePlus < μ.real {x | 0 < q x}) :
    ∃ βStar : ℝ, β₀ < βStar ∧ spectralMisfit μ q βStar = ePlus ∧
      Tendsto (discrepancySecantSeq μ q ePlus β₀) atTop (𝓝 βStar) ∧
      Tendsto (fun k ↦ spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k))
        atTop (𝓝 ePlus) := by
  let seq := discrepancySecantSeq μ q ePlus β₀
  have hinv := discrepancySecantSeq_lt_succ hq hβ₀ hint₀ hpos hlt₀
  have hmono : Monotone seq := (strictMono_discrepancySecantSeq hq hβ₀ hint₀ hpos hlt₀).monotone
  rcases tendsto_atTop_of_monotone hmono with htop | ⟨βStar, hβ_lim⟩
  · exfalso
    have hlim : Tendsto (fun k ↦ spectralMisfit μ q (seq k)) atTop
        (𝓝 (μ.real {x | 0 < q x})) :=
      (tendsto_spectralMisfit_atTop hq).comp htop
    have hle : μ.real {x | 0 < q x} ≤ ePlus :=
      le_of_tendsto hlim (Eventually.of_forall fun k ↦ (hinv k).2.1.le)
    linarith
  · have hβ_lt : β₀ < βStar :=
      (hinv 0).2.2.trans_le (ge_of_tendsto hβ_lim (eventually_atTop.mpr ⟨1, fun _ hk ↦ hmono hk⟩))
    have he_lim : Tendsto (fun k ↦ spectralMisfit μ q (seq k)) atTop
        (𝓝 (spectralMisfit μ q βStar)) :=
      ((continuousOn_spectralMisfit hq).continuousWithinAt (hβ₀.trans hβ_lt.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_lim
          (Eventually.of_forall fun k ↦ hβ₀.trans (hinv k).1))
    have hdich := tendsto_spectralMisfit_discrepancySecantSeq hq hβ₀ hint₀ hpos hlt₀
    rw [min_eq_left hePlus_lt.le] at hdich
    exact ⟨βStar, hβ_lt, tendsto_nhds_unique he_lim hdich, hβ_lim, hdich⟩

/-- **Finite-step target-interval entry**: whenever `eMinus < min ePlus (μ.real {x | 0 < q x})`,
the discrepancy secant sequence enters `(eMinus, ePlus)` in finitely many steps while maintaining
`β₀ ≤ seq k`. -/
theorem exists_spectralMisfit_discrepancySecantSeq_mem_Ioo {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {eMinus ePlus β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + β₀ * (q x : ℝ)) ^ 2) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus)
    (heMinus_lt : eMinus < min ePlus (μ.real {x | 0 < q x})) :
    ∃ k : ℕ, β₀ < discrepancySecantSeq μ q ePlus β₀ k ∧
      eMinus < spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) ∧
      spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus := by
  have hlim := tendsto_spectralMisfit_discrepancySecantSeq hq hβ₀ hint₀ hpos hlt₀
  have hev : ∀ᶠ k in atTop, eMinus < spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) :=
    hlim.eventually (Ioi_mem_nhds heMinus_lt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let k := max N 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hinv := discrepancySecantSeq_lt_succ hq hβ₀ hint₀ hpos hlt₀
  have hseq_gt : β₀ < discrepancySecantSeq μ q ePlus β₀ k := by
    have hk_pred : β₀ < discrepancySecantSeq μ q ePlus β₀ (k - 1 + 1) :=
      lt_of_le_of_lt (hinv (k - 1)).1 (hinv (k - 1)).2.2
    simpa [Nat.sub_add_cancel hk_pos] using hk_pred
  exact ⟨k, hseq_gt, hN k (le_max_left N 1), (hinv k).2.1⟩

/-- Specialization of `Optimization.exists_spectralMisfit_discrepancySecantSeq_mem_Ioo` starting at
`β₀ = 0`, assuming `q ∈ L¹(μ)` and `0 < ePlus`. -/
theorem exists_spectralMisfit_discrepancySecantSeq_mem_Ioo_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {eMinus ePlus : ℝ} (hePlus : 0 < ePlus)
    (hint₀ : Integrable (fun x ↦ (q x : ℝ)) μ)
    (hpos : 0 < μ {x | 0 < q x})
    (heMinus_lt : eMinus < min ePlus (μ.real {x | 0 < q x})) :
    ∃ k : ℕ, 0 < discrepancySecantSeq μ q ePlus 0 k ∧
      eMinus < spectralMisfit μ q (discrepancySecantSeq μ q ePlus 0 k) ∧
      spectralMisfit μ q (discrepancySecantSeq μ q ePlus 0 k) < ePlus := by
  have hint : Integrable (fun x ↦ (q x : ℝ) / (1 + 0 * (q x : ℝ)) ^ 2) μ := by
    simpa only [zero_mul, add_zero, one_pow, div_one] using hint₀
  have hlt₀ : spectralMisfit μ q 0 < ePlus := by simpa only [spectralMisfit_zero] using hePlus
  exact exists_spectralMisfit_discrepancySecantSeq_mem_Ioo hq le_rfl hint hpos hlt₀ heMinus_lt

/-- Specialization of `Optimization.exists_spectralMisfit_discrepancySecantSeq_mem_Ioo` starting at
any `β₀ > 0` (requiring no moment integrability hypothesis on `q`). -/
theorem exists_spectralMisfit_discrepancySecantSeq_mem_Ioo_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ)
    {eMinus ePlus β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hpos : 0 < μ {x | 0 < q x})
    (hlt₀ : spectralMisfit μ q β₀ < ePlus)
    (heMinus_lt : eMinus < min ePlus (μ.real {x | 0 < q x})) :
    ∃ k : ℕ, β₀ < discrepancySecantSeq μ q ePlus β₀ k ∧
      eMinus < spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) ∧
      spectralMisfit μ q (discrepancySecantSeq μ q ePlus β₀ k) < ePlus :=
  exists_spectralMisfit_discrepancySecantSeq_mem_Ioo hq hβ₀.le
    (integrable_spectralPenalty_integrand_of_pos hq hβ₀) hpos hlt₀ heMinus_lt

/-- **Infeasibility criterion**: whenever `μ.real {x | 0 < q x} ≤ eMinus`, no penalty parameter
`β ≥ 0` satisfies `eMinus < spectralMisfit μ q β ∧ spectralMisfit μ q β < ePlus`. -/
theorem not_exists_spectralMisfit_mem_Ioo_of_measure_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {q : Ω → ℝ≥0} (hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ) {eMinus ePlus : ℝ}
    (hle : μ.real {x | 0 < q x} ≤ eMinus) :
    ¬ ∃ β : ℝ, 0 ≤ β ∧ eMinus < spectralMisfit μ q β ∧ spectralMisfit μ q β < ePlus := by
  rintro ⟨β, hβ, hgt, _⟩
  have hbound := (spectralMisfit_le_measure_pos hq hβ).trans hle
  linarith

end DiscrepancyIteration

section Witnesses

/-- Concrete Dirac positive witness (`μ = (1 / 2) • δ₁`, `q ≡ 1`, `eMinus = 1 / 8`,
`ePlus = 1 / 4`, `β₀ = 0`): the discrepancy secant iteration starts at `β₀ = 0`, converges to the
exact target root `βStar > 0` with `spectralMisfit μ q βStar = 1 / 4`, and enters `(1 / 8, 1 / 4)`
in finitely many steps. -/
theorem dirac_discrepancySecantSeq_attains :
    let μ : Measure ℝ := ((1 / 2 : ℝ≥0) : ENNReal) • Measure.dirac (1 : ℝ)
    let q : ℝ → ℝ≥0 := fun _ ↦ 1
    (∃ k : ℕ, 0 < discrepancySecantSeq μ q (1 / 4) 0 k ∧
        1 / 8 < spectralMisfit μ q (discrepancySecantSeq μ q (1 / 4) 0 k) ∧
        spectralMisfit μ q (discrepancySecantSeq μ q (1 / 4) 0 k) < 1 / 4) ∧
      (∃ βStar : ℝ, 0 < βStar ∧ spectralMisfit μ q βStar = 1 / 4 ∧
        Tendsto (discrepancySecantSeq μ q (1 / 4) 0) atTop (𝓝 βStar)) := by
  intro μ q
  have hμ_univ : μ Set.univ = ((1 / 2 : ℝ≥0) : ENNReal) := by
    simp [μ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.coe_lt_top⟩
  have hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ := measurable_const.aemeasurable
  have hint : Integrable (fun x ↦ (q x : ℝ)) μ := integrable_const (1 : ℝ)
  have hset : {x : ℝ | 0 < q x} = Set.univ := by
    ext x
    simp [q]
  have hpos : 0 < μ {x | 0 < q x} := by
    rw [hset, hμ_univ]
    norm_num
  have hreal : μ.real {x | 0 < q x} = 1 / 2 := by
    rw [hset, Measure.real, hμ_univ]
    norm_num
  have hmin : (1 / 8 : ℝ) < min (1 / 4) (μ.real {x | 0 < q x}) := by
    rw [hreal]
    norm_num
  have hePlus : (1 / 4 : ℝ) < μ.real {x | 0 < q x} := by
    rw [hreal]
    norm_num
  have h1 := exists_spectralMisfit_discrepancySecantSeq_mem_Ioo_zero hq (by norm_num) hint hpos hmin
  have hhint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + 0 * (q x : ℝ)) ^ 2) μ := by
    simpa only [zero_mul, add_zero, one_pow, div_one] using hint
  obtain ⟨βStar, hβStar_pos, hβStar_eq, hβStar_lim, _⟩ :=
    tendsto_discrepancySecantSeq_of_lt hq (ePlus := 1 / 4) le_rfl hhint₀ hpos (by simp) hePlus
  exact ⟨h1, βStar, hβStar_pos, hβStar_eq, hβStar_lim⟩

/-- Concrete Dirac infeasibility and boundary witness (`μ = (1 / 2) • δ₁`, `q ≡ 1`,
`eMinus = 1 / 2`, `ePlus = 1`, `β₀ = 0`): no parameter `β ≥ 0` attains misfit in `(1 / 2, 1)`, and
the secant misfit sequence converges to `1 / 2` from below. -/
theorem dirac_discrepancySecantSeq_infeasible :
    let μ : Measure ℝ := ((1 / 2 : ℝ≥0) : ENNReal) • Measure.dirac (1 : ℝ)
    let q : ℝ → ℝ≥0 := fun _ ↦ 1
    (¬ ∃ β : ℝ, 0 ≤ β ∧ 1 / 2 < spectralMisfit μ q β ∧ spectralMisfit μ q β < 1) ∧
      Tendsto (fun k ↦ spectralMisfit μ q (discrepancySecantSeq μ q 1 0 k)) atTop (𝓝 (1 / 2)) := by
  intro μ q
  have hμ_univ : μ Set.univ = ((1 / 2 : ℝ≥0) : ENNReal) := by
    simp [μ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.coe_lt_top⟩
  have hq : AEMeasurable (fun x ↦ (q x : ℝ)) μ := measurable_const.aemeasurable
  have hint : Integrable (fun x ↦ (q x : ℝ)) μ := integrable_const (1 : ℝ)
  have hset : {x : ℝ | 0 < q x} = Set.univ := by
    ext x
    simp [q]
  have hpos : 0 < μ {x | 0 < q x} := by
    rw [hset, hμ_univ]
    norm_num
  have hreal : μ.real {x | 0 < q x} = 1 / 2 := by
    rw [hset, Measure.real, hμ_univ]
    norm_num
  have hinf := not_exists_spectralMisfit_mem_Ioo_of_measure_le hq (eMinus := 1 / 2) (ePlus := 1)
    hreal.le
  have hhint₀ : Integrable (fun x ↦ (q x : ℝ) / (1 + 0 * (q x : ℝ)) ^ 2) μ := by
    simpa only [zero_mul, add_zero, one_pow, div_one] using hint
  have hlim := tendsto_spectralMisfit_discrepancySecantSeq hq (ePlus := 1) le_rfl hhint₀ hpos
    (by simp)
  rw [hreal, show min (1 : ℝ) (1 / 2) = 1 / 2 by norm_num] at hlim
  exact ⟨hinf, hlim⟩

end Witnesses

end Optimization

end
