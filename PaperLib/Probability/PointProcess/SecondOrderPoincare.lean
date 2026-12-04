module

public import PaperLib.Probability.PointProcess.MalliavinStein

import PaperLib.Probability.PointProcess.MehlerInverse
import PaperLib.Probability.PointProcess.SkorokhodIsometry
import PaperLib.Probability.PointProcess.SteinWeightBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Second-Order Poincaré Inequalities on Poisson Configuration Space

Extended real (`ℝ≥0∞`) and real (`ℝ`) second-order Poisson Poincaré integral functionals
`A₁, …, A₅` for measurable functionals `F : Measure X → ℝ` on the Poisson law `Λ.poissonLaw` of a
sigma-finite intensity measure `Λ : Measure X`, together with proofs under standard Lean axioms of
the normal-approximation second-order Poincaré bounds of Last–Peccati–Schulte (2016) and
Lachièze-Rey–Peccati–Yang (2022), their `ℝ`-valued `L²`, `L¹`, and Kolmogorov corollaries under
explicit finiteness guards, and unit-rate base-case and `Var ≠ 1` sharpness results.

## Main declarations

* `ProbabilityTheory.poissonSecondOrderA1ENN` .. `ProbabilityTheory.poissonSecondOrderA5ENN`,
  `ProbabilityTheory.poissonSecondOrderA1` .. `ProbabilityTheory.poissonSecondOrderA5`:
  canonical `ℝ≥0∞`-valued and `.toReal`-valued second-order Poisson Poincaré integrals, with `_def`,
  `_apply`, `_nonneg`, shift invariance, and linear-functional vanishing / evaluation lemmas.
* `ProbabilityTheory.poisson_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare`,
  `ProbabilityTheory.poisson_eLpNorm_skorokhodDiv_le_secondOrderPoincare`: second-order Poisson
  Poincaré bounds on the `L²(Λ.poissonLaw)` errors of the Malliavin–Stein weight and
  Lachièze-Rey–Peccati–Yang Skorokhod divergence, proved unconditionally under standard Lean axioms.
* `ProbabilityTheory.sqrt_integral_one_sub_steinWeight_sq_le_secondOrderPoincare`,
  `ProbabilityTheory.integral_abs_one_sub_steinWeight_le_secondOrderPoincare`,
  `ProbabilityTheory.sqrt_integral_skorokhodDiv_sq_le_secondOrderPoincare`,
  `ProbabilityTheory.integral_abs_skorokhodDiv_le_secondOrderPoincare`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_secondOrderPoincare`,
  `ProbabilityTheory.abs_measureReal_comp_le_sub_cdf_le_secondOrderPoincare`:
  `ℝ`-valued `L²`, `L¹`, and Kolmogorov normal approximation bounds under explicit `AᵢENN ≠ ⊤`
  finiteness guards.
* `ProbabilityTheory.exists_poisson_secondOrderPoincare_unit_witness_real`,
  `ProbabilityTheory.exists_poisson_secondOrderPoincare_var_ne_one_counterexample_real`,
  `ProbabilityTheory.not_forall_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare_without_var`:
  unit-rate `[0, 1]` linear-functional base case and `Var ≠ 1` sharpness counterexample proved
  unconditionally under standard Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Second-Order Poisson Poincaré Integral Functionals (`A₁..A₅`) -/

section SecondOrderIntegrals

variable {X : Type*} [MeasurableSpace X]

/-- First second-order Poisson Poincaré integral `A₁` in `ℝ≥0∞` (divergent integrals evaluate to
`⊤`). -/
def poissonSecondOrderA1ENN (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ≥0∞ :=
  ∫⁻ q : X × X × X,
    (∫⁻ μ, ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
    (∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
      ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod (Λ.prod Λ))

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA1ENN`. -/
lemma poissonSecondOrderA1ENN_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA1ENN Λ = fun F ↦
      ∫⁻ q : X × X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod (Λ.prod Λ)) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA1ENN`. -/
theorem poissonSecondOrderA1ENN_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSecondOrderA1ENN Λ F =
      ∫⁻ q : X × X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff F q.1 μ ^ 2 * addOneDiff F q.2.1 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod (Λ.prod Λ)) := by rfl

/-- Second second-order Poisson Poincaré integral `A₂` in `ℝ≥0∞` (divergent integrals evaluate to
`⊤`). -/
def poissonSecondOrderA2ENN (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ≥0∞ :=
  ∫⁻ q : X × X × X,
    ∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
      ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ))

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA2ENN`. -/
lemma poissonSecondOrderA2ENN_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA2ENN Λ = fun F ↦
      ∫⁻ q : X × X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ)) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA2ENN`. -/
theorem poissonSecondOrderA2ENN_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSecondOrderA2ENN Λ F =
      ∫⁻ q : X × X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F q.1 q.2.2 μ ^ 2 * addTwoDiff F q.2.1 q.2.2 μ ^ 2)
          ∂Λ.poissonLaw ∂(Λ.prod (Λ.prod Λ)) := by rfl

/-- Third second-order Poisson Poincaré integral `A₃` in `ℝ≥0∞` (divergent integrals evaluate to
`⊤`). -/
def poissonSecondOrderA3ENN (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : X, ∫⁻ μ, ENNReal.ofReal (addOneDiff F x μ ^ 4) ∂Λ.poissonLaw ∂Λ

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA3ENN`. -/
lemma poissonSecondOrderA3ENN_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA3ENN Λ = fun F ↦
      ∫⁻ x : X, ∫⁻ μ, ENNReal.ofReal (addOneDiff F x μ ^ 4) ∂Λ.poissonLaw ∂Λ := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA3ENN`. -/
theorem poissonSecondOrderA3ENN_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSecondOrderA3ENN Λ F =
      ∫⁻ x : X, ∫⁻ μ, ENNReal.ofReal (addOneDiff F x μ ^ 4) ∂Λ.poissonLaw ∂Λ := by rfl

/-- Fourth second-order Poisson Poincaré integral `A₄` in `ℝ≥0∞` (divergent integrals evaluate to
`⊤`). -/
def poissonSecondOrderA4ENN (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ≥0∞ :=
  6 * ∫⁻ p : X × X,
    (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
    (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ)

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA4ENN`. -/
lemma poissonSecondOrderA4ENN_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA4ENN Λ = fun F ↦
      6 * ∫⁻ p : X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
        ∂(Λ.prod Λ) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA4ENN`. -/
theorem poissonSecondOrderA4ENN_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSecondOrderA4ENN Λ F =
      6 * ∫⁻ p : X × X,
        (∫⁻ μ, ENNReal.ofReal (addOneDiff F p.1 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
        (∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ)
        ∂(Λ.prod Λ) := by rfl

/-- Fifth second-order Poisson Poincaré integral `A₅` in `ℝ≥0∞` (divergent integrals evaluate to
`⊤`). -/
def poissonSecondOrderA5ENN (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ≥0∞ :=
  3 * ∫⁻ p : X × X, ∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw ∂(Λ.prod Λ)

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA5ENN`. -/
lemma poissonSecondOrderA5ENN_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA5ENN Λ = fun F ↦
      3 * ∫⁻ p : X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw ∂(Λ.prod Λ) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA5ENN`. -/
theorem poissonSecondOrderA5ENN_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSecondOrderA5ENN Λ F =
      3 * ∫⁻ p : X × X,
        ∫⁻ μ, ENNReal.ofReal (addTwoDiff F p.1 p.2 μ ^ 4) ∂Λ.poissonLaw ∂(Λ.prod Λ) := by rfl

/-- Real-valued first second-order Poisson Poincaré integral `A₁` via `.toReal`. -/
def poissonSecondOrderA1 (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ :=
  (poissonSecondOrderA1ENN Λ F).toReal

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA1`. -/
lemma poissonSecondOrderA1_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA1 Λ = fun F ↦ (poissonSecondOrderA1ENN Λ F).toReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA1`. -/
@[simp] theorem poissonSecondOrderA1_apply (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) : poissonSecondOrderA1 Λ F = (poissonSecondOrderA1ENN Λ F).toReal := by rfl

/-- Nonnegativity of `ProbabilityTheory.poissonSecondOrderA1`. -/
theorem poissonSecondOrderA1_nonneg (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    0 ≤ poissonSecondOrderA1 Λ F := ENNReal.toReal_nonneg

/-- Real-valued second second-order Poisson Poincaré integral `A₂` via `.toReal`. -/
def poissonSecondOrderA2 (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ :=
  (poissonSecondOrderA2ENN Λ F).toReal

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA2`. -/
lemma poissonSecondOrderA2_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA2 Λ = fun F ↦ (poissonSecondOrderA2ENN Λ F).toReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA2`. -/
@[simp] theorem poissonSecondOrderA2_apply (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) : poissonSecondOrderA2 Λ F = (poissonSecondOrderA2ENN Λ F).toReal := by rfl

/-- Nonnegativity of `ProbabilityTheory.poissonSecondOrderA2`. -/
theorem poissonSecondOrderA2_nonneg (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    0 ≤ poissonSecondOrderA2 Λ F := ENNReal.toReal_nonneg

/-- Real-valued third second-order Poisson Poincaré integral `A₃` via `.toReal`. -/
def poissonSecondOrderA3 (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ :=
  (poissonSecondOrderA3ENN Λ F).toReal

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA3`. -/
lemma poissonSecondOrderA3_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA3 Λ = fun F ↦ (poissonSecondOrderA3ENN Λ F).toReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA3`. -/
@[simp] theorem poissonSecondOrderA3_apply (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) : poissonSecondOrderA3 Λ F = (poissonSecondOrderA3ENN Λ F).toReal := by rfl

/-- Nonnegativity of `ProbabilityTheory.poissonSecondOrderA3`. -/
theorem poissonSecondOrderA3_nonneg (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    0 ≤ poissonSecondOrderA3 Λ F := ENNReal.toReal_nonneg

/-- Real-valued fourth second-order Poisson Poincaré integral `A₄` via `.toReal`. -/
def poissonSecondOrderA4 (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ :=
  (poissonSecondOrderA4ENN Λ F).toReal

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA4`. -/
lemma poissonSecondOrderA4_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA4 Λ = fun F ↦ (poissonSecondOrderA4ENN Λ F).toReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA4`. -/
@[simp] theorem poissonSecondOrderA4_apply (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) : poissonSecondOrderA4 Λ F = (poissonSecondOrderA4ENN Λ F).toReal := by rfl

/-- Nonnegativity of `ProbabilityTheory.poissonSecondOrderA4`. -/
theorem poissonSecondOrderA4_nonneg (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    0 ≤ poissonSecondOrderA4 Λ F := ENNReal.toReal_nonneg

/-- Real-valued fifth second-order Poisson Poincaré integral `A₅` via `.toReal`. -/
def poissonSecondOrderA5 (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : ℝ :=
  (poissonSecondOrderA5ENN Λ F).toReal

/-- Definitional expansion of `ProbabilityTheory.poissonSecondOrderA5`. -/
lemma poissonSecondOrderA5_def (Λ : Measure X) [SigmaFinite Λ] :
    poissonSecondOrderA5 Λ = fun F ↦ (poissonSecondOrderA5ENN Λ F).toReal := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSecondOrderA5`. -/
@[simp] theorem poissonSecondOrderA5_apply (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) : poissonSecondOrderA5 Λ F = (poissonSecondOrderA5ENN Λ F).toReal := by rfl

/-- Nonnegativity of `ProbabilityTheory.poissonSecondOrderA5`. -/
theorem poissonSecondOrderA5_nonneg (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    0 ≤ poissonSecondOrderA5 Λ F := ENNReal.toReal_nonneg

private lemma addOneDiff_sub_const (F : Measure X → ℝ) (c : ℝ) (x : X) (μ : Measure X) :
    addOneDiff (fun ν ↦ F ν - c) x μ = addOneDiff F x μ := by
  rw [addOneDiff_sub, addOneDiff_const, sub_zero]

private lemma addTwoDiff_sub_const (F : Measure X → ℝ) (c : ℝ) (x y : X) (μ : Measure X) :
    addTwoDiff (fun ν ↦ F ν - c) x y μ = addTwoDiff F x y μ := by
  rw [addTwoDiff_sub, addTwoDiff_const, sub_zero]

/-- Shift invariance of `poissonSecondOrderA1ENN` under subtracting a constant. -/
theorem poissonSecondOrderA1ENN_sub_const (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (c : ℝ) :
    poissonSecondOrderA1ENN Λ (fun μ ↦ F μ - c) = poissonSecondOrderA1ENN Λ F := by
  simp only [poissonSecondOrderA1ENN_apply, addOneDiff_sub_const, addTwoDiff_sub_const]

/-- Shift invariance of `poissonSecondOrderA2ENN` under subtracting a constant. -/
theorem poissonSecondOrderA2ENN_sub_const (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (c : ℝ) :
    poissonSecondOrderA2ENN Λ (fun μ ↦ F μ - c) = poissonSecondOrderA2ENN Λ F := by
  simp only [poissonSecondOrderA2ENN_apply, addTwoDiff_sub_const]

/-- Shift invariance of `poissonSecondOrderA3ENN` under subtracting a constant. -/
theorem poissonSecondOrderA3ENN_sub_const (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (c : ℝ) :
    poissonSecondOrderA3ENN Λ (fun μ ↦ F μ - c) = poissonSecondOrderA3ENN Λ F := by
  simp only [poissonSecondOrderA3ENN_apply, addOneDiff_sub_const]

/-- Shift invariance of `poissonSecondOrderA4ENN` under subtracting a constant. -/
theorem poissonSecondOrderA4ENN_sub_const (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (c : ℝ) :
    poissonSecondOrderA4ENN Λ (fun μ ↦ F μ - c) = poissonSecondOrderA4ENN Λ F := by
  simp only [poissonSecondOrderA4ENN_apply, addOneDiff_sub_const, addTwoDiff_sub_const]

/-- Shift invariance of `poissonSecondOrderA5ENN` under subtracting a constant. -/
theorem poissonSecondOrderA5ENN_sub_const (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (c : ℝ) :
    poissonSecondOrderA5ENN Λ (fun μ ↦ F μ - c) = poissonSecondOrderA5ENN Λ F := by
  simp only [poissonSecondOrderA5ENN_apply, addTwoDiff_sub_const]

private lemma ae_addTwoDiff_integral_sub_eq_zero {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) (x y : X) :
    (fun μ ↦ addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) x y μ) =ᵐ[Λ.poissonLaw] 0 := by
  filter_upwards [(isPoissonRandomMeasure_poissonLaw Λ).ae_integrable hg hgi] with μ hμ
  have hμ' : Integrable g μ := hμ
  rw [Pi.zero_apply, addTwoDiff_sub_const, addTwoDiff_integral hg x y hμ']

private lemma lintegral_addTwoDiff_mul_eq_zero_of_integral_sub {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) (x₁ x₂ y : X) :
    ∫⁻ μ, ENNReal.ofReal
      (addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) x₁ y μ ^ 2 *
        addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) x₂ y μ ^ 2) ∂Λ.poissonLaw = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_addTwoDiff_integral_sub_eq_zero hg hgi c x₁ y,
    ae_addTwoDiff_integral_sub_eq_zero hg hgi c x₂ y] with μ h1 h2
  rw [Pi.zero_apply] at h1 h2
  rw [h1, h2]
  simp

private lemma lintegral_addTwoDiff_pow_four_eq_zero_of_integral_sub {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) (x y : X) :
    ∫⁻ μ, ENNReal.ofReal (addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) x y μ ^ 4) ∂Λ.poissonLaw = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_addTwoDiff_integral_sub_eq_zero hg hgi c x y] with μ hμ
  rw [Pi.zero_apply] at hμ
  rw [hμ]
  simp

/-- Vanishing of `poissonSecondOrderA1ENN` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA1ENN_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA1ENN Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA1ENN_apply]
  have hzero (q : X × X × X) :
      (∫⁻ μ, ENNReal.ofReal (addOneDiff (fun ν ↦ (∫ z, g z ∂ν) - c) q.1 μ ^ 2 *
        addOneDiff (fun ν ↦ (∫ z, g z ∂ν) - c) q.2.1 μ ^ 2) ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) q.1 q.2.2 μ ^ 2 *
        addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) q.2.1 q.2.2 μ ^ 2) ∂Λ.poissonLaw) ^
        (1 / 2 : ℝ) = 0 := by
    rw [lintegral_addTwoDiff_mul_eq_zero_of_integral_sub hg hgi c q.1 q.2.1 q.2.2,
      ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  simp_rw [hzero, lintegral_zero]

/-- Vanishing of `poissonSecondOrderA2ENN` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA2ENN_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA2ENN Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA2ENN_apply]
  simp_rw [lintegral_addTwoDiff_mul_eq_zero_of_integral_sub hg hgi c, lintegral_zero]

/-- Exact evaluation of `poissonSecondOrderA3ENN` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA3ENN_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA3ENN Λ (fun μ ↦ (∫ x, g x ∂μ) - c) =
      ∫⁻ x, ENNReal.ofReal (g x ^ 4) ∂Λ := by
  rw [poissonSecondOrderA3ENN_apply]
  refine lintegral_congr fun x ↦ ?_
  have hae : (fun μ ↦ ENNReal.ofReal (addOneDiff (fun ν ↦ (∫ z, g z ∂ν) - c) x μ ^ 4))
      =ᵐ[Λ.poissonLaw] fun _ ↦ ENNReal.ofReal (g x ^ 4) := by
    filter_upwards [(isPoissonRandomMeasure_poissonLaw Λ).ae_integrable hg hgi] with μ hμ
    have hμ' : Integrable g μ := hμ
    rw [addOneDiff_sub_const, addOneDiff_integral hg x hμ']
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Vanishing of `poissonSecondOrderA4ENN` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA4ENN_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA4ENN Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA4ENN_apply]
  have hzero (p : X × X) :
      (∫⁻ μ, ENNReal.ofReal (addOneDiff (fun ν ↦ (∫ z, g z ∂ν) - c) p.1 μ ^ 4)
        ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) *
      (∫⁻ μ, ENNReal.ofReal (addTwoDiff (fun ν ↦ (∫ z, g z ∂ν) - c) p.1 p.2 μ ^ 4)
        ∂Λ.poissonLaw) ^ (1 / 2 : ℝ) = 0 := by
    rw [lintegral_addTwoDiff_pow_four_eq_zero_of_integral_sub hg hgi c p.1 p.2,
      ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  simp_rw [hzero, lintegral_zero, mul_zero]

/-- Vanishing of `poissonSecondOrderA5ENN` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA5ENN_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA5ENN Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA5ENN_apply]
  simp_rw [lintegral_addTwoDiff_pow_four_eq_zero_of_integral_sub hg hgi c, lintegral_zero, mul_zero]

/-- Vanishing of real `poissonSecondOrderA1` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA1_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA1 Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA1_apply, poissonSecondOrderA1ENN_integral_sub Λ hg hgi c,
    ENNReal.toReal_zero]

/-- Vanishing of real `poissonSecondOrderA2` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA2_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA2 Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA2_apply, poissonSecondOrderA2ENN_integral_sub Λ hg hgi c,
    ENNReal.toReal_zero]

/-- Exact evaluation of real `poissonSecondOrderA3` on linear Poisson functionals `(∫ g dμ) - c`
when `g ^ 4 ∈ L¹(Λ)`. -/
theorem poissonSecondOrderA3_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ)
    (hg4 : Integrable (fun x ↦ g x ^ 4) Λ) (c : ℝ) :
    poissonSecondOrderA3 Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = ∫ x, g x ^ 4 ∂Λ := by
  rw [poissonSecondOrderA3_apply, poissonSecondOrderA3ENN_integral_sub Λ hg hgi c,
    ← ofReal_integral_eq_lintegral_ofReal hg4 (Filter.Eventually.of_forall fun x ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ by positivity)]

/-- Vanishing of real `poissonSecondOrderA4` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA4_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA4 Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA4_apply, poissonSecondOrderA4ENN_integral_sub Λ hg hgi c,
    ENNReal.toReal_zero]

/-- Vanishing of real `poissonSecondOrderA5` on linear Poisson functionals `(∫ g dμ) - c`. -/
theorem poissonSecondOrderA5_integral_sub (Λ : Measure X) [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (c : ℝ) :
    poissonSecondOrderA5 Λ (fun μ ↦ (∫ x, g x ∂μ) - c) = 0 := by
  rw [poissonSecondOrderA5_apply, poissonSecondOrderA5ENN_integral_sub Λ hg hgi c,
    ENNReal.toReal_zero]

end SecondOrderIntegrals

/-! ### 2. Second-Order Poisson Poincaré Bounds -/

section SecondOrderPoincareBounds

private lemma lintegral_pow_four_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ 4) ∂P = eLpNorm g 4 P ^ (4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  have hpow : g ω ^ 4 = |g ω| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [hpow, ENNReal.ofReal_pow (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]

private lemma lintegral_sq_eq_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P = eLpNorm f 2 P ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  exact lintegral_congr fun ω ↦ by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma lintegral_sq_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2 * g ω ^ 2) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (f ω ^ 4) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (g ω ^ 4) ∂P) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq
    ((hf.pow_const 2).ennreal_ofReal.aemeasurable)
    ((hg.pow_const 2).ennreal_ofReal.aemeasurable)
  have hprod : (fun ω ↦ ENNReal.ofReal (f ω ^ 2 * g ω ^ 2)) =
      (fun ω ↦ ENNReal.ofReal (f ω ^ 2)) * (fun ω ↦ ENNReal.ofReal (g ω ^ 2)) := by
    ext ω; simp [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hprod]
  refine hle.trans_eq ?_
  have hp2 : ∀ h : Ω → ℝ, (fun ω ↦ ENNReal.ofReal (h ω ^ 2) ^ (2 : ℝ)) =
      fun ω ↦ ENNReal.ofReal (h ω ^ 4) := fun h ↦ by
    ext ω; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  rw [hp2 f, hp2 g]

private lemma integrable_and_integral_swap_triple {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] (Λ : Measure X) (P : Measure Ω) [SigmaFinite Λ] [SFinite P]
    {f : X × X × Ω → ℝ} (hf_m : Measurable f) (hf_nn : ∀ q, 0 ≤ f q)
    (hf_int : Integrable f (Λ.prod (Λ.prod P))) :
    Integrable (fun q : X × X × Ω ↦ f (q.2.1, q.1, q.2.2)) (Λ.prod (Λ.prod P)) ∧
      ∫ q : X × X × Ω, f (q.2.1, q.1, q.2.2) ∂(Λ.prod (Λ.prod P)) =
        ∫ q : X × X × Ω, f q ∂(Λ.prod (Λ.prod P)) := by
  have h_sw_m : Measurable fun q : X × X × Ω ↦ f (q.2.1, q.1, q.2.2) :=
    hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let G : X × X → ℝ≥0∞ := fun r ↦ ∫⁻ ω, ENNReal.ofReal (f (r.1, r.2, ω)) ∂P
  have hG_m : Measurable G :=
    ((hf_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
      ).lintegral_prod_right'
  have h_ton_orig : ∫⁻ q : X × X × Ω, ENNReal.ofReal (f q) ∂(Λ.prod (Λ.prod P)) =
      ∫⁻ r : X × X, G r ∂(Λ.prod Λ) := by
    rw [lintegral_prod _ hf_m.ennreal_ofReal.aemeasurable, lintegral_prod _ hG_m.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    exact lintegral_prod _
      (hf_m.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h_ton_sw : ∫⁻ q : X × X × Ω, ENNReal.ofReal (f (q.2.1, q.1, q.2.2)) ∂(Λ.prod (Λ.prod P)) =
      ∫⁻ r : X × X, G r.swap ∂(Λ.prod Λ) := by
    have h_l1 : ∫⁻ q : X × X × Ω, ENNReal.ofReal (f (q.2.1, q.1, q.2.2)) ∂(Λ.prod (Λ.prod P)) =
        ∫⁻ x, ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (f (y, x, ω)) ∂P ∂Λ ∂Λ := by
      rw [lintegral_prod _ h_sw_m.ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_prod _
        (h_sw_m.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have h_l2 : ∫⁻ r : X × X, G r.swap ∂(Λ.prod Λ) =
        ∫⁻ x, ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (f (y, x, ω)) ∂P ∂Λ ∂Λ := by
      change ∫⁻ r : X × X, (G ∘ Prod.swap) r ∂(Λ.prod Λ) = _
      rw [lintegral_prod _ (hG_m.comp measurable_swap).aemeasurable]
      rfl
    exact h_l1.trans h_l2.symm
  have h_en_eq : ∫⁻ q : X × X × Ω, ENNReal.ofReal (f (q.2.1, q.1, q.2.2)) ∂(Λ.prod (Λ.prod P)) =
      ∫⁻ q : X × X × Ω, ENNReal.ofReal (f q) ∂(Λ.prod (Λ.prod P)) := by
    rw [h_ton_sw, (Measure.measurePreserving_swap (μ := Λ) (ν := Λ)).lintegral_comp hG_m,
      ← h_ton_orig]
  have h_lt : ∫⁻ q : X × X × Ω, ‖f (q.2.1, q.1, q.2.2)‖ₑ ∂(Λ.prod (Λ.prod P)) < ⊤ := by
    have h1 : (fun q : X × X × Ω ↦ ‖f (q.2.1, q.1, q.2.2)‖ₑ) =
        fun q ↦ ENNReal.ofReal (f (q.2.1, q.1, q.2.2)) :=
      funext fun q ↦ Real.eNorm_of_nonneg (hf_nn _)
    have h2 : (fun q : X × X × Ω ↦ ‖f q‖ₑ) = fun q ↦ ENNReal.ofReal (f q) :=
      funext fun q ↦ Real.eNorm_of_nonneg (hf_nn _)
    rw [h1, h_en_eq, ← h2]
    exact hf_int.2
  have h_int_sw : Integrable (fun q : X × X × Ω ↦ f (q.2.1, q.1, q.2.2)) (Λ.prod (Λ.prod P)) :=
    ⟨h_sw_m.aestronglyMeasurable, h_lt⟩
  refine ⟨h_int_sw, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_sw (Eventually.of_forall fun _ ↦ hf_nn _),
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)] at h_en_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ hf_nn _)
    (integral_nonneg hf_nn)).mp h_en_eq

/-- **Second-order Poisson Poincaré bound for the Malliavin–Stein weight**
(Last, Peccati, and Schulte 2016, *Probab. Theory Related Fields* 165, 667–723, Theorem 1.2):
for any centered unit-variance functional `F ∈ InPoissonSobolev Λ` on the Poisson law
`Λ.poissonLaw` of a sigma-finite intensity measure `Λ`,
`‖1 - ⟨D F, -D L⁻¹ F⟩_{L²(Λ)}‖_{L²(Λ.poissonLaw)} ≤ 2 √A₁ + √A₂` in `ℝ≥0∞`. -/
theorem poisson_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare
    {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) :
    eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ≤
      2 * (poissonSecondOrderA1ENN Λ F) ^ (1 / 2 : ℝ) +
        (poissonSecondOrderA2ENN Λ F) ^ (1 / 2 : ℝ) := by
  rw [poissonSecondOrderA1ENN_apply, poissonSecondOrderA2ENN_apply]
  exact eLpNorm_one_sub_steinWeight_le_raw Λ F hF hmean hvar

/-- **Second-order Poisson Poincaré bound for the Lachièze-Rey–Peccati–Yang Skorokhod
divergence** (Lachièze-Rey, Peccati, and Yang 2022, *Ann. Appl. Probab.* 32(4), 3085–3145,
Theorem 1.15): for any centered unit-variance `F ∈ InPoissonSobolev Λ` and any Skorokhod
divergence `K` of `(x, μ) ↦ D_x F(μ) |D_x L⁻¹ F(μ)|`,
`‖K‖_{L²(Λ.poissonLaw)} ≤ √A₃ + √(A₄ + A₅)` in `ℝ≥0∞`. -/
theorem poisson_eLpNorm_skorokhodDiv_le_secondOrderPoincare
    {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (_hvar : Var[F; Λ.poissonLaw] = 1) (K : Measure X → ℝ)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K) :
    eLpNorm K 2 Λ.poissonLaw ≤
      (poissonSecondOrderA3ENN Λ F) ^ (1 / 2 : ℝ) +
        (poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F) ^ (1 / 2 : ℝ) := by
  by_cases hA3 : poissonSecondOrderA3ENN Λ F = ⊤
  · rw [hA3, ENNReal.top_rpow_of_pos (by positivity)]; simp [le_top]
  by_cases hA4 : poissonSecondOrderA4ENN Λ F = ⊤
  · rw [hA4, top_add, ENNReal.top_rpow_of_pos (by positivity)]; simp [le_top]
  by_cases hA5 : poissonSecondOrderA5ENN Λ F = ⊤
  · rw [hA5, add_top, ENNReal.top_rpow_of_pos (by positivity)]; simp [le_top]
  let P := Λ.poissonLaw
  let A : X → Measure X → ℝ := fun x μ ↦ addOneDiff F x μ
  let B : X → Measure X → ℝ := fun x μ ↦ addOneDiff (poissonPseudoInvOU Λ F) x μ
  let D2 : X × X → Measure X → ℝ := fun q μ ↦ addTwoDiff F q.1 q.2 μ
  let D2B : X × X → Measure X → ℝ := fun q μ ↦ addTwoDiff (poissonPseudoInvOU Λ F) q.1 q.2 μ
  let u : X × Measure X → ℝ := fun p ↦ A p.1 p.2 * |B p.1 p.2|
  let Du : X × X × Measure X → ℝ := fun q ↦ addOneDiff (fun ν ↦ u (q.1, ν)) q.2.1 q.2.2
  have hAm : Measurable (Function.uncurry A) := Measurable.addOneDiff hF.measurable
  have hBm : Measurable (Function.uncurry B) :=
    Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)
  have hD2m : Measurable (Function.uncurry D2) :=
    (Measurable.addTwoDiff hF.measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hD2Bm : Measurable (Function.uncurry D2B) :=
    (Measurable.addTwoDiff (measurable_poissonPseudoInvOU Λ F)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hu_m : Measurable u := (hasPoissonSkorokhodDiv_iff.mp hdiv).1
  have hK_m : Measurable K := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.1
  have hK_L2 : MemLp K 2 P := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  have hDu_m : Measurable Du := by
    simp only [Du, addOneDiff_apply]
    exact (hu_m.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).add
      (Measure.measurable_dirac.comp (measurable_fst.comp measurable_snd))))).sub
      (hu_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h_eLp_B := eLpNorm_addOneDiff_poissonPseudoInvOU_le hF hmean
    (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  have h_D2_four_ae : ∀ᵐ q : X × X ∂(Λ.prod Λ), ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P < ⊤ := by
    have hlt : ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) < ⊤ := by
      have h3lt : (3 : ℝ≥0∞) * ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) <
          ⊤ := (poissonSecondOrderA5ENN_apply Λ F ▸ Ne.lt_top hA5)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop] at h3lt
      simp at h3lt
    exact ae_lt_top' (((hD2m.pow_const 4).ennreal_ofReal.lintegral_prod_right').aemeasurable)
      hlt.ne
  have h_D2_int : ∀ᵐ q : X × X ∂(Λ.prod Λ), Integrable (D2 q) P := by
    filter_upwards [h_D2_four_ae] with q hq
    have hqm : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
    have hp4 : eLpNorm (D2 q) 4 P ^ (4 : ℝ) < ⊤ := by
      rwa [← lintegral_pow_four_eq_eLpNorm hqm]
    have hmem : MemLp (D2 q) 4 P := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hp4
    exact hmem.integrable (by norm_num)
  have h_eLp_D2B := eLpNorm_addTwoDiff_poissonPseudoInvOU_le hF hmean h_D2_int
    (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  have h_B_pow4 : ∀ᵐ x ∂Λ,
      ∫⁻ μ, ENNReal.ofReal (B x μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P := by
    filter_upwards [h_eLp_B] with x hx
    have hBm_x : Measurable (B x) := hBm.comp (measurable_const.prodMk measurable_id)
    have hAm_x : Measurable (A x) := hAm.comp (measurable_const.prodMk measurable_id)
    have hB4 := lintegral_pow_four_eq_eLpNorm (P := P) hBm_x
    have hA4' := lintegral_pow_four_eq_eLpNorm (P := P) hAm_x
    dsimp only [A, B] at hB4 hA4' ⊢
    rw [hB4, hA4']
    exact ENNReal.rpow_le_rpow hx (by positivity)
  have h_D2B_pow4 : ∀ᵐ q : X × X ∂(Λ.prod Λ),
      ∫⁻ μ, ENNReal.ofReal (D2B q μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
    filter_upwards [h_eLp_D2B] with q hq
    have hD2Bm_q : Measurable (D2B q) := hD2Bm.comp (measurable_const.prodMk measurable_id)
    have hD2m_q : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
    have hD2B4 := lintegral_pow_four_eq_eLpNorm (P := P) hD2Bm_q
    have hD24 := lintegral_pow_four_eq_eLpNorm (P := P) hD2m_q
    dsimp only [D2, D2B] at hD2B4 hD24 ⊢
    rw [hD2B4, hD24]
    have hle1 : ENNReal.ofReal (1 / 2) * eLpNorm (D2 q) 4 P ≤ 1 * eLpNorm (D2 q) 4 P :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr (by norm_num)) bot_le
    rw [one_mul] at hle1
    exact ENNReal.rpow_le_rpow (hq.trans hle1) (by positivity)
  have hu_sq_le : ∫⁻ p : X × Measure X, ENNReal.ofReal (u p ^ 2) ∂(Λ.prod P) ≤
      poissonSecondOrderA3ENN Λ F := by
    rw [lintegral_prod _ ((hu_m.pow_const 2).ennreal_ofReal.aemeasurable),
      poissonSecondOrderA3ENN_apply]
    refine lintegral_mono_ae ?_
    filter_upwards [h_B_pow4] with x hx
    calc ∫⁻ μ, ENNReal.ofReal (u (x, μ) ^ 2) ∂P
        = ∫⁻ μ, ENNReal.ofReal (A x μ ^ 2 * B x μ ^ 2) ∂P := by
          refine lintegral_congr fun μ ↦ ?_; dsimp only [u]; rw [mul_pow, sq_abs]
      _ ≤ (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (B x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
          lintegral_sq_mul_sq_le (hAm.comp (measurable_const.prodMk measurable_id))
            (hBm.comp (measurable_const.prodMk measurable_id))
      _ ≤ (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hx (by positivity)) bot_le
      _ = ∫⁻ μ, ENNReal.ofReal (A x μ ^ 4) ∂P := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  have hDu_sq_le : ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P)) ≤
      poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F := by
    have h_B_fst : ∀ᵐ q : X × X ∂(Λ.prod Λ),
        ∫⁻ μ, ENNReal.ofReal (B q.1 μ ^ 4) ∂P ≤ ∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P :=
      Measure.quasiMeasurePreserving_fst.ae h_B_pow4
    have h_pt : ∀ (q : X × X) (μ : Measure X), Du (q.1, q.2, μ) ^ 2 ≤
        3 * (D2 q μ ^ 2 * B q.1 μ ^ 2 + A q.1 μ ^ 2 * D2B q μ ^ 2 +
          D2 q μ ^ 2 * D2B q μ ^ 2) := fun q μ ↦ by
      have hA_sh : A q.1 (μ + Measure.dirac q.2) = A q.1 μ + D2 q μ := by
        simp only [A, D2, addTwoDiff_apply, addOneDiff_apply]; ring
      have hB_sh : B q.1 (μ + Measure.dirac q.2) = B q.1 μ + D2B q μ := by
        simp only [B, D2B, addTwoDiff_apply, addOneDiff_apply]; ring
      have h_abs : |Du (q.1, q.2, μ)| ≤
          |D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ| := by
        have h_eq : Du (q.1, q.2, μ) =
            D2 q μ * |B q.1 μ + D2B q μ| + A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|) := by
          simp only [Du, u, addOneDiff_apply]; rw [hA_sh, hB_sh]; ring
        rw [h_eq]
        have h1 : |(D2 q μ * |B q.1 μ + D2B q μ|)| ≤
            |D2 q μ| * |B q.1 μ| + |D2 q μ| * |D2B q μ| := by
          rw [abs_mul, abs_abs]
          calc |D2 q μ| * |B q.1 μ + D2B q μ|
              ≤ |D2 q μ| * (|B q.1 μ| + |D2B q μ|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
            _ = |D2 q μ| * |B q.1 μ| + |D2 q μ| * |D2B q μ| := mul_add _ _ _
        have h2 : |(A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|))| ≤ |A q.1 μ| * |D2B q μ| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hrev := abs_abs_sub_abs_le_abs_sub (B q.1 μ + D2B q μ) (B q.1 μ)
          simpa only [add_sub_cancel_left] using hrev
        linarith [abs_add_le (D2 q μ * |B q.1 μ + D2B q μ|)
          (A q.1 μ * (|B q.1 μ + D2B q μ| - |B q.1 μ|))]
      have hsq : Du (q.1, q.2, μ) ^ 2 ≤
          (|D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ|) ^ 2 := by
        rw [← sq_abs (Du (q.1, q.2, μ))]
        exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      have h3 : (|D2 q μ| * |B q.1 μ| + |A q.1 μ| * |D2B q μ| + |D2 q μ| * |D2B q μ|) ^ 2 ≤
          3 * ((|D2 q μ| * |B q.1 μ|) ^ 2 + (|A q.1 μ| * |D2B q μ|) ^ 2 +
            (|D2 q μ| * |D2B q μ|) ^ 2) := by
        nlinarith [sq_nonneg (|D2 q μ| * |B q.1 μ| - |A q.1 μ| * |D2B q μ|),
          sq_nonneg (|A q.1 μ| * |D2B q μ| - |D2 q μ| * |D2B q μ|),
          sq_nonneg (|D2 q μ| * |D2B q μ| - |D2 q μ| * |B q.1 μ|)]
      have hrw : (|D2 q μ| * |B q.1 μ|) ^ 2 + (|A q.1 μ| * |D2B q μ|) ^ 2 +
            (|D2 q μ| * |D2B q μ|) ^ 2 =
          D2 q μ ^ 2 * B q.1 μ ^ 2 + A q.1 μ ^ 2 * D2B q μ ^ 2 + D2 q μ ^ 2 * D2B q μ ^ 2 := by
        simp only [mul_pow, sq_abs]
      linarith
    have h_fiber : ∀ᵐ q : X × X ∂(Λ.prod Λ),
        ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ≤
          6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
            3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
      filter_upwards [h_B_fst, h_D2B_pow4] with q hB_le hD2B_le
      have hAm_q : Measurable (A q.1) := hAm.comp (measurable_const.prodMk measurable_id)
      have hBm_q : Measurable (B q.1) := hBm.comp (measurable_const.prodMk measurable_id)
      have hD2m_q : Measurable (D2 q) := hD2m.comp (measurable_const.prodMk measurable_id)
      have hD2Bm_q : Measurable (D2B q) := hD2Bm.comp (measurable_const.prodMk measurable_id)
      have hm1 : Measurable fun μ ↦ ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) :=
        ((hD2m_q.pow_const 2).mul (hBm_q.pow_const 2)).ennreal_ofReal
      have hm2 : Measurable fun μ ↦ ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) :=
        ((hAm_q.pow_const 2).mul (hD2Bm_q.pow_const 2)).ennreal_ofReal
      have hm3 : Measurable fun μ ↦ ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) :=
        ((hD2m_q.pow_const 2).mul (hD2Bm_q.pow_const 2)).ennreal_ofReal
      have hm12 : Measurable fun μ ↦
          ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) + ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) :=
        hm1.add hm2
      have hm123 : Measurable fun μ ↦
          ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) +
            ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) +
            ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) := hm12.add hm3
      have h_le1 : ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ≤
          3 * ((∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) ∂P) +
            (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) ∂P) +
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) ∂P)) := by
        have h_sum_eq : (fun μ ↦ ENNReal.ofReal (3 * (D2 q μ ^ 2 * B q.1 μ ^ 2 +
            A q.1 μ ^ 2 * D2B q μ ^ 2 + D2 q μ ^ 2 * D2B q μ ^ 2))) =
            fun μ ↦ 3 * (ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) +
              ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) +
              ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2)) := by
          ext μ
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          norm_num
        refine (lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (h_pt q μ)).trans ?_
        rw [h_sum_eq, lintegral_const_mul (3 : ℝ≥0∞) hm123, lintegral_add_left hm12,
          lintegral_add_left hm1]
      have h_t1 : ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * B q.1 μ ^ 2) ∂P ≤
          (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) := by
        refine (lintegral_sq_mul_sq_le hD2m_q hBm_q).trans ?_
        rw [mul_comm ((∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ))]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hB_le (by positivity)) bot_le
      have h_t2 : ∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 2 * D2B q μ ^ 2) ∂P ≤
          (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
            (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
        (lintegral_sq_mul_sq_le hAm_q hD2Bm_q).trans
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hD2B_le (by positivity)) bot_le)
      have h_t3 : ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 2 * D2B q μ ^ 2) ∂P ≤
          ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
        refine (lintegral_sq_mul_sq_le hD2m_q hD2Bm_q).trans ?_
        calc (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2B q μ ^ 4) ∂P) ^ (1 / 2 : ℝ)
            ≤ (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hD2B_le (by positivity)) bot_le
          _ = ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      calc ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P
          ≤ 3 * ((∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) :=
            h_le1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h_t1 h_t2) h_t3) bot_le)
        _ = 6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
              3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P := by ring
    have h_ton_q : ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P)) =
        ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ∂(Λ.prod Λ) := by
      have hm_d : Measurable fun q : X × X × Measure X ↦ ENNReal.ofReal (Du q ^ 2) :=
        (hDu_m.pow_const 2).ennreal_ofReal
      have hm_r : Measurable fun r : X × X ↦ ∫⁻ μ, ENNReal.ofReal (Du (r.1, r.2, μ) ^ 2) ∂P :=
        (hm_d.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
      rw [lintegral_prod _ hm_d.aemeasurable, lintegral_prod _ hm_r.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_prod _ (hm_d.comp (measurable_const.prodMk measurable_id)).aemeasurable
    calc ∫⁻ q : X × X × Measure X, ENNReal.ofReal (Du q ^ 2) ∂(Λ.prod (Λ.prod P))
        = ∫⁻ q : X × X, ∫⁻ μ, ENNReal.ofReal (Du (q.1, q.2, μ) ^ 2) ∂P ∂(Λ.prod Λ) := h_ton_q
      _ ≤ ∫⁻ q : X × X, (6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
              (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) +
            3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ∂(Λ.prod Λ) :=
          lintegral_mono_ae h_fiber
      _ = poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F := by
          have hmA4 : Measurable fun q : X × X ↦
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            ((((hAm.comp ((measurable_fst.comp measurable_fst).prodMk
              measurable_snd)).pow_const 4).ennreal_ofReal).lintegral_prod_right').pow_const _
          have hmD4 : Measurable fun q : X × X ↦ ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P :=
            ((hD2m.pow_const 4).ennreal_ofReal).lintegral_prod_right'
          have hmProd : Measurable fun q : X × X ↦
              (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            hmA4.mul (hmD4.pow_const _)
          have hm_t1 : Measurable fun q : X × X ↦
              6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) :=
            (measurable_const.mul hmA4).mul (hmD4.pow_const _)
          rw [lintegral_add_left hm_t1]
          have h_c6 : ∫⁻ q : X × X, 6 * (∫⁻ μ, ENNReal.ofReal (A q.1 μ ^ 4) ∂P) ^ (1 / 2 : ℝ) *
                (∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P) ^ (1 / 2 : ℝ) ∂(Λ.prod Λ) =
              poissonSecondOrderA4ENN Λ F := by
            simp_rw [mul_assoc]
            rw [lintegral_const_mul (6 : ℝ≥0∞) hmProd, poissonSecondOrderA4ENN_apply]
          have h_c3 : ∫⁻ q : X × X, 3 * ∫⁻ μ, ENNReal.ofReal (D2 q μ ^ 4) ∂P ∂(Λ.prod Λ) =
              poissonSecondOrderA5ENN Λ F := by
            rw [lintegral_const_mul (3 : ℝ≥0∞) hmD4, poissonSecondOrderA5ENN_apply]
          rw [h_c6, h_c3]
  have hDu_L2 : MemLp Du 2 (Λ.prod (Λ.prod P)) := by
    rw [memLp_two_iff_integrable_sq hDu_m.aestronglyMeasurable]
    refine ⟨(hDu_m.pow_const 2).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using
      hDu_sq_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hA4, Ne.lt_top hA5⟩)
  have hu_L2 : MemLp u 2 (Λ.prod P) := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.1
  have hiso := hasPoissonSkorokhodDiv_isometry hDu_L2 hdiv
  have h_off : ∫ q : X × X × Measure X, Du (q.1, q.2.1, q.2.2) * Du (q.2.1, q.1, q.2.2)
        ∂(Λ.prod (Λ.prod P)) ≤ ∫ q : X × X × Measure X, Du q ^ 2 ∂(Λ.prod (Λ.prod P)) := by
    have h_int_sq : Integrable (fun q : X × X × Measure X ↦ Du q ^ 2) (Λ.prod (Λ.prod P)) :=
      hDu_L2.integrable_sq
    have h_swap_int := integrable_and_integral_swap_triple Λ P (hDu_m.pow_const 2)
      (fun _ ↦ sq_nonneg _) h_int_sq
    have h_int_sq_sw := h_swap_int.1
    have h_int_prod : Integrable (fun q : X × X × Measure X ↦
        Du (q.1, q.2.1, q.2.2) * Du (q.2.1, q.1, q.2.2)) (Λ.prod (Λ.prod P)) := by
      refine Integrable.mono' ((h_int_sq.add h_int_sq_sw).const_mul (1 / 2 : ℝ)) ?_ ?_
      · exact (hDu_m.mul (hDu_m.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).aestronglyMeasurable
      · refine Eventually.of_forall fun q ↦ ?_
        rw [Real.norm_eq_abs]
        dsimp only [Pi.add_apply]
        nlinarith [abs_nonneg (Du (q.1, q.2.1, q.2.2) * Du (q.2.1, q.1, q.2.2)),
          sq_nonneg (|Du q| - |Du (q.2.1, q.1, q.2.2)|), abs_mul (Du q) (Du (q.2.1, q.1, q.2.2)),
          sq_abs (Du q), sq_abs (Du (q.2.1, q.1, q.2.2))]
    have h_le_pt : ∀ q : X × X × Measure X,
        Du (q.1, q.2.1, q.2.2) * Du (q.2.1, q.1, q.2.2) ≤
          (1 / 2 : ℝ) * (Du q ^ 2 + Du (q.2.1, q.1, q.2.2) ^ 2) := fun q ↦ by
      nlinarith [sq_nonneg (Du q - Du (q.2.1, q.1, q.2.2))]
    calc ∫ q : X × X × Measure X, Du (q.1, q.2.1, q.2.2) * Du (q.2.1, q.1, q.2.2)
          ∂(Λ.prod (Λ.prod P))
        ≤ ∫ q : X × X × Measure X, (1 / 2 : ℝ) * (Du q ^ 2 + Du (q.2.1, q.1, q.2.2) ^ 2)
            ∂(Λ.prod (Λ.prod P)) :=
          integral_mono h_int_prod ((h_int_sq.add h_int_sq_sw).const_mul _) h_le_pt
      _ = (1 / 2 : ℝ) * ((∫ q, Du q ^ 2 ∂(Λ.prod (Λ.prod P))) +
            ∫ q, Du (q.2.1, q.1, q.2.2) ^ 2 ∂(Λ.prod (Λ.prod P))) := by
          rw [integral_const_mul, integral_add h_int_sq h_int_sq_sw]
      _ = ∫ q, Du q ^ 2 ∂(Λ.prod (Λ.prod P)) := by rw [h_swap_int.2]; ring
  have hK_sq_le : ∫ μ, K μ ^ 2 ∂P ≤
      (∫ p : X × Measure X, u p ^ 2 ∂(Λ.prod P)) +
        ∫ q : X × X × Measure X, Du q ^ 2 ∂(Λ.prod (Λ.prod P)) := by
    dsimp only [u, Du, A, B, P] at hiso h_off ⊢
    rw [hiso]; exact add_le_add le_rfl h_off
  have hK_en : eLpNorm K 2 P ^ (2 : ℝ) ≤
      poissonSecondOrderA3ENN Λ F +
        (poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F) := by
    rw [← lintegral_sq_eq_eLpNorm_sq hK_m,
      ← ofReal_integral_eq_lintegral_ofReal hK_L2.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have h1 := (ENNReal.ofReal_le_ofReal hK_sq_le).trans_eq
      (ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hu_L2.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hDu_L2.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)] at h1
    exact h1.trans (add_le_add hu_sq_le hDu_sq_le)
  calc eLpNorm K 2 P
      = (eLpNorm K 2 P ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (poissonSecondOrderA3ENN Λ F +
          (poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hK_en (by positivity)
    _ ≤ (poissonSecondOrderA3ENN Λ F) ^ (1 / 2 : ℝ) +
          (poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by norm_num)

end SecondOrderPoincareBounds

/-! ### 3. `ℝ`-Valued Second-Order Poincaré and Kolmogorov Corollaries -/

section RealCorollaries

variable {X : Type*} [MeasurableSpace X]

private lemma eNNReal_rpow_half_eq_ofReal_sqrt {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a.toReal) := by
  rw [Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal ha]

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂P)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hrpow : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (f ω ^ 2) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hrpow, ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    eNNReal_rpow_half_eq_ofReal_sqrt ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have h1 : eLpNorm f 1 P ≤ eLpNorm f 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    eLpNorm_two_eq_ofReal_sqrt_integral_sq hf] at h1
  have hl1 : ∫⁻ ω, ‖f ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, |f ω| ∂P) := by
    rw [lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (f ω),
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable one_le_two).abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
  rw [hl1] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp h1

/-- When `A₁ENN ≠ ⊤` and `A₂ENN ≠ ⊤`, `1 - poissonSteinWeight Λ F` lies in `L²(Λ.poissonLaw)`. -/
theorem memLp_one_sub_steinWeight_of_secondOrderPoincare_ne_top (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤)
    (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤) :
    MemLp (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw := by
  have hb := poisson_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare Λ F hF hmean hvar
  have hrhs : 2 * (poissonSecondOrderA1ENN Λ F) ^ (1 / 2 : ℝ) +
      (poissonSecondOrderA2ENN Λ F) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA1),
      ENNReal.rpow_lt_top_of_nonneg (by positivity) hA2⟩
  exact hb.trans_lt hrhs

/-- Real-valued `L²` second-order Poincaré bound on `1 - poissonSteinWeight Λ F` under explicit
`A₁ENN ≠ ⊤` and `A₂ENN ≠ ⊤` finiteness guards. -/
theorem sqrt_integral_one_sub_steinWeight_sq_le_secondOrderPoincare (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤)
    (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤) :
    Real.sqrt (∫ μ, (1 - poissonSteinWeight Λ F μ) ^ 2 ∂Λ.poissonLaw) ≤
      2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) := by
  have hmem := memLp_one_sub_steinWeight_of_secondOrderPoincare_ne_top Λ F hF hmean hvar hA1 hA2
  have hb := poisson_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare Λ F hF hmean hvar
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem, eNNReal_rpow_half_eq_ofReal_sqrt hA1,
    eNNReal_rpow_half_eq_ofReal_sqrt hA2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

/-- Real-valued `L¹` second-order Poincaré bound on `1 - poissonSteinWeight Λ F` under explicit
`A₁ENN ≠ ⊤` and `A₂ENN ≠ ⊤` finiteness guards. -/
theorem integral_abs_one_sub_steinWeight_le_secondOrderPoincare (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤)
    (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤) :
    ∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw ≤
      2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) :=
  (integral_abs_le_sqrt_integral_sq
    (memLp_one_sub_steinWeight_of_secondOrderPoincare_ne_top Λ F hF hmean hvar hA1 hA2)).trans
    (sqrt_integral_one_sub_steinWeight_sq_le_secondOrderPoincare Λ F hF hmean hvar hA1 hA2)

/-- Real-valued `L²` second-order Poincaré bound on the Skorokhod divergence `K` under explicit
`A₃ENN ≠ ⊤`, `A₄ENN ≠ ⊤`, and `A₅ENN ≠ ⊤` finiteness guards. -/
theorem sqrt_integral_skorokhodDiv_sq_le_secondOrderPoincare (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (K : Measure X → ℝ)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) :
    Real.sqrt (∫ μ, K μ ^ 2 ∂Λ.poissonLaw) ≤
      Real.sqrt (poissonSecondOrderA3 Λ F) +
        Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F) := by
  have hb := poisson_eLpNorm_skorokhodDiv_le_secondOrderPoincare Λ F hF hmean hvar K hdiv
  have h45 : poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hA4, hA5⟩
  have hK : MemLp K 2 Λ.poissonLaw := (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hK, eNNReal_rpow_half_eq_ofReal_sqrt hA3,
    eNNReal_rpow_half_eq_ofReal_sqrt h45, ENNReal.toReal_add hA4 hA5,
    ← poissonSecondOrderA3_apply, ← poissonSecondOrderA4_apply, ← poissonSecondOrderA5_apply,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

/-- Real-valued `L¹` second-order Poincaré bound on the Skorokhod divergence `K` under explicit
`A₃ENN ≠ ⊤`, `A₄ENN ≠ ⊤`, and `A₅ENN ≠ ⊤` finiteness guards. -/
theorem integral_abs_skorokhodDiv_le_secondOrderPoincare (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (K : Measure X → ℝ)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) :
    ∫ μ, |K μ| ∂Λ.poissonLaw ≤
      Real.sqrt (poissonSecondOrderA3 Λ F) +
        Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F) :=
  (integral_abs_le_sqrt_integral_sq (hasPoissonSkorokhodDiv_iff.mp hdiv).2.2.2.1).trans
    (sqrt_integral_skorokhodDiv_sq_le_secondOrderPoincare Λ F hF hmean hvar K hdiv hA3 hA4 hA5)

/-- **Uniform Kolmogorov normal approximation bound via second-order Poisson Poincaré** on
`Λ.poissonLaw` under explicit `A₁ENN..A₅ENN ≠ ⊤` finiteness guards. -/
theorem abs_measureReal_le_sub_cdf_le_secondOrderPoincare (Λ : Measure X) [SigmaFinite Λ]
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (K : Measure X → ℝ)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤) (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
        2 * (Real.sqrt (poissonSecondOrderA3 Λ F) +
          Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  have hb := abs_measureReal_le_sub_cdf_le_poisson_uniform hF hmean hdiv z
  have h1 := integral_abs_one_sub_steinWeight_le_secondOrderPoincare Λ F hF hmean hvar hA1 hA2
  have h2 := integral_abs_skorokhodDiv_le_secondOrderPoincare Λ F hF hmean hvar K hdiv hA3 hA4 hA5
  linarith

/-- Law-transfer **uniform Kolmogorov second-order Poisson Poincaré bound** for any Poisson random
measure `N` on `(Ω, P)` with sigma-finite intensity `Λ`. -/
theorem abs_measureReal_comp_le_sub_cdf_le_secondOrderPoincare
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X}
    (Λ : Measure X) [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    (F : Measure X → ℝ) (hF : InPoissonSobolev Λ F) (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hvar : Var[F; Λ.poissonLaw] = 1) (K : Measure X → ℝ)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K)
    (hA1 : poissonSecondOrderA1ENN Λ F ≠ ⊤) (hA2 : poissonSecondOrderA2ENN Λ F ≠ ⊤)
    (hA3 : poissonSecondOrderA3ENN Λ F ≠ ⊤) (hA4 : poissonSecondOrderA4ENN Λ F ≠ ⊤)
    (hA5 : poissonSecondOrderA5ENN Λ F ≠ ⊤) (z : ℝ) :
    |P.real {ω | F (N ω) ≤ z} - cdf (gaussianReal 0 1) z| ≤
      2 * Real.sqrt (poissonSecondOrderA1 Λ F) + Real.sqrt (poissonSecondOrderA2 Λ F) +
        2 * (Real.sqrt (poissonSecondOrderA3 Λ F) +
          Real.sqrt (poissonSecondOrderA4 Λ F + poissonSecondOrderA5 Λ F)) := by
  have hlaw : P.real {ω | F (N ω) ≤ z} = (Λ.poissonLaw).real {μ | F μ ≤ z} := by
    rw [← hp.map_eq_poissonLaw, show {μ : Measure X | F μ ≤ z} = F ⁻¹' Iic z from rfl,
      map_measureReal_apply hp.measurable (hF.measurable measurableSet_Iic)]; rfl
  rw [hlaw]
  exact abs_measureReal_le_sub_cdf_le_secondOrderPoincare Λ F hF hmean hvar K hdiv
    hA1 hA2 hA3 hA4 hA5 z

end RealCorollaries

/-! ### 4. Base Case and Sharpness Counterexample Under Standard Lean Axioms -/

section BaseCaseAndSharpness

/-- **Unconditional base case under standard Lean axioms**: for `Λ = volume.restrict (Icc 0 1)`
and the centered unit-rate linear functional `F μ = (∫ x, (Icc 0 1).indicator 1 x ∂μ) - 1`,
`addTwoDiff F` vanishes identically, `A₁ = A₂ = A₄ = A₅ = 0`, `A₃ = 1`, and both second-order
Poisson Poincaré bounds hold unconditionally with exact equality `0 ≤ 0` and `1 ≤ 1`. -/
theorem exists_poisson_secondOrderPoincare_unit_witness_real :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, g x ∂μ) - 1
    InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧ Var[F; Λ.poissonLaw] = 1 ∧
      (∀ x y μ, addTwoDiff F x y μ = 0) ∧
      poissonSecondOrderA1ENN Λ F = 0 ∧ poissonSecondOrderA2ENN Λ F = 0 ∧
      poissonSecondOrderA3ENN Λ F = 1 ∧ poissonSecondOrderA4ENN Λ F = 0 ∧
      poissonSecondOrderA5ENN Λ F = 0 ∧
      poissonSecondOrderA1 Λ F = 0 ∧ poissonSecondOrderA2 Λ F = 0 ∧
      poissonSecondOrderA3 Λ F = 1 ∧ poissonSecondOrderA4 Λ F = 0 ∧
      poissonSecondOrderA5 Λ F = 0 ∧
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) F ∧
      eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw = 0 ∧
      eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ≤
        2 * (poissonSecondOrderA1ENN Λ F) ^ (1 / 2 : ℝ) +
          (poissonSecondOrderA2ENN Λ F) ^ (1 / 2 : ℝ) ∧
      eLpNorm F 2 Λ.poissonLaw = 1 ∧
      eLpNorm F 2 Λ.poissonLaw ≤
        (poissonSecondOrderA3ENN Λ F) ^ (1 / 2 : ℝ) +
          (poissonSecondOrderA4ENN Λ F + poissonSecondOrderA5ENN Λ F) ^ (1 / 2 : ℝ) := by
  intro Λ g F
  have hA : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨hvol ▸ ENNReal.one_lt_top⟩
  have hg : Measurable g := measurable_const.indicator hA
  have hg_L2 : MemLp g 2 Λ := MemLp.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx])
  have hg_L1 : Integrable g Λ := hg_L2.integrable one_le_two
  obtain ⟨hF, hF0, hVar, _, hw_ae, hdiv, _, _⟩ := exists_poisson_malliavin_stein_witness_real
  have haddTwo (x y : ℝ) (μ : Measure ℝ) : addTwoDiff F x y μ = 0 := by
    by_cases hμ : Integrable g μ
    · rw [addTwoDiff_sub_const, addTwoDiff_integral hg x y hμ]
    · have hnot {ν : Measure ℝ} (hμν : μ ≤ ν) : ¬ Integrable g ν :=
        fun hν ↦ hμ (hν.mono_measure hμν)
      have h1 : ¬ Integrable g (μ + Measure.dirac x) := hnot (Measure.le_add_right le_rfl)
      have h2 : ¬ Integrable g (μ + Measure.dirac y) := hnot (Measure.le_add_right le_rfl)
      have h12 : ¬ Integrable g (μ + Measure.dirac x + Measure.dirac y) :=
        hnot ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
      rw [addTwoDiff_eq]
      dsimp only [F]
      rw [integral_undef h12, integral_undef h1, integral_undef h2, integral_undef hμ]
      ring
  have hA1E : poissonSecondOrderA1ENN Λ F = 0 :=
    poissonSecondOrderA1ENN_integral_sub Λ hg hg_L1 1
  have hA2E : poissonSecondOrderA2ENN Λ F = 0 :=
    poissonSecondOrderA2ENN_integral_sub Λ hg hg_L1 1
  have hA4E : poissonSecondOrderA4ENN Λ F = 0 :=
    poissonSecondOrderA4ENN_integral_sub Λ hg hg_L1 1
  have hA5E : poissonSecondOrderA5ENN Λ F = 0 :=
    poissonSecondOrderA5ENN_integral_sub Λ hg hg_L1 1
  have hg_pow4 : (fun x ↦ ENNReal.ofReal (g x ^ 4)) =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx]
  have hA3E : poissonSecondOrderA3ENN Λ F = 1 := by
    rw [poissonSecondOrderA3ENN_integral_sub Λ hg hg_L1 1, hg_pow4, lintegral_indicator hA,
      Measure.restrict_restrict hA, inter_self, setLIntegral_one]
    exact hvol
  have heW : eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw = 0 := by
    refine (eLpNorm_eq_zero_iff two_ne_zero).mpr ?_
    filter_upwards [hw_ae] with μ hμ
    dsimp only [Λ, F] at hμ ⊢
    rw [Pi.zero_apply, hμ, sub_self]
  have heF : eLpNorm F 2 Λ.poissonLaw = 1 := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hF.memLp]
    have hsq : ∫ μ, F μ ^ 2 ∂Λ.poissonLaw = 1 := by
      have hv := variance_eq_sub hF.memLp
      rw [hVar, hF0] at hv
      simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero] using hv.symm
    rw [hsq, Real.sqrt_one, ENNReal.ofReal_one]
  refine ⟨hF, hF0, hVar, haddTwo, hA1E, hA2E, hA3E, hA4E, hA5E,
    ?_, ?_, ?_, ?_, ?_, hdiv, heW, ?_, heF, ?_⟩
  · simp [hA1E]
  · simp [hA2E]
  · simp [hA3E]
  · simp [hA4E]
  · simp [hA5E]
  · rw [heW]; exact zero_le
  · rw [heF, hA3E, hA4E, hA5E]; simp

/-- **Variance-assumption sharpness counterexample under standard Lean axioms**: for
`Λ = volume.restrict (Icc 0 1)` and `F μ = (∫ x, (√2 * 1_[0,1]) x ∂μ) - √2`, `F` is centered in
`InPoissonSobolev Λ` with `A₁ENN = A₂ENN = 0` (so the second-order Poincaré RHS is `0`), whereas
`Var[F; Λ.poissonLaw] = 2 ≠ 1` and `poissonSteinWeight Λ F = 2` a.e., giving
`eLpNorm (1 - poissonSteinWeight Λ F) 2 Λ.poissonLaw = 1 > 0`. -/
theorem exists_poisson_secondOrderPoincare_var_ne_one_counterexample_real :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := fun x ↦ Real.sqrt 2 * (Icc (0 : ℝ) 1).indicator 1 x
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, g x ∂μ) - Real.sqrt 2
    InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧
      Var[F; Λ.poissonLaw] = 2 ∧ Var[F; Λ.poissonLaw] ≠ 1 ∧
      poissonSecondOrderA1ENN Λ F = 0 ∧ poissonSecondOrderA2ENN Λ F = 0 ∧
      poissonSteinWeight Λ F =ᵐ[Λ.poissonLaw] (fun _ ↦ 2) ∧
      eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw = 1 ∧
      2 * (poissonSecondOrderA1ENN Λ F) ^ (1 / 2 : ℝ) +
          (poissonSecondOrderA2ENN Λ F) ^ (1 / 2 : ℝ) <
        eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw := by
  intro Λ g F
  have hA : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨hvol ▸ ENNReal.one_lt_top⟩
  have hg : Measurable g := measurable_const.mul (measurable_const.indicator hA)
  have hg_sq : (fun x ↦ g x ^ 2) = fun x ↦ 2 * (Icc (0 : ℝ) 1).indicator 1 x := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx]
  have h_one_int : ∫ x, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x ∂Λ = 1 := by
    simp [Λ, integral_indicator hA, Measure.restrict_restrict hA, Measure.real, hvol]
  have hg_int : ∫ x, g x ∂Λ = Real.sqrt 2 := by
    change ∫ x, Real.sqrt 2 * (Icc (0 : ℝ) 1).indicator 1 x ∂Λ = Real.sqrt 2
    rw [integral_const_mul, h_one_int, mul_one]
  have hg_sq_int : ∫ x, g x ^ 2 ∂Λ = 2 := by
    rw [hg_sq, integral_const_mul, h_one_int, mul_one]
  have hg_L2 : MemLp g 2 Λ := MemLp.of_bound hg.aestronglyMeasurable (Real.sqrt 2)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx])
  have hg_L1 : Integrable g Λ := hg_L2.integrable one_le_two
  have hF_eq : F = fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ := by simp [F, hg_int]
  have hsob := (inPoissonSobolev_integral_sub (Λ := Λ) hg hg_L1 hg_L2).1
  rw [← hF_eq] at hsob
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0 := by
    dsimp only [F]
    rw [integral_sub (show Integrable (fun μ : Measure ℝ ↦ ∫ x, g x ∂μ) Λ.poissonLaw from
        hp.integrable_integral hg hg_L1) (integrable_const _),
      show ∫ μ, (∫ x, g x ∂μ) ∂Λ.poissonLaw = ∫ x, g x ∂Λ from hp.integral_integral_eq hg hg_L1,
      hg_int, integral_const, probReal_univ, one_smul, sub_self]
  have hVar : Var[F; Λ.poissonLaw] = 2 := by
    dsimp only [F]
    rw [variance_sub_const (measurable_integral_measure hg).aestronglyMeasurable,
      show Var[fun μ : Measure ℝ ↦ ∫ x, g x ∂μ; Λ.poissonLaw] = ∫ x, g x ^ 2 ∂Λ from
        hp.variance_integral hg hg_L1 hg_L2.integrable_sq,
      hg_sq_int]
  have hA1E : poissonSecondOrderA1ENN Λ F = 0 :=
    poissonSecondOrderA1ENN_integral_sub Λ hg hg_L1 (Real.sqrt 2)
  have hA2E : poissonSecondOrderA2ENN Λ F = 0 :=
    poissonSecondOrderA2ENN_integral_sub Λ hg hg_L1 (Real.sqrt 2)
  have hw_ae : poissonSteinWeight Λ F =ᵐ[Λ.poissonLaw] fun _ ↦ 2 := by
    have hw := poissonSteinWeight_integral_sub_ae_eq (Λ := Λ) hg hg_L1 hg_L2
    rwa [← hF_eq, hg_sq_int] at hw
  have heW : eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw = 1 := by
    have hae : (fun μ ↦ 1 - poissonSteinWeight Λ F μ) =ᵐ[Λ.poissonLaw] fun _ ↦ (-1 : ℝ) :=
      hw_ae.mono fun μ hμ ↦ by dsimp only; rw [hμ]; norm_num
    rw [eLpNorm_congr_ae hae,
      eLpNorm_const (c := (-1 : ℝ)) two_ne_zero (IsProbabilityMeasure.ne_zero Λ.poissonLaw)]
    simp
  refine ⟨hsob, hF0, hVar, by norm_num [hVar], hA1E, hA2E, hw_ae, heW, ?_⟩
  rw [hA1E, hA2E, heW]
  simp

/-- **Sharpness of the unit-variance hypothesis** under standard Lean axioms: dropping
`Var[F; Λ.poissonLaw] = 1` falsifies the second-order Poincaré bound on
`eLpNorm (1 - poissonSteinWeight Λ F) 2 Λ.poissonLaw`. -/
theorem not_forall_eLpNorm_one_sub_steinWeight_le_secondOrderPoincare_without_var :
    ¬ ∀ (Λ : Measure ℝ) [SigmaFinite Λ] (F : Measure ℝ → ℝ),
      InPoissonSobolev Λ F → ∫ μ, F μ ∂Λ.poissonLaw = 0 →
        eLpNorm (fun μ ↦ 1 - poissonSteinWeight Λ F μ) 2 Λ.poissonLaw ≤
          2 * (poissonSecondOrderA1ENN Λ F) ^ (1 / 2 : ℝ) +
            (poissonSecondOrderA2ENN Λ F) ^ (1 / 2 : ℝ) := by
  intro hall
  obtain ⟨hsob, hmean, _, _, _, _, _, _, hlt⟩ :=
    exists_poisson_secondOrderPoincare_var_ne_one_counterexample_real
  exact not_le_of_gt hlt (hall _ _ hsob hmean)

end BaseCaseAndSharpness

end ProbabilityTheory
