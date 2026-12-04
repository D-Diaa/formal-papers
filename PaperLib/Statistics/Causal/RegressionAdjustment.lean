module

public import PaperLib.Statistics.Causal.FinitePopulation
public import PaperLib.Statistics.SurveySampling.MultivariateCLT

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population Limits and Variance Ordering for Causal Regression Adjustment

Limiting regression slopes, adjusted potential-outcome variances, finite-population CRE variance
identities and ordering (`v_L ≤ v_F`, `v_L ≤ v_N`), convergence of finite-population CRE
parameters, nonnegativity of limiting variances, and covariate column-space monotonicity under
standard Lean axioms. All declarations are universe-polymorphic over filter indices `ι`, finite
populations `U k`, and finite covariate indices `J` (including empty `J`).

## Main declarations

- `ProbabilityTheory.limOlsSlope`, `ProbabilityTheory.limFisherSlope`,
  `ProbabilityTheory.limAdjustedVar`, `ProbabilityTheory.limTauVar`,
  `ProbabilityTheory.limAdjustedTauVar`, `ProbabilityTheory.limCreVarNeyman`,
  `ProbabilityTheory.limCreVarFisher`, `ProbabilityTheory.limCreVarLin`: limiting slopes,
  adjusted variances, and asymptotic CRE variances, with `_def` and `@[simp]` `_apply` APIs.
- `ProbabilityTheory.finPopVar_adjustedOutcome`, `ProbabilityTheory.finPopCov_adjustedOutcome`,
  `ProbabilityTheory.finPopVar_indivTreatmentEffect_eq_limTauVar`,
  `ProbabilityTheory.finPopVar_indivTreatmentEffect_adjustedOutcome`,
  `ProbabilityTheory.finPopCreVar_eq_limCreVarNeyman`,
  `ProbabilityTheory.finPopCreVarFisher_eq_limCreVarFisher`,
  `ProbabilityTheory.finPopCreVarLin_eq_limCreVarLin`,
  `ProbabilityTheory.limAdjustedVar_limOlsSlope`,
  `ProbabilityTheory.limCreVarFisher_sub_limCreVarLin`,
  `ProbabilityTheory.limCreVarLin_le_limCreVarNeyman`,
  `ProbabilityTheory.limCreVarLin_le_limCreVarFisher`: exact finite-population representations and
  algebraic variance-ordering theorems.
- `ProbabilityTheory.tendsto_popOlsSlope`, `ProbabilityTheory.tendsto_popFisherSlope`,
  `ProbabilityTheory.tendsto_finPopCreVar`, `ProbabilityTheory.tendsto_finPopCreVarFisher`,
  `ProbabilityTheory.tendsto_finPopCreVarLin`, `ProbabilityTheory.limTauVar_nonneg_of_tendsto`,
  `ProbabilityTheory.limAdjustedTauVar_nonneg_of_tendsto`,
  `ProbabilityTheory.limCreVarNeyman_nonneg_of_tendsto`,
  `ProbabilityTheory.limCreVarFisher_nonneg_of_tendsto`,
  `ProbabilityTheory.limCreVarLin_nonneg_of_tendsto`,
  `ProbabilityTheory.limCreVarLin_le_of_colSpace_le`,
  `ProbabilityTheory.range_mulVecLin_le_iff_exists_mul`,
  `ProbabilityTheory.limCreVarLin_le_of_range_mulVecLin_le`: convergence, nonnegativity, and
  asymptotic covariate column-space monotonicity.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Limiting Population Quantities and Variance Algebra -/

section LimitingDefinitions

variable {J : Type*}

/-- Limiting OLS regression slope vector `S_xx⁻¹ *ᵥ S_xY`. -/
noncomputable def limOlsSlope [Fintype J] [DecidableEq J]
    (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) : J → ℝ :=
  S_xx⁻¹ *ᵥ S_xY

/-- Definitional formula for `ProbabilityTheory.limOlsSlope`. -/
theorem limOlsSlope_def [Fintype J] [DecidableEq J] (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) :
    limOlsSlope S_xx S_xY = S_xx⁻¹ *ᵥ S_xY := by rfl

/-- Evaluation formula for `ProbabilityTheory.limOlsSlope`. -/
@[simp] theorem limOlsSlope_apply [Fintype J] [DecidableEq J]
    (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) (j : J) :
    limOlsSlope S_xx S_xY j = (S_xx⁻¹ *ᵥ S_xY) j := by rfl

/-- Limiting Fisher additive adjustment slope `e₀ • limOlsSlope S_xx S_xY0 + e₁ • ...`. -/
noncomputable def limFisherSlope [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) : J → ℝ :=
  e₀ • limOlsSlope S_xx S_xY0 + e₁ • limOlsSlope S_xx S_xY1

/-- Definitional formula for `ProbabilityTheory.limFisherSlope`. -/
theorem limFisherSlope_def [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) :
    limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1 =
      e₀ • limOlsSlope S_xx S_xY0 + e₁ • limOlsSlope S_xx S_xY1 := by rfl

/-- Evaluation formula for `ProbabilityTheory.limFisherSlope`. -/
@[simp] theorem limFisherSlope_apply [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (j : J) :
    limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1 j =
      e₀ * limOlsSlope S_xx S_xY0 j + e₁ * limOlsSlope S_xx S_xY1 j := by rfl

/-- Limiting variance of a linearly adjusted potential outcome `Y - x ⬝ᵥ γ`. -/
def limAdjustedVar [Fintype J]
    (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) (S_YY : ℝ) (γ : J → ℝ) : ℝ :=
  S_YY - 2 * (γ ⬝ᵥ S_xY) + γ ⬝ᵥ (S_xx *ᵥ γ)

/-- Definitional formula for `ProbabilityTheory.limAdjustedVar`. -/
theorem limAdjustedVar_def [Fintype J] (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) (S_YY : ℝ) :
    limAdjustedVar S_xx S_xY S_YY =
      fun γ ↦ S_YY - 2 * (γ ⬝ᵥ S_xY) + γ ⬝ᵥ (S_xx *ᵥ γ) := by rfl

/-- Evaluation formula for `ProbabilityTheory.limAdjustedVar`. -/
@[simp] theorem limAdjustedVar_apply [Fintype J]
    (S_xx : Matrix J J ℝ) (S_xY : J → ℝ) (S_YY : ℝ) (γ : J → ℝ) :
    limAdjustedVar S_xx S_xY S_YY γ = S_YY - 2 * (γ ⬝ᵥ S_xY) + γ ⬝ᵥ (S_xx *ᵥ γ) := by rfl

/-- Limiting variance of the unit-level treatment effect `τ = Y₁ - Y₀`. -/
def limTauVar (S_Y00 S_Y11 S_Y10 : ℝ) : ℝ := S_Y11 - 2 * S_Y10 + S_Y00

/-- Definitional formula for `ProbabilityTheory.limTauVar`. -/
theorem limTauVar_def :
    limTauVar = fun S_Y00 S_Y11 S_Y10 ↦ S_Y11 - 2 * S_Y10 + S_Y00 := by rfl

/-- Evaluation formula for `ProbabilityTheory.limTauVar`. -/
@[simp] theorem limTauVar_apply (S_Y00 S_Y11 S_Y10 : ℝ) :
    limTauVar S_Y00 S_Y11 S_Y10 = S_Y11 - 2 * S_Y10 + S_Y00 := by rfl

/-- Limiting variance of the adjusted unit treatment effect `(Y₁ - x ⬝ᵥ γ₁) - (Y₀ - x ⬝ᵥ γ₀)`. -/
def limAdjustedTauVar [Fintype J]
    (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ)
    (γ₀ γ₁ : J → ℝ) : ℝ :=
  limAdjustedVar S_xx (S_xY1 - S_xY0) (limTauVar S_Y00 S_Y11 S_Y10) (γ₁ - γ₀)

/-- Definitional formula for `ProbabilityTheory.limAdjustedTauVar`. -/
theorem limAdjustedTauVar_def [Fintype J]
    (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 = fun γ₀ γ₁ ↦
      limAdjustedVar S_xx (S_xY1 - S_xY0) (limTauVar S_Y00 S_Y11 S_Y10) (γ₁ - γ₀) := by rfl

/-- Evaluation formula for `ProbabilityTheory.limAdjustedTauVar`. -/
@[simp] theorem limAdjustedTauVar_apply [Fintype J]
    (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ)
    (γ₀ γ₁ : J → ℝ) :
    limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁ =
      limAdjustedVar S_xx (S_xY1 - S_xY0) (limTauVar S_Y00 S_Y11 S_Y10) (γ₁ - γ₀) := by rfl

/-- Limiting asymptotic CRE variance of the unadjusted Neyman estimator. -/
noncomputable def limCreVarNeyman (e₀ e₁ S_Y00 S_Y11 S_Y10 : ℝ) : ℝ :=
  creAsyVar e₀ e₁ S_Y00 S_Y11 (limTauVar S_Y00 S_Y11 S_Y10)

/-- Definitional formula for `ProbabilityTheory.limCreVarNeyman`. -/
theorem limCreVarNeyman_def :
    limCreVarNeyman = fun e₀ e₁ S_Y00 S_Y11 S_Y10 ↦
      creAsyVar e₀ e₁ S_Y00 S_Y11 (limTauVar S_Y00 S_Y11 S_Y10) := by rfl

/-- Evaluation formula for `ProbabilityTheory.limCreVarNeyman`. -/
@[simp] theorem limCreVarNeyman_apply (e₀ e₁ S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarNeyman e₀ e₁ S_Y00 S_Y11 S_Y10 =
      creAsyVar e₀ e₁ S_Y00 S_Y11 (limTauVar S_Y00 S_Y11 S_Y10) := by rfl

/-- Limiting asymptotic CRE variance of the Fisher additive covariate-adjusted estimator. -/
noncomputable def limCreVarFisher [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) : ℝ :=
  let γF := limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1
  creAsyVar e₀ e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γF)
    (limAdjustedVar S_xx S_xY1 S_Y11 γF) (limTauVar S_Y00 S_Y11 S_Y10)

/-- Definitional formula for `ProbabilityTheory.limCreVarFisher`. -/
theorem limCreVarFisher_def [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) :
    limCreVarFisher e₀ e₁ S_xx S_xY0 S_xY1 = fun S_Y00 S_Y11 S_Y10 ↦
      let γF := limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1
      creAsyVar e₀ e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γF)
        (limAdjustedVar S_xx S_xY1 S_Y11 γF) (limTauVar S_Y00 S_Y11 S_Y10) := by rfl

/-- Evaluation formula for `ProbabilityTheory.limCreVarFisher`. -/
@[simp] theorem limCreVarFisher_apply [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarFisher e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 =
      creAsyVar e₀ e₁
        (limAdjustedVar S_xx S_xY0 S_Y00 (limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1))
        (limAdjustedVar S_xx S_xY1 S_Y11 (limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1))
        (limTauVar S_Y00 S_Y11 S_Y10) := by rfl

/-- Limiting asymptotic CRE variance of the Lin fully interacted covariate-adjusted estimator. -/
noncomputable def limCreVarLin [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) : ℝ :=
  let γ₀ := limOlsSlope S_xx S_xY0
  let γ₁ := limOlsSlope S_xx S_xY1
  creAsyVar e₀ e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γ₀)
    (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
    (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁)

/-- Definitional formula for `ProbabilityTheory.limCreVarLin`. -/
theorem limCreVarLin_def [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) :
    limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 = fun S_Y00 S_Y11 S_Y10 ↦
      let γ₀ := limOlsSlope S_xx S_xY0
      let γ₁ := limOlsSlope S_xx S_xY1
      creAsyVar e₀ e₁ (limAdjustedVar S_xx S_xY0 S_Y00 γ₀)
        (limAdjustedVar S_xx S_xY1 S_Y11 γ₁)
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁) := by rfl

/-- Evaluation formula for `ProbabilityTheory.limCreVarLin`. -/
@[simp] theorem limCreVarLin_apply [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (S_xx : Matrix J J ℝ) (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 =
      creAsyVar e₀ e₁
        (limAdjustedVar S_xx S_xY0 S_Y00 (limOlsSlope S_xx S_xY0))
        (limAdjustedVar S_xx S_xY1 S_Y11 (limOlsSlope S_xx S_xY1))
        (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
          (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1)) := by rfl

end LimitingDefinitions

section PopulationIdentities

private lemma finPopCov_add_right' {U : Type*} [Fintype U] (u v w : U → ℝ) :
    finPopCov u (v + w) = finPopCov u v + finPopCov u w := by
  simp only [finPopCov_apply, finPopMean_add, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finPopCov_sub_right' {U : Type*} [Fintype U] (u v w : U → ℝ) :
    finPopCov u (v - w) = finPopCov u v - finPopCov u w := by
  simp only [finPopCov_apply, finPopMean_sub, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finPopCov_smul_right' {U : Type*} [Fintype U] (c : ℝ) (u v : U → ℝ) :
    finPopCov u (c • v) = c * finPopCov u v := by
  simp only [finPopCov_apply, finPopMean_smul, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i : U, (u i - finPopMean u) * (c * v i - c * finPopMean v) =
      c * ∑ i : U, (u i - finPopMean u) * (v i - finPopMean v) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

private lemma finPopCov_sum_right' {U κ : Type*} [Fintype U] (s : Finset κ)
    (u : U → ℝ) (f : κ → U → ℝ) :
    finPopCov u (fun i ↦ ∑ k ∈ s, f k i) = ∑ k ∈ s, finPopCov u (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finPopCov_apply, finPopMean_apply]
  | insert a t ha ih =>
    rw [show (fun i ↦ ∑ k ∈ insert a t, f k i) = f a + fun i ↦ ∑ k ∈ t, f k i from
      funext fun i ↦ Finset.sum_insert ha, finPopCov_add_right', ih, Finset.sum_insert ha]

private lemma finPopCov_sub_left' {U : Type*} [Fintype U] (u v w : U → ℝ) :
    finPopCov (u - v) w = finPopCov u w - finPopCov v w := by
  rw [finPopCov_symm, finPopCov_sub_right', finPopCov_symm w u, finPopCov_symm w v]

private lemma finPopCov_sum_left' {U κ : Type*} [Fintype U] (s : Finset κ)
    (f : κ → U → ℝ) (w : U → ℝ) :
    finPopCov (fun i ↦ ∑ k ∈ s, f k i) w = ∑ k ∈ s, finPopCov (f k) w := by
  rw [finPopCov_symm, finPopCov_sum_right']
  exact Finset.sum_congr rfl fun _ _ ↦ finPopCov_symm _ _

private lemma finPopCov_smul_left' {U : Type*} [Fintype U] (c : ℝ) (u v : U → ℝ) :
    finPopCov (c • u) v = c * finPopCov u v := by
  rw [finPopCov_symm, finPopCov_smul_right', finPopCov_symm]

private lemma popOlsSlope_eq_limOlsSlope {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (x : U → (J → ℝ)) (Y : U → ℝ) :
    popOlsSlope x Y = limOlsSlope (finPopVecVar x) (fun j ↦ finPopCov (fun i ↦ x i j) Y) := by
  ext j; simp [popOlsSlope_apply, limOlsSlope_apply]

private lemma popFisherSlope_eq_limFisherSlope {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    popFisherSlope e₀ e₁ x Y₀ Y₁ = limFisherSlope e₀ e₁ (finPopVecVar x)
      (fun j ↦ finPopCov (fun i ↦ x i j) Y₀) (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) := by
  ext j; simp [popFisherSlope_apply, limFisherSlope_apply, popOlsSlope_apply, limOlsSlope_apply]

/-- Exact finite-population covariance between two linearly adjusted outcomes `Y₁ - x ⬝ᵥ γ₁` and
`Y₀ - x ⬝ᵥ γ₀`. -/
theorem finPopCov_adjustedOutcome {U J : Type*} [Fintype U] [Fintype J]
    (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) (γ₀ γ₁ : J → ℝ) :
    finPopCov (adjustedOutcome x Y₁ γ₁) (adjustedOutcome x Y₀ γ₀) =
      finPopCov Y₁ Y₀ - γ₁ ⬝ᵥ (fun j ↦ finPopCov (fun i ↦ x i j) Y₀) -
        γ₀ ⬝ᵥ (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) + γ₁ ⬝ᵥ (finPopVecVar x *ᵥ γ₀) := by
  have h1 : adjustedOutcome x Y₁ γ₁ = Y₁ - fun i ↦ ∑ j : J, γ₁ j * x i j := by
    ext i; simp only [adjustedOutcome_apply, Pi.sub_apply, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h0 : adjustedOutcome x Y₀ γ₀ = Y₀ - fun i ↦ ∑ k : J, γ₀ k * x i k := by
    ext i; simp only [adjustedOutcome_apply, Pi.sub_apply, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h0, finPopCov_sub_left', finPopCov_sub_right', finPopCov_sub_right',
    finPopCov_sum_left', finPopCov_sum_right', finPopCov_sum_left']
  have hA : ∑ j : J, finPopCov (fun i ↦ γ₁ j * x i j) Y₀ =
      γ₁ ⬝ᵥ (fun j ↦ finPopCov (fun i ↦ x i j) Y₀) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact finPopCov_smul_left' (γ₁ j) (fun i ↦ x i j) Y₀
  have hB : ∑ k : J, finPopCov Y₁ (fun i ↦ γ₀ k * x i k) =
      γ₀ ⬝ᵥ (fun k ↦ finPopCov (fun i ↦ x i k) Y₁) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (fun i ↦ γ₀ k * x i k) = γ₀ k • (fun i ↦ x i k) from rfl,
      finPopCov_smul_right', finPopCov_symm Y₁]
  have hC : ∑ j : J, finPopCov (fun i ↦ γ₁ j * x i j) (fun i ↦ ∑ k : J, γ₀ k * x i k) =
      γ₁ ⬝ᵥ (finPopVecVar x *ᵥ γ₀) := by
    simp only [dotProduct, Matrix.mulVec, finPopVecVar_apply, finPopVecCov_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (fun i ↦ γ₁ j * x i j) = γ₁ j • (fun i ↦ x i j) from rfl,
      finPopCov_smul_left', finPopCov_sum_right', Finset.mul_sum]
    have hinner : ∑ k : J, γ₁ j * finPopCov (fun i ↦ x i j) (fun i ↦ γ₀ k * x i k) =
        ∑ k : J, γ₁ j * (finPopCov (fun i ↦ x i j) (fun i ↦ x i k) * γ₀ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun i ↦ γ₀ k * x i k) = γ₀ k • (fun i ↦ x i k) from rfl,
        finPopCov_smul_right', mul_comm (γ₀ k)]
    rw [hinner, ← Finset.mul_sum]
  rw [hA, hB, hC]; ring

/-- Exact quadratic expansion of `finPopVar (adjustedOutcome x Y γ)` in terms of
`limAdjustedVar`. -/
theorem finPopVar_adjustedOutcome {U J : Type*} [Fintype U] [Fintype J]
    (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) :
    finPopVar (adjustedOutcome x Y γ) =
      limAdjustedVar (finPopVecVar x) (fun j ↦ finPopCov (fun i ↦ x i j) Y) (finPopVar Y) γ := by
  rw [← finPopCov_self, finPopCov_adjustedOutcome, finPopCov_self, limAdjustedVar_apply]; ring

/-- Exact representation of `finPopVar (indivTreatmentEffect Y₀ Y₁)` via `limTauVar`. -/
theorem finPopVar_indivTreatmentEffect_eq_limTauVar {U : Type*} [Fintype U] (Y₀ Y₁ : U → ℝ) :
    finPopVar (indivTreatmentEffect Y₀ Y₁) =
      limTauVar (finPopVar Y₀) (finPopVar Y₁) (finPopCov Y₁ Y₀) := by
  have hsub : indivTreatmentEffect Y₀ Y₁ = Y₁ - Y₀ := by
    ext i; simp [indivTreatmentEffect_apply]
  rw [← finPopCov_self, hsub, finPopCov_sub_left', finPopCov_sub_right', finPopCov_sub_right',
    finPopCov_symm Y₀ Y₁, finPopCov_self, finPopCov_self, limTauVar_apply]; ring

/-- Exact representation of `finPopVar (indivTreatmentEffect (adjustedOutcome ...) ...)` via
`limAdjustedTauVar`. -/
theorem finPopVar_indivTreatmentEffect_adjustedOutcome {U J : Type*} [Fintype U] [Fintype J]
    (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) (γ₀ γ₁ : J → ℝ) :
    finPopVar (indivTreatmentEffect (adjustedOutcome x Y₀ γ₀) (adjustedOutcome x Y₁ γ₁)) =
      limAdjustedTauVar (finPopVecVar x) (fun j ↦ finPopCov (fun i ↦ x i j) Y₀)
        (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) (finPopVar Y₀) (finPopVar Y₁)
        (finPopCov Y₁ Y₀) γ₀ γ₁ := by
  have heq : indivTreatmentEffect (adjustedOutcome x Y₀ γ₀) (adjustedOutcome x Y₁ γ₁) =
      adjustedOutcome x (indivTreatmentEffect Y₀ Y₁) (γ₁ - γ₀) := by
    ext i; simp [indivTreatmentEffect_apply, adjustedOutcome_apply, dotProduct_sub]; ring
  have hsub : indivTreatmentEffect Y₀ Y₁ = Y₁ - Y₀ := by
    ext i; simp [indivTreatmentEffect_apply]
  have hcov : (fun j ↦ finPopCov (fun i ↦ x i j) (indivTreatmentEffect Y₀ Y₁)) =
      (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) - (fun j ↦ finPopCov (fun i ↦ x i j) Y₀) := by
    ext j; rw [hsub, finPopCov_sub_right']; rfl
  rw [heq, finPopVar_adjustedOutcome, hcov, finPopVar_indivTreatmentEffect_eq_limTauVar,
    limAdjustedTauVar_apply]

/-- Exact representation of `finPopCreVar` via `limCreVarNeyman`. -/
theorem finPopCreVar_eq_limCreVarNeyman {U : Type*} [Fintype U]
    (e₀ e₁ : ℝ) (Y₀ Y₁ : U → ℝ) :
    finPopCreVar e₀ e₁ Y₀ Y₁ =
      limCreVarNeyman e₀ e₁ (finPopVar Y₀) (finPopVar Y₁) (finPopCov Y₁ Y₀) := by
  rw [finPopCreVar_apply, limCreVarNeyman_apply, finPopVar_indivTreatmentEffect_eq_limTauVar]

/-- Exact representation of `finPopCreVarFisher` via `limCreVarFisher`. -/
theorem finPopCreVarFisher_eq_limCreVarFisher {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarFisher e₀ e₁ x Y₀ Y₁ =
      limCreVarFisher e₀ e₁ (finPopVecVar x) (fun j ↦ finPopCov (fun i ↦ x i j) Y₀)
        (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) (finPopVar Y₀) (finPopVar Y₁)
        (finPopCov Y₁ Y₀) := by
  rw [finPopCreVarFisher_eq_creAsyVar, limCreVarFisher_apply,
    finPopVar_indivTreatmentEffect_eq_limTauVar, finPopVar_adjustedOutcome,
    finPopVar_adjustedOutcome, popFisherSlope_eq_limFisherSlope]

/-- Exact representation of `finPopCreVarLin` via `limCreVarLin`. -/
theorem finPopCreVarLin_eq_limCreVarLin {U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (e₀ e₁ : ℝ) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) :
    finPopCreVarLin e₀ e₁ x Y₀ Y₁ =
      limCreVarLin e₀ e₁ (finPopVecVar x) (fun j ↦ finPopCov (fun i ↦ x i j) Y₀)
        (fun j ↦ finPopCov (fun i ↦ x i j) Y₁) (finPopVar Y₀) (finPopVar Y₁)
        (finPopCov Y₁ Y₀) := by
  rw [finPopCreVarLin_eq_creAsyVar, limCreVarLin_apply, finPopVar_adjustedOutcome,
    finPopVar_adjustedOutcome]
  have heq : adjustedOutcome x (indivTreatmentEffect Y₀ Y₁)
        (popOlsSlope x Y₁ - popOlsSlope x Y₀) =
      indivTreatmentEffect (adjustedOutcome x Y₀ (popOlsSlope x Y₀))
        (adjustedOutcome x Y₁ (popOlsSlope x Y₁)) := by
    ext i; simp [indivTreatmentEffect_apply, adjustedOutcome_apply, dotProduct_sub]; ring
  rw [heq, finPopVar_indivTreatmentEffect_adjustedOutcome,
    popOlsSlope_eq_limOlsSlope, popOlsSlope_eq_limOlsSlope]

private lemma mulVec_limOlsSlope {J : Type*} [Fintype J] [DecidableEq J]
    {S_xx : Matrix J J ℝ} (hS : S_xx.PosDef) (S_xY : J → ℝ) :
    S_xx *ᵥ limOlsSlope S_xx S_xY = S_xY := by
  have hunit : IsUnit S_xx.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [limOlsSlope_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- When `S_xx.PosDef`, evaluating `limAdjustedVar` at `limOlsSlope S_xx S_xY` simplifies to
`S_YY - limOlsSlope S_xx S_xY ⬝ᵥ S_xY`. -/
theorem limAdjustedVar_limOlsSlope {J : Type*} [Fintype J] [DecidableEq J]
    {S_xx : Matrix J J ℝ} (hS : S_xx.PosDef) (S_xY : J → ℝ) (S_YY : ℝ) :
    limAdjustedVar S_xx S_xY S_YY (limOlsSlope S_xx S_xY) =
      S_YY - limOlsSlope S_xx S_xY ⬝ᵥ S_xY := by
  rw [limAdjustedVar_apply, mulVec_limOlsSlope hS S_xY]; ring

private lemma dotProduct_mulVec_symm {J : Type*} [Fintype J] {S : Matrix J J ℝ}
    (hS : Sᵀ = S) (u v : J → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, hS, Matrix.dotProduct_mulVec]

private lemma limAdjustedVar_add {J : Type*} [Fintype J] {S_xx : Matrix J J ℝ} (hS : S_xxᵀ = S_xx)
    (S_xY : J → ℝ) (S_YY : ℝ) (γ δ : J → ℝ) (hγ : S_xx *ᵥ γ = S_xY) :
    limAdjustedVar S_xx S_xY S_YY (γ + δ) =
      limAdjustedVar S_xx S_xY S_YY γ + δ ⬝ᵥ (S_xx *ᵥ δ) := by
  simp only [limAdjustedVar_apply, dotProduct_add, Matrix.mulVec_add, add_dotProduct]
  rw [dotProduct_mulVec_symm hS γ δ, hγ]; ring

/-- Exact asymptotic variance difference between Fisher and Lin regression adjustment:
`limCreVarFisher - limCreVarLin = ((e₁ - e₀)^2 / (e₀ * e₁)) * ((γ₁ - γ₀) ⬝ᵥ S_xx (γ₁ - γ₀))`. -/
theorem limCreVarFisher_sub_limCreVarLin {J : Type*} [Fintype J] [DecidableEq J]
    {e₀ e₁ : ℝ} (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0) (hsum : e₀ + e₁ = 1)
    {S_xx : Matrix J J ℝ} (hS : S_xx.PosDef)
    (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarFisher e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 -
        limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 =
      ((e₁ - e₀) ^ 2 / (e₀ * e₁)) *
        ((limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0) ⬝ᵥ
          (S_xx *ᵥ (limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0))) := by
  have hsymm : S_xxᵀ = S_xx := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  set γ₀ := limOlsSlope S_xx S_xY0
  set γ₁ := limOlsSlope S_xx S_xY1
  set γF := limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1
  have hmul0 : S_xx *ᵥ γ₀ = S_xY0 := mulVec_limOlsSlope hS S_xY0
  have hmul1 : S_xx *ᵥ γ₁ = S_xY1 := mulVec_limOlsSlope hS S_xY1
  have hF0 : γF = γ₀ + e₁ • (γ₁ - γ₀) := by
    ext j; simp only [γF, limFisherSlope_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [show e₀ = 1 - e₁ by linarith]; ring
  have hF1 : γF = γ₁ + (-e₀) • (γ₁ - γ₀) := by
    ext j; simp only [γF, limFisherSlope_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [show e₁ = 1 - e₀ by linarith]; ring
  have h0 : limAdjustedVar S_xx S_xY0 S_Y00 γF =
      limAdjustedVar S_xx S_xY0 S_Y00 γ₀ + e₁ ^ 2 * ((γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀))) := by
    rw [hF0, limAdjustedVar_add hsymm S_xY0 S_Y00 γ₀ (e₁ • (γ₁ - γ₀)) hmul0]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have h1 : limAdjustedVar S_xx S_xY1 S_Y11 γF =
      limAdjustedVar S_xx S_xY1 S_Y11 γ₁ + e₀ ^ 2 * ((γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀))) := by
    rw [hF1, limAdjustedVar_add hsymm S_xY1 S_Y11 γ₁ ((-e₀) • (γ₁ - γ₀)) hmul1]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hτ : limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁ =
      limTauVar S_Y00 S_Y11 S_Y10 - (γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀)) := by
    rw [limAdjustedTauVar_apply, limAdjustedVar_apply, Matrix.mulVec_sub, hmul1, hmul0]; ring
  rw [limCreVarFisher_apply, limCreVarLin_apply, creAsyVar_apply, creAsyVar_apply,
    show limFisherSlope e₀ e₁ S_xx S_xY0 S_xY1 = γF from rfl, h0, h1, hτ]
  have hcoeff : e₀⁻¹ * e₁ ^ 2 + e₁⁻¹ * e₀ ^ 2 - 1 = (e₁ - e₀) ^ 2 / (e₀ * e₁) := by
    field_simp [he₀, he₁]; nlinarith [sq (e₀ + e₁), hsum]
  calc _ = (e₀⁻¹ * e₁ ^ 2 + e₁⁻¹ * e₀ ^ 2 - 1) * ((γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀))) := by ring
    _ = ((e₁ - e₀) ^ 2 / (e₀ * e₁)) * ((γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀))) := by rw [hcoeff]

/-- Lin's limiting asymptotic CRE variance is never larger than Neyman's limiting variance. -/
theorem limCreVarLin_le_limCreVarNeyman {J : Type*} [Fintype J] [DecidableEq J]
    {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (hsum : e₀ + e₁ = 1)
    {S_xx : Matrix J J ℝ} (hS : S_xx.PosDef)
    (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 ≤
      limCreVarNeyman e₀ e₁ S_Y00 S_Y11 S_Y10 := by
  have hsymm : S_xxᵀ = S_xx := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  set γ₀ := limOlsSlope S_xx S_xY0
  set γ₁ := limOlsSlope S_xx S_xY1
  have hmul0 : S_xx *ᵥ γ₀ = S_xY0 := mulVec_limOlsSlope hS S_xY0
  have hmul1 : S_xx *ᵥ γ₁ = S_xY1 := mulVec_limOlsSlope hS S_xY1
  have h0 : limAdjustedVar S_xx S_xY0 S_Y00 γ₀ = S_Y00 - γ₀ ⬝ᵥ (S_xx *ᵥ γ₀) := by
    rw [limAdjustedVar_apply, hmul0]; ring
  have h1 : limAdjustedVar S_xx S_xY1 S_Y11 γ₁ = S_Y11 - γ₁ ⬝ᵥ (S_xx *ᵥ γ₁) := by
    rw [limAdjustedVar_apply, hmul1]; ring
  have hτ : limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 γ₀ γ₁ =
      limTauVar S_Y00 S_Y11 S_Y10 - (γ₁ - γ₀) ⬝ᵥ (S_xx *ᵥ (γ₁ - γ₀)) := by
    rw [limAdjustedTauVar_apply, limAdjustedVar_apply, Matrix.mulVec_sub, hmul1, hmul0]; ring
  set a := Real.sqrt (e₁ / e₀)
  set b := Real.sqrt (e₀ / e₁)
  let w : J → ℝ := a • γ₀ + b • γ₁
  have hpsd : 0 ≤ w ⬝ᵥ (S_xx *ᵥ w) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg w
  have ha2 : a ^ 2 = e₁ / e₀ := Real.sq_sqrt (div_pos he₁ he₀).le
  have hb2 : b ^ 2 = e₀ / e₁ := Real.sq_sqrt (div_pos he₀ he₁).le
  have hab : a * b = 1 := by
    rw [← Real.sqrt_mul (div_pos he₁ he₀).le,
      show (e₁ / e₀) * (e₀ / e₁) = 1 by field_simp [he₀.ne', he₁.ne'], Real.sqrt_one]
  have hw : w ⬝ᵥ (S_xx *ᵥ w) =
      (e₁ / e₀) * (γ₀ ⬝ᵥ (S_xx *ᵥ γ₀)) + 2 * (γ₀ ⬝ᵥ (S_xx *ᵥ γ₁)) +
        (e₀ / e₁) * (γ₁ ⬝ᵥ (S_xx *ᵥ γ₁)) := by
    simp only [w, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_mulVec_symm hsymm γ₁ γ₀]
    calc _ = a ^ 2 * (γ₀ ⬝ᵥ S_xx *ᵥ γ₀) + 2 * (a * b) * (γ₀ ⬝ᵥ S_xx *ᵥ γ₁) +
          b ^ 2 * (γ₁ ⬝ᵥ S_xx *ᵥ γ₁) := by ring
      _ = _ := by rw [ha2, hb2, hab]; ring
  have hdiff : limCreVarNeyman e₀ e₁ S_Y00 S_Y11 S_Y10 -
      limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 = w ⬝ᵥ (S_xx *ᵥ w) := by
    rw [limCreVarNeyman_apply, limCreVarLin_apply, creAsyVar_apply, creAsyVar_apply,
      h0, h1, hτ, hw]
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    rw [dotProduct_mulVec_symm hsymm γ₁ γ₀,
      show e₁ / e₀ = e₀⁻¹ - 1 by field_simp [he₀.ne']; linarith,
      show e₀ / e₁ = e₁⁻¹ - 1 by field_simp [he₁.ne']; linarith]; ring
  linarith

/-- Lin's limiting asymptotic CRE variance is never larger than Fisher's limiting variance. -/
theorem limCreVarLin_le_limCreVarFisher {J : Type*} [Fintype J] [DecidableEq J]
    {e₀ e₁ : ℝ} (he₀ : 0 < e₀) (he₁ : 0 < e₁) (hsum : e₀ + e₁ = 1)
    {S_xx : Matrix J J ℝ} (hS : S_xx.PosDef)
    (S_xY0 S_xY1 : J → ℝ) (S_Y00 S_Y11 S_Y10 : ℝ) :
    limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 ≤
      limCreVarFisher e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 := by
  have hsub := limCreVarFisher_sub_limCreVarLin he₀.ne' he₁.ne' hsum hS S_xY0 S_xY1
    S_Y00 S_Y11 S_Y10
  have hpsd : 0 ≤ (limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0) ⬝ᵥ
      (S_xx *ᵥ (limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0)) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg _
  have hnonneg : 0 ≤ ((e₁ - e₀) ^ 2 / (e₀ * e₁)) *
      ((limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0) ⬝ᵥ
        (S_xx *ᵥ (limOlsSlope S_xx S_xY1 - limOlsSlope S_xx S_xY0))) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos he₀ he₁).le) hpsd
  linarith

end PopulationIdentities

/-! ### 2. Population Limit Convergence, Nonnegativity, and Column-Space Monotonicity -/

section PopulationLimits

private lemma tendsto_sum_finset' {ι κ E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {l : Filter ι} {f : κ → ι → E} {b : κ → E} (s : Finset κ)
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (b a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma tendsto_dotProduct' {ι J : Type*} [Fintype J] {l : Filter ι}
    {a b : ι → J → ℝ} {a₀ b₀ : J → ℝ}
    (ha : ∀ j, Tendsto (fun k ↦ a k j) l (𝓝 (a₀ j)))
    (hb : ∀ j, Tendsto (fun k ↦ b k j) l (𝓝 (b₀ j))) :
    Tendsto (fun k ↦ a k ⬝ᵥ b k) l (𝓝 (a₀ ⬝ᵥ b₀)) :=
  tendsto_sum_finset' Finset.univ fun j _ ↦ (ha j).mul (hb j)

private lemma tendsto_mulVec' {ι J K : Type*} [Fintype K] {l : Filter ι}
    {M : ι → Matrix J K ℝ} {v : ι → K → ℝ} {M₀ : Matrix J K ℝ} {v₀ : K → ℝ}
    (hM : ∀ j m, Tendsto (fun k ↦ M k j m) l (𝓝 (M₀ j m)))
    (hv : ∀ m, Tendsto (fun k ↦ v k m) l (𝓝 (v₀ m))) (j : J) :
    Tendsto (fun k ↦ (M k *ᵥ v k) j) l (𝓝 ((M₀ *ᵥ v₀) j)) :=
  tendsto_sum_finset' Finset.univ fun m _ ↦ (hM j m).mul (hv m)

private lemma tendsto_matrix_of_entrywise {ι J K : Type*} {l : Filter ι}
    {M : ι → Matrix J K ℝ} {M₀ : Matrix J K ℝ}
    (hM : ∀ j m, Tendsto (fun k ↦ M k j m) l (𝓝 (M₀ j m))) :
    Tendsto M l (𝓝 M₀) := by
  have hpi : Tendsto (fun k (j : J) (m : K) ↦ M k j m) l (𝓝 fun (j : J) (m : K) ↦ M₀ j m) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr (hM j)
  exact (continuous_pi fun j ↦ continuous_pi fun m ↦
    (continuous_apply m).comp (continuous_apply j)).continuousAt.tendsto.comp hpi

private lemma tendsto_matrix_entry_of_tendsto {ι J K : Type*} {l : Filter ι}
    {M : ι → Matrix J K ℝ} {M₀ : Matrix J K ℝ} (hM : Tendsto M l (𝓝 M₀)) (j : J) (m : K) :
    Tendsto (fun k ↦ M k j m) l (𝓝 (M₀ j m)) :=
  (continuous_id.matrix_elem j m).continuousAt.tendsto.comp hM

/-- Convergence of finite-population OLS slope `popOlsSlope (x k) (Y k)` to
`limOlsSlope S_xx S_xY`. -/
theorem tendsto_popOlsSlope {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι}
    {x : (k : ι) → U k → (J → ℝ)} {Y : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY : J → ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y k)) l (𝓝 (S_xY j))) :
    ∀ j, Tendsto (fun k ↦ popOlsSlope (x k) (Y k) j) l (𝓝 (limOlsSlope S_xx S_xY j)) := by
  have hinv := hS_xx_pos.tendsto_inv (tendsto_matrix_of_entrywise hS_xx)
  intro j
  simp_rw [popOlsSlope_eq_limOlsSlope, limOlsSlope_apply]
  exact tendsto_mulVec' (fun r s ↦ tendsto_matrix_entry_of_tendsto hinv r s) hS_xY j

/-- Convergence of finite-population Fisher slope `popFisherSlope` to `limFisherSlope`. -/
theorem tendsto_popFisherSlope {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι}
    {e₁_seq : ι → ℝ} {e₁ : ℝ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ}
    (he₁ : Tendsto e₁_seq l (𝓝 e₁))
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j))) :
    ∀ j, Tendsto (fun k ↦ popFisherSlope (1 - e₁_seq k) (e₁_seq k) (x k) (Y₀ k) (Y₁ k) j) l
      (𝓝 (limFisherSlope (1 - e₁) e₁ S_xx S_xY0 S_xY1 j)) := by
  have hγ0 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY0
  have hγ1 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY1
  intro j
  simpa only [popFisherSlope_apply, limFisherSlope_apply] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub he₁).mul (hγ0 j)).add (he₁.mul (hγ1 j))

private lemma tendsto_limAdjustedVar' {ι J : Type*} [Fintype J] {l : Filter ι}
    {S_seq : ι → Matrix J J ℝ} {S_lim : Matrix J J ℝ}
    {c_seq : ι → J → ℝ} {c_lim : J → ℝ} {v_seq : ι → ℝ} {v_lim : ℝ}
    {γ_seq : ι → J → ℝ} {γ_lim : J → ℝ}
    (hS : ∀ j m, Tendsto (fun k ↦ S_seq k j m) l (𝓝 (S_lim j m)))
    (hc : ∀ j, Tendsto (fun k ↦ c_seq k j) l (𝓝 (c_lim j)))
    (hv : Tendsto v_seq l (𝓝 v_lim))
    (hγ : ∀ j, Tendsto (fun k ↦ γ_seq k j) l (𝓝 (γ_lim j))) :
    Tendsto (fun k ↦ limAdjustedVar (S_seq k) (c_seq k) (v_seq k) (γ_seq k)) l
      (𝓝 (limAdjustedVar S_lim c_lim v_lim γ_lim)) := by
  simp only [limAdjustedVar_apply]
  exact (hv.sub ((tendsto_dotProduct' hγ hc).const_mul 2)).add
    (tendsto_dotProduct' hγ (tendsto_mulVec' hS hγ))

private lemma tendsto_limTauVar' {ι : Type*} {l : Filter ι} {a b c : ι → ℝ} {a₀ b₀ c₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun k ↦ limTauVar (a k) (b k) (c k)) l (𝓝 (limTauVar a₀ b₀ c₀)) := by
  simp only [limTauVar_apply]; exact (hb.sub (hc.const_mul 2)).add ha

/-- Convergence of finite-population Neyman CRE variance `finPopCreVar` to `limCreVarNeyman`. -/
theorem tendsto_finPopCreVar {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {l : Filter ι} (e₀ e₁ : ℝ) {S_Y00 S_Y11 S_Y10 : ℝ} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    Tendsto (fun k ↦ finPopCreVar e₀ e₁ (Y₀ k) (Y₁ k)) l
      (𝓝 (limCreVarNeyman e₀ e₁ S_Y00 S_Y11 S_Y10)) := by
  simp_rw [finPopCreVar_eq_limCreVarNeyman, limCreVarNeyman_apply, creAsyVar_apply]
  exact ((hS_Y00.const_mul e₀⁻¹).add (hS_Y11.const_mul e₁⁻¹)).sub
    (tendsto_limTauVar' hS_Y00 hS_Y11 hS_Y10)

/-- Convergence of `finPopCreVarFisher` to `limCreVarFisher`. -/
theorem tendsto_finPopCreVarFisher {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} (e₁ : ℝ)
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    Tendsto (fun k ↦ finPopCreVarFisher (1 - e₁) e₁ (x k) (Y₀ k) (Y₁ k)) l
      (𝓝 (limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)) := by
  have hγF := tendsto_popFisherSlope (tendsto_const_nhds (x := e₁)) hS_xx_pos hS_xx hS_xY0 hS_xY1
  have hadj0 := tendsto_limAdjustedVar' hS_xx hS_xY0 hS_Y00 hγF
  have hadj1 := tendsto_limAdjustedVar' hS_xx hS_xY1 hS_Y11 hγF
  have hτ := tendsto_limTauVar' hS_Y00 hS_Y11 hS_Y10
  simp_rw [finPopCreVarFisher_eq_limCreVarFisher, limCreVarFisher_apply, creAsyVar_apply,
    ← popFisherSlope_eq_limFisherSlope]
  exact ((hadj0.const_mul (1 - e₁)⁻¹).add (hadj1.const_mul e₁⁻¹)).sub hτ

/-- Convergence of `finPopCreVarLin` to `limCreVarLin`. -/
theorem tendsto_finPopCreVarLin {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} (e₀ e₁ : ℝ)
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    Tendsto (fun k ↦ finPopCreVarLin e₀ e₁ (x k) (Y₀ k) (Y₁ k)) l
      (𝓝 (limCreVarLin e₀ e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10)) := by
  have hγ0 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY0
  have hγ1 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY1
  have hadj0 := tendsto_limAdjustedVar' hS_xx hS_xY0 hS_Y00 hγ0
  have hadj1 := tendsto_limAdjustedVar' hS_xx hS_xY1 hS_Y11 hγ1
  have hτ := tendsto_limAdjustedVar' hS_xx (fun j ↦ (hS_xY1 j).sub (hS_xY0 j))
    (tendsto_limTauVar' hS_Y00 hS_Y11 hS_Y10) (fun j ↦ (hγ1 j).sub (hγ0 j))
  simp_rw [finPopCreVarLin_eq_limCreVarLin, limCreVarLin_apply, creAsyVar_apply,
    limAdjustedTauVar_apply, ← popOlsSlope_eq_limOlsSlope]
  exact ((hadj0.const_mul e₀⁻¹).add (hadj1.const_mul e₁⁻¹)).sub hτ

/-- Nonnegativity of `limTauVar` as a limit of finite-population variances. -/
theorem limTauVar_nonneg_of_tendsto {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {l : Filter ι} [l.NeBot] {Y₀ Y₁ : (k : ι) → U k → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ limTauVar S_Y00 S_Y11 S_Y10 := by
  have hlim : Tendsto (fun k ↦ finPopVar (indivTreatmentEffect (Y₀ k) (Y₁ k))) l
      (𝓝 (limTauVar S_Y00 S_Y11 S_Y10)) := by
    simp_rw [finPopVar_indivTreatmentEffect_eq_limTauVar]
    exact tendsto_limTauVar' hS_Y00 hS_Y11 hS_Y10
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ finPopVar_nonneg _)

/-- Nonnegativity of `limAdjustedTauVar` as a limit of adjusted treatment-effect variances. -/
theorem limAdjustedTauVar_nonneg_of_tendsto {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} [l.NeBot]
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
      (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1) := by
  have hγ0 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY0
  have hγ1 := tendsto_popOlsSlope hS_xx_pos hS_xx hS_xY1
  have hlim : Tendsto (fun k ↦ finPopVar (indivTreatmentEffect
      (adjustedOutcome (x k) (Y₀ k) (popOlsSlope (x k) (Y₀ k)))
      (adjustedOutcome (x k) (Y₁ k) (popOlsSlope (x k) (Y₁ k))))) l
      (𝓝 (limAdjustedTauVar S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10
        (limOlsSlope S_xx S_xY0) (limOlsSlope S_xx S_xY1))) := by
    simp_rw [finPopVar_indivTreatmentEffect_adjustedOutcome, limAdjustedTauVar_apply]
    exact tendsto_limAdjustedVar' hS_xx (fun j ↦ (hS_xY1 j).sub (hS_xY0 j))
      (tendsto_limTauVar' hS_Y00 hS_Y11 hS_Y10) (fun j ↦ (hγ1 j).sub (hγ0 j))
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ finPopVar_nonneg _)

/-- Nonnegativity of `limCreVarNeyman` as a limit of finite-population CRE variances. -/
theorem limCreVarNeyman_nonneg_of_tendsto {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {l : Filter ι} [l.NeBot] {e₁ S_Y00 S_Y11 S_Y10 : ℝ}
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1) {Y₀ Y₁ : (k : ι) → U k → ℝ}
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ limCreVarNeyman (1 - e₁) e₁ S_Y00 S_Y11 S_Y10 := by
  refine ge_of_tendsto (tendsto_finPopCreVar (1 - e₁) e₁ hS_Y00 hS_Y11 hS_Y10) ?_
  refine Eventually.of_forall fun k ↦ ?_
  rw [finPopCreVar_eq_finPopVar_weighted (sub_pos.mpr he₁1) he₁0 (by ring)]
  exact finPopVar_nonneg _

/-- Nonnegativity of `limCreVarFisher` as a limit of Fisher finite-population CRE variances. -/
theorem limCreVarFisher_nonneg_of_tendsto {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} [l.NeBot]
    {e₁ : ℝ} (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ limCreVarFisher (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 := by
  refine ge_of_tendsto (tendsto_finPopCreVarFisher e₁ hS_xx_pos hS_xx hS_xY0 hS_xY1
    hS_Y00 hS_Y11 hS_Y10) (Eventually.of_forall fun k ↦ ?_)
  rw [finPopCreVarFisher_apply,
    finPopCreVar_eq_finPopVar_weighted (sub_pos.mpr he₁1) he₁0 (by ring)]
  exact finPopVar_nonneg _

/-- Nonnegativity of `limCreVarLin` as a limit of Lin finite-population CRE variances. -/
theorem limCreVarLin_nonneg_of_tendsto {ι J : Type*} [Fintype J] [DecidableEq J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {l : Filter ι} [l.NeBot]
    {e₁ : ℝ} (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_xx : Matrix J J ℝ} {S_xY0 S_xY1 : J → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_xx_pos : S_xx.PosDef)
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    0 ≤ limCreVarLin (1 - e₁) e₁ S_xx S_xY0 S_xY1 S_Y00 S_Y11 S_Y10 := by
  refine ge_of_tendsto (tendsto_finPopCreVarLin (1 - e₁) e₁ hS_xx_pos hS_xx hS_xY0 hS_xY1
    hS_Y00 hS_Y11 hS_Y10) (Eventually.of_forall fun k ↦ ?_)
  rw [finPopCreVarLin_apply, finPopCreVar_eq_finPopVar_weighted (sub_pos.mpr he₁1) he₁0 (by ring)]
  exact finPopVar_nonneg _

/-- Asymptotic covariate column-space monotonicity of Lin's CRE variance. -/
theorem limCreVarLin_le_of_colSpace_le {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    {l : Filter ι} [l.NeBot] {e₁ : ℝ} (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    {a : (k : ι) → U k → (J₁ → ℝ)} {b : (k : ι) → U k → (J₂ → ℝ)}
    {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_aa : Matrix J₁ J₁ ℝ} {S_bb : Matrix J₂ J₂ ℝ}
    {S_aY0 S_aY1 : J₁ → ℝ} {S_bY0 S_bY1 : J₂ → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_aa_pos : S_aa.PosDef) (hS_bb_pos : S_bb.PosDef)
    (hcol : ∀ᶠ k in l, ∃ (α : J₁ → ℝ) (C : Matrix J₂ J₁ ℝ),
      ∀ i j, a k i j = α j + ∑ m : J₂, b k i m * C m j)
    (hS_aa : ∀ j m, Tendsto (fun k ↦ finPopVecVar (a k) j m) l (𝓝 (S_aa j m)))
    (hS_bb : ∀ j m, Tendsto (fun k ↦ finPopVecVar (b k) j m) l (𝓝 (S_bb j m)))
    (hS_aY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ a k i j) (Y₀ k)) l (𝓝 (S_aY0 j)))
    (hS_aY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ a k i j) (Y₁ k)) l (𝓝 (S_aY1 j)))
    (hS_bY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ b k i j) (Y₀ k)) l (𝓝 (S_bY0 j)))
    (hS_bY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ b k i j) (Y₁ k)) l (𝓝 (S_bY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    limCreVarLin (1 - e₁) e₁ S_bb S_bY0 S_bY1 S_Y00 S_Y11 S_Y10 ≤
      limCreVarLin (1 - e₁) e₁ S_aa S_aY0 S_aY1 S_Y00 S_Y11 S_Y10 := by
  have he₀ : 0 < 1 - e₁ := sub_pos.mpr he₁1
  have hunit_b : ∀ᶠ k in l, IsUnit (finPopVecVar (b k)).det := by
    filter_upwards [hS_bb_pos.eventually_isUnit (tendsto_matrix_of_entrywise hS_bb)] with k hk
    exact (Matrix.isUnit_iff_isUnit_det _).mp hk
  have hle : ∀ᶠ k in l,
      finPopCreVarLin (1 - e₁) e₁ (b k) (Y₀ k) (Y₁ k) ≤
        finPopCreVarLin (1 - e₁) e₁ (a k) (Y₀ k) (Y₁ k) := by
    filter_upwards [hunit_b, hcol] with k hdet_b hcol_k
    exact finPopCreVarLin_le_of_colSpace_le he₀ he₁0 (by ring) hdet_b hcol_k (Y₀ k) (Y₁ k)
  exact le_of_tendsto_of_tendsto
    (tendsto_finPopCreVarLin (1 - e₁) e₁ hS_bb_pos hS_bb hS_bY0 hS_bY1 hS_Y00 hS_Y11 hS_Y10)
    (tendsto_finPopCreVarLin (1 - e₁) e₁ hS_aa_pos hS_aa hS_aY0 hS_aY1 hS_Y00 hS_Y11 hS_Y10) hle

/-- Column-space inclusion `LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin` is
equivalent to the existence of a right-factor matrix `C` with `A = B * C`. -/
theorem range_mulVecLin_le_iff_exists_mul {U J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (A : Matrix U J₁ ℝ) (B : Matrix U J₂ ℝ) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin ↔
      ∃ C : Matrix J₂ J₁ ℝ, ∀ i j, A i j = ∑ m : J₂, B i m * C m j := by
  classical
  constructor
  · intro hrange
    have hcol : ∀ j : J₁, ∃ c : J₂ → ℝ, B.mulVecLin c = A.mulVecLin (Pi.single j 1) :=
      fun j ↦ hrange ⟨Pi.single j 1, rfl⟩
    choose C hC using hcol
    refine ⟨Matrix.of fun m j ↦ C j m, fun i j ↦ ?_⟩
    have hi := congrFun (hC j) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    exact hi.symm
  · rintro ⟨C, hC⟩ _ ⟨v, rfl⟩
    refine ⟨C *ᵥ v, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    calc ∑ m : J₂, B i m * ∑ j : J₁, C m j * v j
        = ∑ m : J₂, ∑ j : J₁, (B i m * C m j) * v j := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : J₁, ∑ m : J₂, (B i m * C m j) * v j := Finset.sum_comm
      _ = ∑ j : J₁, A i j * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, ← hC i j]

/-- Asymptotic covariate column-space monotonicity phrased via `LinearMap.range` of the
row-covariate matrices `Matrix.of (a k)` and `Matrix.of (b k)`. -/
theorem limCreVarLin_le_of_range_mulVecLin_le {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    {l : Filter ι} [l.NeBot] {e₁ : ℝ} (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    {a : (k : ι) → U k → (J₁ → ℝ)} {b : (k : ι) → U k → (J₂ → ℝ)}
    {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {S_aa : Matrix J₁ J₁ ℝ} {S_bb : Matrix J₂ J₂ ℝ}
    {S_aY0 S_aY1 : J₁ → ℝ} {S_bY0 S_bY1 : J₂ → ℝ} {S_Y00 S_Y11 S_Y10 : ℝ}
    (hS_aa_pos : S_aa.PosDef) (hS_bb_pos : S_bb.PosDef)
    (hrange : ∀ᶠ k in l,
      LinearMap.range (Matrix.of (a k)).mulVecLin ≤ LinearMap.range (Matrix.of (b k)).mulVecLin)
    (hS_aa : ∀ j m, Tendsto (fun k ↦ finPopVecVar (a k) j m) l (𝓝 (S_aa j m)))
    (hS_bb : ∀ j m, Tendsto (fun k ↦ finPopVecVar (b k) j m) l (𝓝 (S_bb j m)))
    (hS_aY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ a k i j) (Y₀ k)) l (𝓝 (S_aY0 j)))
    (hS_aY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ a k i j) (Y₁ k)) l (𝓝 (S_aY1 j)))
    (hS_bY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ b k i j) (Y₀ k)) l (𝓝 (S_bY0 j)))
    (hS_bY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ b k i j) (Y₁ k)) l (𝓝 (S_bY1 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hS_Y10 : Tendsto (fun k ↦ finPopCov (Y₁ k) (Y₀ k)) l (𝓝 S_Y10)) :
    limCreVarLin (1 - e₁) e₁ S_bb S_bY0 S_bY1 S_Y00 S_Y11 S_Y10 ≤
      limCreVarLin (1 - e₁) e₁ S_aa S_aY0 S_aY1 S_Y00 S_Y11 S_Y10 := by
  have hcol : ∀ᶠ k in l, ∃ (α : J₁ → ℝ) (C : Matrix J₂ J₁ ℝ),
      ∀ i j, a k i j = α j + ∑ m : J₂, b k i m * C m j := by
    filter_upwards [hrange] with k hk
    rcases (range_mulVecLin_le_iff_exists_mul (Matrix.of (a k)) (Matrix.of (b k))).mp hk with
      ⟨C, hC⟩
    exact ⟨0, C, fun i j ↦ by simpa using hC i j⟩
  exact limCreVarLin_le_of_colSpace_le he₁0 he₁1 hS_aa_pos hS_bb_pos hcol
    hS_aa hS_bb hS_aY0 hS_aY1 hS_bY0 hS_bY1 hS_Y00 hS_Y11 hS_Y10

end PopulationLimits

end ProbabilityTheory


