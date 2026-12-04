module

public import PaperLib.InformationTheory.ChannelCapacity.MacCommonMessage
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Densities, Variances, and Chebyshev Concentration for the Two-User DM-MAC

Single-letter conditional and output marginal probability mass functions, information densities in
nats, information variances, single-letter mutual-information and conditional-mutual-information
expectation identities, $n$-letter block superposition joint distributions, block information
densities, block mean and variance identities, and Chebyshev concentration bounds for the two-user
discrete memoryless multiple-access channel (DM-MAC) with a common message (under standard Lean
axioms).

## Main declarations

- Marginals: `macCondYGivenV₁`, `macCondYGivenV₂`, `macCondYGivenV`, `macOutputPMF`.
- Single-letter densities & variances: `macInfoDensity₁/₂/₁₂/₀₁₂`, `macInfoVariance₁/₂/₁₂/₀₁₂`.
- Single-letter expectations: `sum_macCommonJointPMF_mul_macInfoDensity₁/₂/₁₂/₀₁₂`.
- Block laws & Chebyshev bounds: `macCommonBlockJointPMF`, `macBlockInfoDensity₁/₂/₁₂/₀₁₂`,
  `chebyshev_macBlockInfoDensity₁/₂/₁₂/₀₁₂`, `chebyshev_not_macThreshold₁/₂/₁₂/₀₁₂`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Single-letter conditional and marginal PMFs -/

section MarginalPMFs

variable {V₀ X₁ X₂ Y : Type*}

/-- Conditional output law `p_{Y | X₁, V}(y | x₁, v) = ∑ x₂, p₂(x₂ | v) W(y | x₁, x₂)`. -/
@[expose] def macCondYGivenV₁ (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₁ : X₁) : PMF Y := (p₂ v).bind fun x₂ ↦ W (x₁, x₂)

/-- Definitional unfolding of `macCondYGivenV₁`. -/
lemma macCondYGivenV₁_def (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₁ : X₁) : macCondYGivenV₁ p₂ W v x₁ = (p₂ v).bind fun x₂ ↦ W (x₁, x₂) := rfl

/-- Real-valued finite-sum formula for `(macCondYGivenV₁ p₂ W v x₁ y).toReal`. -/
theorem toReal_macCondYGivenV₁ [Fintype X₂] (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₁ : X₁) (y : Y) :
    (macCondYGivenV₁ p₂ W v x₁ y).toReal =
      ∑ x₂ : X₂, (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal := by
  rw [macCondYGivenV₁_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ((p₂ v).apply_ne_top _) ((W _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Conditional output law `p_{Y | X₂, V}(y | x₂, v) = ∑ x₁, p₁(x₁ | v) W(y | x₁, x₂)`. -/
@[expose] def macCondYGivenV₂ (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₂ : X₂) : PMF Y := (p₁ v).bind fun x₁ ↦ W (x₁, x₂)

/-- Definitional unfolding of `macCondYGivenV₂`. -/
lemma macCondYGivenV₂_def (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₂ : X₂) : macCondYGivenV₂ p₁ W v x₂ = (p₁ v).bind fun x₁ ↦ W (x₁, x₂) := rfl

/-- Real-valued finite-sum formula for `(macCondYGivenV₂ p₁ W v x₂ y).toReal`. -/
theorem toReal_macCondYGivenV₂ [Fintype X₁] (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : V₀) (x₂ : X₂) (y : Y) :
    (macCondYGivenV₂ p₁ W v x₂ y).toReal =
      ∑ x₁ : X₁, (p₁ v x₁).toReal * (W (x₁, x₂) y).toReal := by
  rw [macCondYGivenV₂_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ((p₁ v).apply_ne_top _) ((W _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Conditional output law `p_{Y | V}(y | v) = ∑ x₁ x₂, p₁(x₁ | v) p₂(x₂ | v) W(y | x₁, x₂)`. -/
@[expose] def macCondYGivenV (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (v : V₀) : PMF Y :=
  (p₁ v).bind fun x₁ ↦ (p₂ v).bind fun x₂ ↦ W (x₁, x₂)

/-- Definitional unfolding of `macCondYGivenV`. -/
lemma macCondYGivenV_def (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (v : V₀) :
    macCondYGivenV p₁ p₂ W v = (p₁ v).bind fun x₁ ↦ (p₂ v).bind fun x₂ ↦ W (x₁, x₂) := rfl

/-- Real-valued finite-sum formula for `(macCondYGivenV p₁ p₂ W v y).toReal`. -/
theorem toReal_macCondYGivenV [Fintype X₁] [Fintype X₂] (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (v : V₀) (y : Y) :
    (macCondYGivenV p₁ p₂ W v y).toReal =
      ∑ x₁ : X₁, ∑ x₂ : X₂, (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal := by
  rw [macCondYGivenV_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ((p₁ v).apply_ne_top _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [ENNReal.toReal_mul, show ((p₂ v).bind fun x₂ ↦ W (x₁, x₂)) y =
      macCondYGivenV₁ p₂ W v x₁ y from rfl, toReal_macCondYGivenV₁, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Marginal output law `p_Y(y) = ∑ v, p₀(v) p_{Y | V}(y | v)` induced by `(p₀, p₁, p₂, W)`. -/
@[expose] def macOutputPMF (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : PMF Y := p₀.bind fun v ↦ macCondYGivenV p₁ p₂ W v

/-- Definitional unfolding of `macOutputPMF`. -/
lemma macOutputPMF_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    macOutputPMF p₀ p₁ p₂ W = p₀.bind fun v ↦ macCondYGivenV p₁ p₂ W v := rfl

/-- Real-valued finite-sum formula for `(macOutputPMF p₀ p₁ p₂ W y).toReal`. -/
theorem toReal_macOutputPMF [Fintype V₀] (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (y : Y) :
    (macOutputPMF p₀ p₁ p₂ W y).toReal =
      ∑ v : V₀, (p₀ v).toReal * (macCondYGivenV p₁ p₂ W v y).toReal := by
  rw [macOutputPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (p₀.apply_ne_top _) ((macCondYGivenV _ _ _ _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Real-valued pointwise formula for `(macCommonJointPMF p₀ p₁ p₂ W z).toReal`. -/
theorem toReal_macCommonJointPMF (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (z : V₀ × X₁ × X₂ × Y) :
    (macCommonJointPMF p₀ p₁ p₂ W z).toReal =
      (p₀ z.1).toReal * (p₁ z.1 z.2.1).toReal *
        (p₂ z.1 z.2.2.1).toReal * (W (z.2.1, z.2.2.1) z.2.2.2).toReal := by
  rcases z with ⟨v, x₁, x₂, y⟩; simp only [macCommonJointPMF_apply, ENNReal.toReal_mul]

private lemma pos_macCondYGivenV₂ [Finite X₁] {p₁ : V₀ → PMF X₁} {W : DiscreteChannel (X₁ × X₂) Y}
    {v : V₀} {x₁ : X₁} {x₂ : X₂} {y : Y}
    (hp₁ : 0 < (p₁ v x₁).toReal) (hw : 0 < (W (x₁, x₂) y).toReal) :
    0 < (macCondYGivenV₂ p₁ W v x₂ y).toReal := by
  have := Fintype.ofFinite X₁; rw [toReal_macCondYGivenV₂]
  exact lt_of_lt_of_le (mul_pos hp₁ hw) (Finset.single_le_sum
    (f := fun x₁' : X₁ ↦ (p₁ v x₁').toReal * (W (x₁', x₂) y).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₁))

private lemma pos_macCondYGivenV₁ [Finite X₂] {p₂ : V₀ → PMF X₂} {W : DiscreteChannel (X₁ × X₂) Y}
    {v : V₀} {x₁ : X₁} {x₂ : X₂} {y : Y}
    (hp₂ : 0 < (p₂ v x₂).toReal) (hw : 0 < (W (x₁, x₂) y).toReal) :
    0 < (macCondYGivenV₁ p₂ W v x₁ y).toReal := by
  have := Fintype.ofFinite X₂; rw [toReal_macCondYGivenV₁]
  exact lt_of_lt_of_le (mul_pos hp₂ hw) (Finset.single_le_sum
    (f := fun x₂' : X₂ ↦ (p₂ v x₂').toReal * (W (x₁, x₂') y).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x₂))

private lemma pos_macCondYGivenV [Finite X₁] [Finite X₂] {p₁ : V₀ → PMF X₁} {p₂ : V₀ → PMF X₂}
    {W : DiscreteChannel (X₁ × X₂) Y} {v : V₀} {x₁ : X₁} {x₂ : X₂} {y : Y}
    (hp₁ : 0 < (p₁ v x₁).toReal) (hp₂ : 0 < (p₂ v x₂).toReal) (hw : 0 < (W (x₁, x₂) y).toReal) :
    0 < (macCondYGivenV p₁ p₂ W v y).toReal := by
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite X₂; rw [toReal_macCondYGivenV]
  refine lt_of_lt_of_le (mul_pos (mul_pos hp₁ hp₂) hw) ?_
  refine (Finset.single_le_sum (f := fun x₂' : X₂ ↦
    (p₁ v x₁).toReal * (p₂ v x₂').toReal * (W (x₁, x₂') y).toReal)
    (fun _ _ ↦ by positivity) (Finset.mem_univ x₂)).trans ?_
  exact Finset.single_le_sum (f := fun x₁' : X₁ ↦ ∑ x₂' : X₂,
    (p₁ v x₁').toReal * (p₂ v x₂').toReal * (W (x₁', x₂') y).toReal)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ x₁)

private lemma sum_mac_condYGivenV [Fintype X₁] [Fintype X₂] [Fintype Y] (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (v : V₀) (h : Y → ℝ) :
    (∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
      (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal * h y) =
      ∑ y : Y, (p₀ v).toReal * (macCondYGivenV p₁ p₂ W v y).toReal * h y := by
  conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_macCondYGivenV, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end MarginalPMFs

/-! ### Single-letter information densities and variances -/

section InfoDensitiesAndVariances

variable {V₀ X₁ X₂ Y : Type*}

/-- Information density `log(W(y | x₁, x₂) / p_{Y | X₂, V}(y | x₂, v))` (in nats). -/
@[expose] def macInfoDensity₁ (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : V₀ × X₁ × X₂ × Y) : ℝ :=
  Real.log ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macCondYGivenV₂ p₁ W z.1 z.2.2.1 z.2.2.2).toReal)

/-- Definitional unfolding of `macInfoDensity₁`. -/
lemma macInfoDensity₁_def (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : V₀ × X₁ × X₂ × Y) : macInfoDensity₁ p₁ W z = Real.log
      ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macCondYGivenV₂ p₁ W z.1 z.2.2.1 z.2.2.2).toReal) :=
  rfl

/-- Information density `log(W(y | x₁, x₂) / p_{Y | X₁, V}(y | x₁, v))` (in nats). -/
@[expose] def macInfoDensity₂ (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : V₀ × X₁ × X₂ × Y) : ℝ :=
  Real.log ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macCondYGivenV₁ p₂ W z.1 z.2.1 z.2.2.2).toReal)

/-- Definitional unfolding of `macInfoDensity₂`. -/
lemma macInfoDensity₂_def (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : V₀ × X₁ × X₂ × Y) : macInfoDensity₂ p₂ W z = Real.log
      ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macCondYGivenV₁ p₂ W z.1 z.2.1 z.2.2.2).toReal) :=
  rfl

/-- Information density `log(W(y | x₁, x₂) / p_{Y | V}(y | v))` (in nats). -/
@[expose] def macInfoDensity₁₂ (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (z : V₀ × X₁ × X₂ × Y) : ℝ :=
  Real.log ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macCondYGivenV p₁ p₂ W z.1 z.2.2.2).toReal)

/-- Definitional unfolding of `macInfoDensity₁₂`. -/
lemma macInfoDensity₁₂_def (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (z : V₀ × X₁ × X₂ × Y) : macInfoDensity₁₂ p₁ p₂ W z =
      Real.log ((W (z.2.1,
        z.2.2.1) z.2.2.2).toReal / (macCondYGivenV p₁ p₂ W z.1 z.2.2.2).toReal) :=
  rfl

/-- Information density `log(W(y | x₁, x₂) / p_Y(y))` (in nats). -/
@[expose] def macInfoDensity₀₁₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (z : V₀ × X₁ × X₂ × Y) : ℝ :=
  Real.log ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macOutputPMF p₀ p₁ p₂ W z.2.2.2).toReal)

/-- Definitional unfolding of `macInfoDensity₀₁₂`. -/
lemma macInfoDensity₀₁₂_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (z : V₀ × X₁ × X₂ × Y) : macInfoDensity₀₁₂ p₀ p₁ p₂ W z =
      Real.log ((W (z.2.1, z.2.2.1) z.2.2.2).toReal / (macOutputPMF p₀ p₁ p₂ W z.2.2.2).toReal) :=
  rfl

section Variances

variable [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Single-letter variance of `macInfoDensity₁ p₁ W` under `macCommonJointPMF p₀ p₁ p₂ W`. -/
@[expose] def macInfoVariance₁ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : ℝ :=
  ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
    (macInfoDensity₁ p₁ W z - ∑ w : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₁ p₁ W w) ^ 2

/-- Definitional unfolding of `macInfoVariance₁`. -/
lemma macInfoVariance₁_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : macInfoVariance₁ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₁ p₁ W z - ∑ w : V₀ × X₁ × X₂ × Y,
          (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₁ p₁ W w) ^ 2 := rfl

/-- Nonnegativity of `macInfoVariance₁`. -/
theorem macInfoVariance₁_nonneg (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : 0 ≤ macInfoVariance₁ p₀ p₁ p₂ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter variance of `macInfoDensity₂ p₂ W` under `macCommonJointPMF p₀ p₁ p₂ W`. -/
@[expose] def macInfoVariance₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : ℝ :=
  ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
    (macInfoDensity₂ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₂ p₂ W w) ^ 2

/-- Definitional unfolding of `macInfoVariance₂`. -/
lemma macInfoVariance₂_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : macInfoVariance₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₂ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
          (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₂ p₂ W w) ^ 2 := rfl

/-- Nonnegativity of `macInfoVariance₂`. -/
theorem macInfoVariance₂_nonneg (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : 0 ≤ macInfoVariance₂ p₀ p₁ p₂ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter variance of `macInfoDensity₁₂ p₁ p₂ W` under `macCommonJointPMF p₀ p₁ p₂ W`. -/
@[expose] def macInfoVariance₁₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : ℝ :=
  ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
    (macInfoDensity₁₂ p₁ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₁₂ p₁ p₂ W w) ^ 2

/-- Definitional unfolding of `macInfoVariance₁₂`. -/
lemma macInfoVariance₁₂_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : macInfoVariance₁₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₁₂ p₁ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
          (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₁₂ p₁ p₂ W w) ^ 2 := rfl

/-- Nonnegativity of `macInfoVariance₁₂`. -/
theorem macInfoVariance₁₂_nonneg (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : 0 ≤ macInfoVariance₁₂ p₀ p₁ p₂ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter variance of `macInfoDensity₀₁₂ p₀ p₁ p₂ W` under `macCommonJointPMF`. -/
@[expose] def macInfoVariance₀₁₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : ℝ :=
  ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
    (macInfoDensity₀₁₂ p₀ p₁ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₀₁₂ p₀ p₁ p₂ W w) ^ 2

/-- Definitional unfolding of `macInfoVariance₀₁₂`. -/
lemma macInfoVariance₀₁₂_def (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : macInfoVariance₀₁₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₀₁₂ p₀ p₁ p₂ W z - ∑ w : V₀ × X₁ × X₂ × Y,
          (macCommonJointPMF p₀ p₁ p₂ W w).toReal * macInfoDensity₀₁₂ p₀ p₁ p₂ W w) ^ 2 := rfl

/-- Nonnegativity of `macInfoVariance₀₁₂`. -/
theorem macInfoVariance₀₁₂_nonneg (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) : 0 ≤ macInfoVariance₀₁₂ p₀ p₁ p₂ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end Variances

end InfoDensitiesAndVariances

/-! ### Single-letter expectation identities -/

section SingleLetterExpectations

variable {V₀ X₁ X₂ Y : Type*} [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
  [MeasurableSpace V₀] [MeasurableSingletonClass V₀]
  [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma map_real_singleton_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β] (p : PMF α) {f : α → β} (hf : Measurable f) (b : β) :
    (p.toMeasure.map f).real {b} = ∑ a : α, if f a = b then (p a).toReal else 0 := by
  classical
  rw [Measure.real, Measure.map_apply hf (measurableSet_singleton b),
    PMF.toMeasure_apply_fintype, ENNReal.toReal_sum fun a _ ↦
      by by_cases h : a ∈ f ⁻¹' {b} <;> simp [h, p.apply_ne_top]]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h : f a = b <;> simp [h]

private lemma map_real_singleton_eq_sum_of_unique {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) {f : α → β} (hf : Measurable f) (a₀ : α) {b : β}
    (h₀ : f a₀ = b) (huniq : ∀ a, f a = b → a = a₀) :
    (p.toMeasure.map f).real {b} = (p a₀).toReal := by
  classical
  have := Fintype.ofFinite α
  rw [map_real_singleton_eq_sum p hf b, Finset.sum_eq_single a₀]
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h h₀)
  · intro a _ hne; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (huniq a h))
  · intro h; exact False.elim (h (Finset.mem_univ a₀))

private lemma sum_ite_ne_zero {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    {g : α → ℝ} (h : ∀ a, P a → False) : (∑ a : α, if P a then g a else 0) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun ha ↦ False.elim (h a ha)

private lemma sum_eq_single_univ {α : Type*} [Fintype α] {f : α → ℝ} (a₀ : α)
    (h : ∀ a ≠ a₀, f a = 0) : (∑ a : α, f a) = f a₀ :=
  Finset.sum_eq_single a₀ (fun a _ ha ↦ h a ha) fun hm ↦ False.elim (hm (Finset.mem_univ _))

private lemma mul_log_div_eq_neg_log {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    c * q * Real.log (c / (c * q)) = c * q * (-Real.log q) := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos; · rw [← hc0]; simp
  rcases eq_or_lt_of_le hq with hq0 | hqpos; · rw [← hq0]; simp
  rw [div_mul_eq_div_div, div_self hcpos.ne', one_div, Real.log_inv]

private lemma condEntropy_Y_given_X1X2V (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) (fun z ↦ ((z.2.1, z.2.2.1), z.1)) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal *
          Real.negMulLog (W (x₁, x₂) y).toReal := by
  intro μ; classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.2, ((z.2.1, z.2.2.1), z.1))) :=
    by fun_prop
  have hmeas2 : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ ((z.2.1, z.2.2.1), z.1)) := by fun_prop
  have hsnd : (μ.map fun z ↦ (z.2.2.2, ((z.2.1, z.2.2.1), z.1))).snd =
      μ.map fun z ↦ ((z.2.1, z.2.2.1), z.1) := by
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]; rfl
  rw [hsnd, Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x₁ _ ↦
    Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hjoint : (μ.map fun z ↦ (z.2.2.2, ((z.2.1, z.2.2.1), z.1))).real {(y, ((x₁, x₂), v))} =
      (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal := by
    rw [map_real_singleton_eq_sum_of_unique _ hmeas (v, x₁, x₂, y) rfl
      fun ⟨_, _, _, _⟩ h ↦ by cases h; rfl, toReal_macCommonJointPMF]
  have hmarg : (μ.map fun z ↦ ((z.2.1, z.2.2.1), z.1)).real {((x₁, x₂), v)} =
      (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas2, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₁ fun x₁' hx₁' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₁' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₂ fun x₂' hx₂' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₂' (by cases h; rfl)]
    simp only [↓reduceIte, toReal_macCommonJointPMF, ← Finset.mul_sum,
      (W (x₁, x₂)).sum_toReal_eq_one, mul_one]
  rw [hjoint, hmarg, mul_log_div_eq_neg_log (by positivity) ENNReal.toReal_nonneg,
    Real.negMulLog_def]; ring

private lemma condEntropy_Y_given_X2V (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal *
          (-Real.log (macCondYGivenV₂ p₁ W v x₂ y).toReal) := by
  intro μ; classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.2, (z.2.2.1, z.1))) := by fun_prop
  have hmeas2 : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.1, z.1)) := by fun_prop
  have hsnd : (μ.map fun z ↦ (z.2.2.2, (z.2.2.1, z.1))).snd = μ.map fun z ↦ (z.2.2.1, z.1) := by
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]; rfl
  rw [hsnd, Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := X₁))]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := X₁))]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hjoint : (μ.map fun z ↦ (z.2.2.2, (z.2.2.1, z.1))).real {(y, (x₂, v))} =
      (p₀ v).toReal * (p₂ v x₂).toReal * (macCondYGivenV₂ p₁ W v x₂ y).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, toReal_macCondYGivenV₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₂ fun x₂' hx₂' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₂' (by cases h; rfl)]
    rw [sum_eq_single_univ y fun y' hy' ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hy' (by cases h; rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), toReal_macCommonJointPMF]; ring
  have hmarg : (μ.map fun z ↦ (z.2.2.1, z.1)).real {(x₂, v)} =
      (p₀ v).toReal * (p₂ v x₂).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas2, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x₁ : X₁, (∑ p : X₂ × Y, if (p.1, v) = (x₂, v) then
          (macCommonJointPMF p₀ p₁ p₂ W (v, x₁, p)).toReal else 0) =
          (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal := fun x₁ ↦ by
      rw [Fintype.sum_prod_type, sum_eq_single_univ x₂ fun x₂' hx₂' ↦
        by apply sum_ite_ne_zero; intro _ h; exact hx₂' (by cases h; rfl)]
      simp only [↓reduceIte, toReal_macCommonJointPMF, ← Finset.mul_sum,
        (W (x₁, x₂)).sum_toReal_eq_one, mul_one]
    simp_rw [h1]
    have hfac : ∀ x₁ : X₁, (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal =
        (p₁ v x₁).toReal * ((p₀ v).toReal * (p₂ v x₂).toReal) := fun _ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, (p₁ v).sum_toReal_eq_one, one_mul]
  rw [hjoint, hmarg]
  have hrhs : (∑ x₁ : X₁, (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal *
      (W (x₁, x₂) y).toReal * (-Real.log (macCondYGivenV₂ p₁ W v x₂ y).toReal)) =
      (p₀ v).toReal * (p₂ v x₂).toReal * (macCondYGivenV₂ p₁ W v x₂ y).toReal *
        (-Real.log (macCondYGivenV₂ p₁ W v x₂ y).toReal) := by
    rw [← Finset.sum_mul, toReal_macCondYGivenV₂, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]; exact mul_log_div_eq_neg_log (by positivity) ENNReal.toReal_nonneg

private lemma condEntropy_Y_given_X1V (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) (fun z ↦ (z.2.1, z.1)) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal *
          (-Real.log (macCondYGivenV₁ p₂ W v x₁ y).toReal) := by
  intro μ; classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.2, (z.2.1, z.1))) := by fun_prop
  have hmeas2 : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.1)) := by fun_prop
  have hsnd : (μ.map fun z ↦ (z.2.2.2, (z.2.1, z.1))).snd = μ.map fun z ↦ (z.2.1, z.1) := by
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]; rfl
  rw [hsnd, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := X₂))]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hjoint : (μ.map fun z ↦ (z.2.2.2, (z.2.1, z.1))).real {(y, (x₁, v))} =
      (p₀ v).toReal * (p₁ v x₁).toReal * (macCondYGivenV₁ p₂ W v x₁ y).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₁ fun x₁' hx₁' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₁' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, toReal_macCondYGivenV₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [sum_eq_single_univ y fun y' hy' ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hy' (by cases h; rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), toReal_macCommonJointPMF]; ring
  have hmarg : (μ.map fun z ↦ (z.2.1, z.1)).real {(x₁, v)} = (p₀ v).toReal * (p₁ v x₁).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas2, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₁ fun x₁' hx₁' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₁' (by cases h; rfl)]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ x₂ : X₂, (∑ y' : Y, (macCommonJointPMF p₀ p₁ p₂ W (v, x₁, x₂, y')).toReal) =
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal := fun x₂ ↦ by
      simp only [toReal_macCommonJointPMF, ← Finset.mul_sum,
        (W (x₁, x₂)).sum_toReal_eq_one, mul_one]
    simp only [↓reduceIte, h2, ← Finset.mul_sum, (p₂ v).sum_toReal_eq_one, mul_one]
  rw [hjoint, hmarg]
  have hrhs : (∑ x₂ : X₂, (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal *
      (W (x₁, x₂) y).toReal * (-Real.log (macCondYGivenV₁ p₂ W v x₁ y).toReal)) =
      (p₀ v).toReal * (p₁ v x₁).toReal * (macCondYGivenV₁ p₂ W v x₁ y).toReal *
        (-Real.log (macCondYGivenV₁ p₂ W v x₁ y).toReal) := by
    rw [← Finset.sum_mul, toReal_macCondYGivenV₁, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]; exact mul_log_div_eq_neg_log (by positivity) ENNReal.toReal_nonneg

private lemma condEntropy_Y_given_V (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) (fun z ↦ z.1) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal *
          (-Real.log (macCondYGivenV p₁ p₂ W v y).toReal) := by
  intro μ; classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.2, z.1)) := by fun_prop
  have hmeas2 : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ z.1) := by fun_prop
  have hsnd : (μ.map fun z ↦ (z.2.2.2, z.1)).snd = μ.map fun z ↦ z.1 := by
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]; rfl
  rw [hsnd]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_mac_condYGivenV]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hjoint : (μ.map fun z ↦ (z.2.2.2, z.1)).real {(y, v)} =
      (p₀ v).toReal * (macCondYGivenV p₁ p₂ W v y).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    rw [toReal_macCondYGivenV, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [sum_eq_single_univ y fun y' hy' ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hy' (by cases h; rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), toReal_macCommonJointPMF]; ring
  have hmarg : (μ.map fun z ↦ z.1).real {v} = (p₀ v).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas2, Fintype.sum_prod_type, sum_eq_single_univ v fun v' hv' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hv' (by cases h; rfl)]
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ x₁ : X₁, (∑ x₂ : X₂, ∑ y : Y,
        (macCommonJointPMF p₀ p₁ p₂ W (v, x₁, x₂, y)).toReal) =
        (p₀ v).toReal * (p₁ v x₁).toReal := fun x₁ ↦ by
      simp only [toReal_macCommonJointPMF, ← Finset.mul_sum,
        (W (x₁, _)).sum_toReal_eq_one, mul_one, (p₂ v).sum_toReal_eq_one, mul_one]
    simp only [↓reduceIte, h1, ← Finset.mul_sum, (p₁ v).sum_toReal_eq_one, mul_one]
  rw [hjoint, hmarg]; exact mul_log_div_eq_neg_log ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma shannonEntropy_Y (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    shannonEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal *
          (-Real.log (macOutputPMF p₀ p₁ p₂ W y).toReal) := by
  intro μ; classical
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) := by fun_prop
  have hmarg : ∀ y : Y, (μ.map fun z ↦ z.2.2.2).real {y} = (macOutputPMF p₀ p₁ p₂ W y).toReal :=
    fun y ↦ by
      rw [map_real_singleton_eq_sum _ hmeas, toReal_macOutputPMF, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [toReal_macCondYGivenV, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [sum_eq_single_univ y fun y' hy' ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hy' h),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), toReal_macCommonJointPMF]; ring
  have hrhs : (∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
      (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal * (W (x₁, x₂) y).toReal *
        (-Real.log (macOutputPMF p₀ p₁ p₂ W y).toReal)) =
      ∑ y : Y, Real.negMulLog (macOutputPMF p₀ p₁ p₂ W y).toReal := by
    simp_rw [sum_mac_condYGivenV]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← toReal_macOutputPMF, Real.negMulLog_def]; ring
  rw [hrhs]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hmarg y]

private lemma condEntropy_Y_given_X1X2 (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2) (fun z ↦ (z.2.1, z.2.2.1)) μ =
      ∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal *
          Real.negMulLog (W (x₁, x₂) y).toReal := by
  intro μ; classical
  rw [condEntropyRVReal_def, condEntropyReal_def]
  have hmeas : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.2.2, (z.2.1, z.2.2.1))) := by fun_prop
  have hmeas2 : Measurable (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) := by fun_prop
  have hsnd : (μ.map fun z ↦ (z.2.2.2, (z.2.1, z.2.2.1))).snd =
      μ.map fun z ↦ (z.2.1, z.2.2.1) := by
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]; rfl
  rw [hsnd, Fintype.sum_prod_type]
  have hrhs : (∑ v : V₀, ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
      (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal *
        Real.negMulLog (W (x₁, x₂) y).toReal) =
      ∑ x₁ : X₁, ∑ x₂ : X₂, ∑ y : Y,
        (∑ v : V₀, (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal) *
          Real.negMulLog (W (x₁, x₂) y).toReal := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  set c := ∑ v : V₀, (p₀ v).toReal * (p₁ v x₁).toReal * (p₂ v x₂).toReal
  have hjoint : (μ.map fun z ↦ (z.2.2.2, (z.2.1, z.2.2.1))).real {(y, (x₁, x₂))} =
      c * (W (x₁, x₂) y).toReal := by
    rw [map_real_singleton_eq_sum _ hmeas, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₁ fun x₁' hx₁' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₁' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₂ fun x₂' hx₂' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₂' (by cases h; rfl)]
    rw [sum_eq_single_univ y fun y' hy' ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hy' (by cases h; rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), toReal_macCommonJointPMF]
  have hmarg : (μ.map fun z ↦ (z.2.1, z.2.2.1)).real {(x₁, x₂)} = c := by
    rw [map_real_singleton_eq_sum _ hmeas2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₁ fun x₁' hx₁' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₁' (by cases h; rfl)]
    rw [Fintype.sum_prod_type, sum_eq_single_univ x₂ fun x₂' hx₂' ↦
      by apply sum_ite_ne_zero; intro _ h; exact hx₂' (by cases h; rfl)]
    simp only [↓reduceIte, toReal_macCommonJointPMF, ← Finset.mul_sum,
      (W (x₁, x₂)).sum_toReal_eq_one, mul_one]
  rw [hjoint, hmarg, mul_log_div_eq_neg_log (Finset.sum_nonneg fun _ _ ↦ by positivity)
    ENNReal.toReal_nonneg, Real.negMulLog_def]; ring

private lemma sum_infoDensity_eq_sub {α : Type*} [Fintype α] (P : α → ℝ) (Wval Qval : α → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hW : ∀ a, 0 ≤ Wval a)
    (hQ : ∀ a, 0 < P a → 0 < Wval a → 0 < Qval a) :
    (∑ a : α, P a * Wval a * Real.log (Wval a / Qval a)) =
      (∑ a : α, P a * Wval a * (-Real.log (Qval a))) -
        ∑ a : α, P a * Real.negMulLog (Wval a) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_lt_of_le (hP a) with hp0 | hp; · simp [← hp0]
  rcases eq_or_lt_of_le (hW a) with hw0 | hw; · simp [← hw0]
  have hq : 0 < Qval a := hQ a hp hw
  rw [Real.log_div hw.ne' hq.ne', Real.negMulLog_def]; ring

/-- Single-letter expectation of `macInfoDensity₁` equals `I(X₁; Y | X₂, V)` in nats. -/
theorem sum_macCommonJointPMF_mul_macInfoDensity₁ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal * macInfoDensity₁ p₁ W z) =
      condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
        (fun z ↦ (z.2.2.1, z.1)) μ := by
  intro μ
  rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop)]
  have heq_cond : condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2)
      (fun z ↦ (z.2.1, (z.2.2.1, z.1))) μ =
      condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2)
        (fun z ↦ ((z.2.1, z.2.2.1), z.1)) μ :=
    (condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodAssoc.symm)
      (by fun_prop) (by fun_prop)).symm
  rw [heq_cond, condEntropy_Y_given_X2V, condEntropy_Y_given_X1X2V]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : V₀ × X₁ × X₂ × Y ↦
      (p₀ z.1).toReal * (p₁ z.1 z.2.1).toReal * (p₂ z.1 z.2.2.1).toReal)
    (Wval := fun z ↦ (W (z.2.1, z.2.2.1) z.2.2.2).toReal)
    (Qval := fun z ↦ (macCondYGivenV₂ p₁ W z.1 z.2.2.1 z.2.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦
      pos_macCondYGivenV₂ (pos_of_mul_pos_right (pos_of_mul_pos_left hP ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) hW)
  simp_rw [toReal_macCommonJointPMF, macInfoDensity₁]; rw [hlhs]; simp only [Fintype.sum_prod_type]

/-- Single-letter expectation of `macInfoDensity₂` equals `I(X₂; Y | X₁, V)` in nats. -/
theorem sum_macCommonJointPMF_mul_macInfoDensity₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal * macInfoDensity₂ p₂ W z) =
      condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
        (fun z ↦ (z.2.1, z.1)) μ := by
  intro μ
  rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop)]
  have heq_cond : condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2)
      (fun z ↦ (z.2.2.1, (z.2.1, z.1))) μ =
      condEntropyRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.2)
        (fun z ↦ ((z.2.1, z.2.2.1), z.1)) μ :=
    (condEntropyRVReal_comp_equiv_right (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl V₀)))
      (by fun_prop) (by fun_prop)).symm
  rw [heq_cond, condEntropy_Y_given_X1V, condEntropy_Y_given_X1X2V]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : V₀ × X₁ × X₂ × Y ↦
      (p₀ z.1).toReal * (p₁ z.1 z.2.1).toReal * (p₂ z.1 z.2.2.1).toReal)
    (Wval := fun z ↦ (W (z.2.1, z.2.2.1) z.2.2.2).toReal)
    (Qval := fun z ↦ (macCondYGivenV₁ p₂ W z.1 z.2.1 z.2.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦
      pos_macCondYGivenV₁ (pos_of_mul_pos_right hP (by positivity)) hW)
  simp_rw [toReal_macCommonJointPMF, macInfoDensity₂]; rw [hlhs]; simp only [Fintype.sum_prod_type]

/-- Single-letter expectation of `macInfoDensity₁₂` equals `I(X₁, X₂; Y | V)` in nats. -/
theorem sum_macCommonJointPMF_mul_macInfoDensity₁₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W z).toReal * macInfoDensity₁₂ p₁ p₂ W z) =
      condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
        (fun z ↦ z.1) μ := by
  intro μ
  rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop),
    condEntropy_Y_given_V, condEntropy_Y_given_X1X2V]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : V₀ × X₁ × X₂ × Y ↦
      (p₀ z.1).toReal * (p₁ z.1 z.2.1).toReal * (p₂ z.1 z.2.2.1).toReal)
    (Wval := fun z ↦ (W (z.2.1, z.2.2.1) z.2.2.2).toReal)
    (Qval := fun z ↦ (macCondYGivenV p₁ p₂ W z.1 z.2.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦
      pos_macCondYGivenV (pos_of_mul_pos_right (pos_of_mul_pos_left hP ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) (pos_of_mul_pos_right hP (by positivity)) hW)
  simp_rw [toReal_macCommonJointPMF, macInfoDensity₁₂]; rw [hlhs]; simp only [Fintype.sum_prod_type]

/-- Single-letter expectation of `macInfoDensity₀₁₂` equals `I(X₁, X₂; Y)` in nats. -/
theorem sum_macCommonJointPMF_mul_macInfoDensity₀₁₂ (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    let μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : V₀ × X₁ × X₂ × Y,
      (macCommonJointPMF p₀ p₁ p₂ W z).toReal * macInfoDensity₀₁₂ p₀ p₁ p₂ W z) =
      (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) μ).toReal := by
  intro μ
  rw [mutualInfoRV_comm (by fun_prop) (by fun_prop),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (by fun_prop) (by fun_prop),
    shannonEntropy_Y, condEntropy_Y_given_X1X2]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : V₀ × X₁ × X₂ × Y ↦
      (p₀ z.1).toReal * (p₁ z.1 z.2.1).toReal * (p₂ z.1 z.2.2.1).toReal)
    (Wval := fun z ↦ (W (z.2.1, z.2.2.1) z.2.2.2).toReal)
    (Qval := fun z ↦ (macOutputPMF p₀ p₁ p₂ W z.2.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦ by
      have hp01 := pos_of_mul_pos_left hP ENNReal.toReal_nonneg
      have hcond := pos_macCondYGivenV (W := W) (pos_of_mul_pos_right hp01 ENNReal.toReal_nonneg)
        (pos_of_mul_pos_right hP (by positivity)) hW
      rw [toReal_macOutputPMF]
      exact lt_of_lt_of_le (mul_pos (pos_of_mul_pos_left hp01 ENNReal.toReal_nonneg) hcond)
        (Finset.single_le_sum (f := fun v' : V₀ ↦
          (p₀ v').toReal * (macCondYGivenV p₁ p₂ W v' z.2.2.2).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z.1)))
  simp_rw [toReal_macCommonJointPMF, macInfoDensity₀₁₂]
  rw [hlhs]; simp only [Fintype.sum_prod_type]

/-- `macInfoVariance₁` centered at `condMutualInfoRVReal`. -/
theorem macInfoVariance₁_eq_sub_condMutualInfoRVReal (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macInfoVariance₁ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₁ p₁ W z -
          condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
            (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2 := by
  rw [macInfoVariance₁_def, sum_macCommonJointPMF_mul_macInfoDensity₁]

/-- `macInfoVariance₂` centered at `condMutualInfoRVReal`. -/
theorem macInfoVariance₂_eq_sub_condMutualInfoRVReal (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macInfoVariance₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₂ p₂ W z -
          condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
            (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2 := by
  rw [macInfoVariance₂_def, sum_macCommonJointPMF_mul_macInfoDensity₂]

/-- `macInfoVariance₁₂` centered at `condMutualInfoRVReal`. -/
theorem macInfoVariance₁₂_eq_sub_condMutualInfoRVReal (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macInfoVariance₁₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₁₂ p₁ p₂ W z -
          condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
            (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2 := by
  rw [macInfoVariance₁₂_def, sum_macCommonJointPMF_mul_macInfoDensity₁₂]

/-- `macInfoVariance₀₁₂` centered at `(mutualInfoRV ...).toReal`. -/
theorem macInfoVariance₀₁₂_eq_sub_mutualInfoRV (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macInfoVariance₀₁₂ p₀ p₁ p₂ W =
      ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal *
        (macInfoDensity₀₁₂ p₀ p₁ p₂ W z -
          (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
            (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal) ^ 2 := by
  rw [macInfoVariance₀₁₂_def, sum_macCommonJointPMF_mul_macInfoDensity₀₁₂]

end SingleLetterExpectations

/-! ### Block joint PMFs, block marginals, block densities, and Chebyshev concentration -/

section BlockLaws

variable {V₀ X₁ X₂ Y : Type*}

/-- $n$-letter block superposition joint probability mass function `(p₀ⁿ ⋉ p₁ⁿ ⋉ p₂ⁿ ⋉ Wⁿ)`. -/
@[expose] def macCommonBlockJointPMF (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    PMF ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  (PMF.pi fun _ : Fin n ↦ p₀).bind fun v ↦ (dmcExtend n p₁ v).bind fun x₁ ↦
    (dmcExtend n p₂ v).bind fun x₂ ↦
      (dmcExtend n W (fun i ↦ (x₁ i, x₂ i))).map fun y ↦ (v, x₁, x₂, y)

/-- Definitional unfolding of `macCommonBlockJointPMF`. -/
lemma macCommonBlockJointPMF_def (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    macCommonBlockJointPMF n p₀ p₁ p₂ W =
      (PMF.pi fun _ : Fin n ↦ p₀).bind fun v ↦ (dmcExtend n p₁ v).bind fun x₁ ↦
        (dmcExtend n p₂ v).bind fun x₂ ↦
          (dmcExtend n W (fun i ↦ (x₁ i, x₂ i))).map fun y ↦ (v, x₁, x₂, y) := rfl

/-- Pointwise evaluation of `macCommonBlockJointPMF`. -/
@[simp, grind =] theorem macCommonBlockJointPMF_apply (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : Fin n → V₀) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    macCommonBlockJointPMF n p₀ p₁ p₂ W (v, x₁, x₂, y) =
      PMF.pi (fun _ : Fin n ↦ p₀) v * dmcExtend n p₁ v x₁ *
        dmcExtend n p₂ v x₂ * dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y := by
  classical
  rw [macCommonBlockJointPMF_def, PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.bind_apply, tsum_eq_single x₁]
    · rw [PMF.bind_apply, tsum_eq_single x₂]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'; simp [hy'.symm]
      · intro x₂' hx₂'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx₂'.symm], mul_zero]
    · intro x₁' hx₁'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx₁'.symm], mul_zero], mul_zero]
  · intro v' hv'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hv'.symm], mul_zero], mul_zero],
      mul_zero]

/-- Product-law factorization equating `macCommonBlockJointPMF` with `PMF.pi`. -/
theorem macCommonBlockJointPMF_eq_pi (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (v : Fin n → V₀) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    macCommonBlockJointPMF n p₀ p₁ p₂ W (v, x₁, x₂, y) =
      PMF.pi (fun _ : Fin n ↦ macCommonJointPMF p₀ p₁ p₂ W) (fun i ↦ (v i, x₁ i, x₂ i, y i)) := by
  rw [macCommonBlockJointPMF_apply, PMF.pi_apply, dmcExtend_apply, dmcExtend_apply,
    dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (macCommonJointPMF_apply p₀ p₁ p₂ W _ _ _ _).symm

/-- Block conditional marginal identity for `macCondYGivenV₁`. -/
theorem sum_dmcExtend_macCondYGivenV₁ [Fintype X₂] (n : ℕ) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (v : Fin n → V₀) (x₁ : Fin n → X₁) (y : Fin n → Y) :
    (∑ x₂ : Fin n → X₂,
      (dmcExtend n p₂ v x₂).toReal * (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) =
      (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (v i) (x₁ i)) y).toReal := by
  have hprod : ∀ x₂ : Fin n → X₂,
      (dmcExtend n p₂ v x₂).toReal * (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal =
        ∏ i : Fin n, (p₂ (v i) (x₂ i)).toReal * (W (x₁ i, x₂ i) (y i)).toReal := fun x₂ ↦ by
    rw [dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (x₂_i : X₂) ↦
    (p₂ (v i) x₂_i).toReal * (W (x₁ i, x₂_i) (y i)).toReal, PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (toReal_macCondYGivenV₁ p₂ W (v i) (x₁ i) (y i)).symm

/-- Block conditional marginal identity for `macCondYGivenV₂`. -/
theorem sum_dmcExtend_macCondYGivenV₂ [Fintype X₁] (n : ℕ) (p₁ : V₀ → PMF X₁)
    (W : DiscreteChannel (X₁ × X₂) Y) (v : Fin n → V₀) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    (∑ x₁ : Fin n → X₁,
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) =
      (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (v i) (x₂ i)) y).toReal := by
  have hprod : ∀ x₁ : Fin n → X₁,
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal =
        ∏ i : Fin n, (p₁ (v i) (x₁ i)).toReal * (W (x₁ i, x₂ i) (y i)).toReal := fun x₁ ↦ by
    rw [dmcExtend_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (x₁_i : X₁) ↦
    (p₁ (v i) x₁_i).toReal * (W (x₁_i, x₂ i) (y i)).toReal, PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (toReal_macCondYGivenV₂ p₁ W (v i) (x₂ i) (y i)).symm

/-- Block conditional marginal identity for `macCondYGivenV`. -/
theorem sum_dmcExtend_macCondYGivenV [Fintype X₁] [Fintype X₂] (n : ℕ) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (v : Fin n → V₀) (y : Fin n → Y) :
    (∑ x₁ : Fin n → X₁, ∑ x₂ : Fin n → X₂,
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal *
        (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) =
      (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal := by
  have h1 : ∀ x₁ : Fin n → X₁, (∑ x₂ : Fin n → X₂,
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal *
        (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) =
      (dmcExtend n p₁ v x₁).toReal *
        (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (v i) (x₁ i)) y).toReal := fun x₁ ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_dmcExtend_macCondYGivenV₁]
  simp_rw [h1]
  have hprod : ∀ x₁ : Fin n → X₁, (dmcExtend n p₁ v x₁).toReal *
        (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (v i) (x₁ i)) y).toReal =
        ∏ i : Fin n, (p₁ (v i) (x₁ i)).toReal *
          (macCondYGivenV₁ p₂ W (v i) (x₁ i) (y i)).toReal := fun x₁ ↦ by
    rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (x₁_i : X₁) ↦
    (p₁ (v i) x₁_i).toReal * (macCondYGivenV₁ p₂ W (v i) x₁_i (y i)).toReal,
    PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toReal_macCondYGivenV]; refine Finset.sum_congr rfl fun x₁_i _ ↦ ?_
  rw [toReal_macCondYGivenV₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Block output marginal identity for `macOutputPMF`. -/
theorem sum_pi_macCondYGivenV_eq_macOutputPMF [Fintype V₀] (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (y : Fin n → Y) :
    (∑ v : Fin n → V₀, (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
      (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal) =
      (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal := by
  have hprod : ∀ v : Fin n → V₀, (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
        (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal =
        ∏ i : Fin n, (p₀ (v i)).toReal * (macCondYGivenV p₁ p₂ W (v i) (y i)).toReal := fun v ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (v_i : V₀) ↦
    (p₀ v_i).toReal * (macCondYGivenV p₁ p₂ W v_i (y i)).toReal, PMF.pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (toReal_macOutputPMF p₀ p₁ p₂ W (y i)).symm

/-- $n$-letter additive block information density for `macInfoDensity₁` (in nats). -/
@[expose] def macBlockInfoDensity₁ (n : ℕ) (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) : ℝ :=
  ∑ i : Fin n, macInfoDensity₁ p₁ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)

/-- Definitional unfolding of `macBlockInfoDensity₁`. -/
lemma macBlockInfoDensity₁_def (n : ℕ) (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    macBlockInfoDensity₁ n p₁ W z =
      ∑ i : Fin n, macInfoDensity₁ p₁ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i) := rfl

/-- $n$-letter additive block information density for `macInfoDensity₂` (in nats). -/
@[expose] def macBlockInfoDensity₂ (n : ℕ) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) : ℝ :=
  ∑ i : Fin n, macInfoDensity₂ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)

/-- Definitional unfolding of `macBlockInfoDensity₂`. -/
lemma macBlockInfoDensity₂_def (n : ℕ) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    macBlockInfoDensity₂ n p₂ W z =
      ∑ i : Fin n, macInfoDensity₂ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i) := rfl

/-- $n$-letter additive block information density for `macInfoDensity₁₂` (in nats). -/
@[expose] def macBlockInfoDensity₁₂ (n : ℕ) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) : ℝ :=
  ∑ i : Fin n, macInfoDensity₁₂ p₁ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)

/-- Definitional unfolding of `macBlockInfoDensity₁₂`. -/
lemma macBlockInfoDensity₁₂_def (n : ℕ) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    macBlockInfoDensity₁₂ n p₁ p₂ W z =
      ∑ i : Fin n, macInfoDensity₁₂ p₁ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i) := rfl

/-- $n$-letter additive block information density for `macInfoDensity₀₁₂` (in nats). -/
@[expose] def macBlockInfoDensity₀₁₂ (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) : ℝ :=
  ∑ i : Fin n, macInfoDensity₀₁₂ p₀ p₁ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)

/-- Definitional unfolding of `macBlockInfoDensity₀₁₂`. -/
lemma macBlockInfoDensity₀₁₂_def (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    macBlockInfoDensity₀₁₂ n p₀ p₁ p₂ W z =
      ∑ i : Fin n, macInfoDensity₀₁₂ p₀ p₁ p₂ W (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i) := rfl

private def quadPiEquiv (n : ℕ) (V₀ X₁ X₂ Y : Type*) :
    ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) ≃ (Fin n → V₀ × X₁ × X₂ × Y) where
  toFun z i := (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2.1, fun i ↦ (w i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul μ (G a) j₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n, (∑ w : Fin n → α, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pi_chebyshev_aux {α : Type*} [Fintype α] (n : ℕ) (hn : 1 ≤ n)
    (μ : PMF α) (f : α → ℝ) (m : ℝ) (hm : ∑ a : α, (μ a).toReal * f a = m)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ w : Fin n → α, {w : Fin n → α | (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)}.indicator
        (fun w ↦ (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) w) ≤
      (∑ a : α, (μ a).toReal * (f a - m) ^ 2) / ((n : ℝ) * δ ^ 2) := by
  let g : α → ℝ := fun a ↦ f a - m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hmean : ∑ a : α, (μ a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one,
      one_mul, hm, sub_self]
  have hvar : (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal *
      ((∑ i : Fin n, f (w i)) - (n : ℝ) * m) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
    have heq : ∀ w : Fin n → α, (∑ i : Fin n, f (w i)) - (n : ℝ) * m = ∑ i : Fin n, g (w i) :=
      fun w ↦ by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    simp_rw [heq]; exact sum_pi_centered_sq n μ hmean
  have hpoint : ∀ w : Fin n → α,
      {w : Fin n → α | (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)}.indicator
        (fun w ↦ (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) w * ((n : ℝ) * δ) ^ 2 ≤
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * ((∑ i : Fin n, f (w i)) - (n : ℝ) * m) ^ 2 :=
    fun w ↦ by
      by_cases hw : (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)
      · rw [Set.indicator_of_mem hw]
        have hdiff : (n : ℝ) * δ ≤ -((∑ i : Fin n, f (w i)) - (n : ℝ) * m) := by linarith
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
          ENNReal.toReal_nonneg
      · rw [Set.indicator_of_notMem hw, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun w _ ↦ hpoint w).trans_eq hvar
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

section BlockExpectationsAndChebyshev

variable [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]

private lemma sum_macCommonBlockJointPMF_mul_pi_sum (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (f : V₀ × X₁ × X₂ × Y → ℝ) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal *
        ∑ i : Fin n, f (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)) =
      (n : ℝ) * ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal * f z := by
  rw [← (quadPiEquiv n V₀ X₁ X₂ Y).symm.sum_comp]
  have hcongr : ∀ w : Fin n → V₀ × X₁ × X₂ × Y,
      (macCommonBlockJointPMF n p₀ p₁ p₂ W ((quadPiEquiv n V₀ X₁ X₂ Y).symm w)).toReal *
        (∑ i : Fin n, f (((quadPiEquiv n V₀ X₁ X₂ Y).symm w).1 i,
          ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.1 i, ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.1 i,
          ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.2 i)) =
      ∑ i : Fin n, (PMF.pi (fun _ : Fin n ↦ macCommonJointPMF p₀ p₁ p₂ W) w).toReal *
        f (w i) := fun w ↦ by
    rw [macCommonBlockJointPMF_eq_pi, Finset.mul_sum]; rfl
  simp_rw [hcongr]; rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦
    sum_pi_eval_mul (macCommonJointPMF p₀ p₁ p₂ W) f i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_macCommonBlockJointPMF_mul_pi_sub_sq (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (f : V₀ × X₁ × X₂ × Y → ℝ)
    (m : ℝ) (hm : ∑ u : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W u).toReal * f u = m) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal *
        ((∑ i : Fin n, f (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)) - (n : ℝ) * m) ^ 2) =
      (n : ℝ) * ∑ z : V₀ × X₁ × X₂ × Y,
        (macCommonJointPMF p₀ p₁ p₂ W z).toReal * (f z - m) ^ 2 := by
  let g : V₀ × X₁ × X₂ × Y → ℝ := fun z ↦ f z - m
  have hmean : ∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal * g z = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (macCommonJointPMF p₀ p₁ p₂ W).sum_toReal_eq_one, one_mul, hm, sub_self]
  rw [← (quadPiEquiv n V₀ X₁ X₂ Y).symm.sum_comp]
  have hcongr : ∀ w : Fin n → V₀ × X₁ × X₂ × Y,
      (macCommonBlockJointPMF n p₀ p₁ p₂ W ((quadPiEquiv n V₀ X₁ X₂ Y).symm w)).toReal *
        ((∑ i : Fin n, f (((quadPiEquiv n V₀ X₁ X₂ Y).symm w).1 i,
          ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.1 i, ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.1 i,
          ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.2 i)) - (n : ℝ) * m) ^ 2 =
      (PMF.pi (fun _ : Fin n ↦ macCommonJointPMF p₀ p₁ p₂ W) w).toReal *
        (∑ i : Fin n, g (w i)) ^ 2 := fun w ↦ by
    rw [macCommonBlockJointPMF_eq_pi]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; rfl
  simp_rw [hcongr]; exact sum_pi_centered_sq n (macCommonJointPMF p₀ p₁ p₂ W) hmean

private lemma sum_macCommonBlockJointPMF_chebyshev_le (n : ℕ) (hn : 1 ≤ n)
    (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (f : V₀ × X₁ × X₂ × Y → ℝ) (m : ℝ)
    (hm : ∑ u : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W u).toReal * f u = m)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) |
        (∑ i : Fin n, f (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)) ≤ (n : ℝ) * (m - δ)}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      (∑ z : V₀ × X₁ × X₂ × Y, (macCommonJointPMF p₀ p₁ p₂ W z).toReal * (f z - m) ^ 2) /
        ((n : ℝ) * δ ^ 2) := by
  refine le_trans (le_of_eq ?_)
    (sum_pi_chebyshev_aux n hn (macCommonJointPMF p₀ p₁ p₂ W) f m hm hδ)
  rw [← (quadPiEquiv n V₀ X₁ X₂ Y).symm.sum_comp]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcond : ((∑ i : Fin n, f (((quadPiEquiv n V₀ X₁ X₂ Y).symm w).1 i,
      ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.1 i, ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.1 i,
      ((quadPiEquiv n V₀ X₁ X₂ Y).symm w).2.2.2 i)) ≤ (n : ℝ) * (m - δ)) =
      ((∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)) := rfl
  by_cases hmem : (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)
  · rw [Set.indicator_of_mem (by simpa [Set.mem_ofPred_eq, hcond] using hmem),
      Set.indicator_of_mem hmem, macCommonBlockJointPMF_eq_pi]; rfl
  · rw [Set.indicator_of_notMem (by simpa [Set.mem_ofPred_eq, hcond] using hmem),
      Set.indicator_of_notMem hmem]

section WithMeasurable

variable [MeasurableSpace V₀] [MeasurableSingletonClass V₀]
  [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Block expectation of `macBlockInfoDensity₁` under `macCommonBlockJointPMF`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₁ (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * macBlockInfoDensity₁ n p₁ W z) =
      (n : ℝ) * condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
        (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure := by
  simp_rw [macBlockInfoDensity₁_def]; rw [← sum_macCommonJointPMF_mul_macInfoDensity₁]
  exact sum_macCommonBlockJointPMF_mul_pi_sum n p₀ p₁ p₂ W (macInfoDensity₁ p₁ W)

/-- Block expectation of `macBlockInfoDensity₂` under `macCommonBlockJointPMF`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₂ (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * macBlockInfoDensity₂ n p₂ W z) =
      (n : ℝ) * condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
        (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure := by
  simp_rw [macBlockInfoDensity₂_def]; rw [← sum_macCommonJointPMF_mul_macInfoDensity₂]
  exact sum_macCommonBlockJointPMF_mul_pi_sum n p₀ p₁ p₂ W (macInfoDensity₂ p₂ W)

/-- Block expectation of `macBlockInfoDensity₁₂` under `macCommonBlockJointPMF`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₁₂ (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * macBlockInfoDensity₁₂ n p₁ p₂ W z) =
      (n : ℝ) * condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
        (fun z ↦ z.2.2.2) (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure := by
  simp_rw [macBlockInfoDensity₁₂_def]; rw [← sum_macCommonJointPMF_mul_macInfoDensity₁₂]
  exact sum_macCommonBlockJointPMF_mul_pi_sum n p₀ p₁ p₂ W (macInfoDensity₁₂ p₁ p₂ W)

/-- Block expectation of `macBlockInfoDensity₀₁₂` under `macCommonBlockJointPMF`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₀₁₂ (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * macBlockInfoDensity₀₁₂ n p₀ p₁ p₂ W z) =
      (n : ℝ) * (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
        (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal := by
  simp_rw [macBlockInfoDensity₀₁₂_def]; rw [← sum_macCommonJointPMF_mul_macInfoDensity₀₁₂]
  exact sum_macCommonBlockJointPMF_mul_pi_sum n p₀ p₁ p₂ W (macInfoDensity₀₁₂ p₀ p₁ p₂ W)

/-- Block variance identity for `macBlockInfoDensity₁`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₁_sub_sq (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * (macBlockInfoDensity₁ n p₁ W z - (n : ℝ) *
        condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
          (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2) =
      (n : ℝ) * macInfoVariance₁ p₀ p₁ p₂ W := by
  simp_rw [macBlockInfoDensity₁_def]; rw [macInfoVariance₁_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_mul_pi_sub_sq n p₀ p₁ p₂ W (macInfoDensity₁ p₁ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₁ p₀ p₁ p₂ W)

/-- Block variance identity for `macBlockInfoDensity₂`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₂_sub_sq (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * (macBlockInfoDensity₂ n p₂ W z - (n : ℝ) *
        condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2) =
      (n : ℝ) * macInfoVariance₂ p₀ p₁ p₂ W := by
  simp_rw [macBlockInfoDensity₂_def]; rw [macInfoVariance₂_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_mul_pi_sub_sq n p₀ p₁ p₂ W (macInfoDensity₂ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₂ p₀ p₁ p₂ W)

/-- Block variance identity for `macBlockInfoDensity₁₂`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₁₂_sub_sq (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal * (macBlockInfoDensity₁₂ n p₁ p₂ W z -
        (n : ℝ) * condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
          (fun z ↦ z.2.2.2) (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure) ^ 2) =
      (n : ℝ) * macInfoVariance₁₂ p₀ p₁ p₂ W := by
  simp_rw [macBlockInfoDensity₁₂_def]; rw [macInfoVariance₁₂_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_mul_pi_sub_sq n p₀ p₁ p₂ W (macInfoDensity₁₂ p₁ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₁₂ p₀ p₁ p₂ W)

/-- Block variance identity for `macBlockInfoDensity₀₁₂`. -/
theorem sum_macCommonBlockJointPMF_mul_macBlockInfoDensity₀₁₂_sub_sq (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal *
        (macBlockInfoDensity₀₁₂ n p₀ p₁ p₂ W z - (n : ℝ) *
          (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
            (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal) ^ 2) =
      (n : ℝ) * macInfoVariance₀₁₂ p₀ p₁ p₂ W := by
  simp_rw [macBlockInfoDensity₀₁₂_def]; rw [macInfoVariance₀₁₂_eq_sub_mutualInfoRV]
  exact sum_macCommonBlockJointPMF_mul_pi_sub_sq n p₀ p₁ p₂ W (macInfoDensity₀₁₂ p₀ p₁ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₀₁₂ p₀ p₁ p₂ W)

/-- Chebyshev lower-tail concentration bound for `macBlockInfoDensity₁`. -/
theorem chebyshev_macBlockInfoDensity₁ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₁ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | macBlockInfoDensity₁ n p₁ W z ≤ (n : ℝ) * (I₁ - δ)}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₁ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) := by
  dsimp only; simp_rw [macBlockInfoDensity₁_def]; rw [macInfoVariance₁_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_chebyshev_le n hn p₀ p₁ p₂ W (macInfoDensity₁ p₁ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₁ p₀ p₁ p₂ W) hδ

/-- Chebyshev lower-tail concentration bound for `macBlockInfoDensity₂`. -/
theorem chebyshev_macBlockInfoDensity₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | macBlockInfoDensity₂ n p₂ W z ≤ (n : ℝ) * (I₂ - δ)}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) := by
  dsimp only; simp_rw [macBlockInfoDensity₂_def]; rw [macInfoVariance₂_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_chebyshev_le n hn p₀ p₁ p₂ W (macInfoDensity₂ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₂ p₀ p₁ p₂ W) hδ

/-- Chebyshev lower-tail concentration bound for `macBlockInfoDensity₁₂`. -/
theorem chebyshev_macBlockInfoDensity₁₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₁₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | macBlockInfoDensity₁₂ n p₁ p₂ W z ≤ (n : ℝ) * (I₁₂ - δ)}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) := by
  dsimp only; simp_rw [macBlockInfoDensity₁₂_def]
  rw [macInfoVariance₁₂_eq_sub_condMutualInfoRVReal]
  exact sum_macCommonBlockJointPMF_chebyshev_le n hn p₀ p₁ p₂ W (macInfoDensity₁₂ p₁ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₁₂ p₀ p₁ p₂ W) hδ

/-- Chebyshev lower-tail concentration bound for `macBlockInfoDensity₀₁₂`. -/
theorem chebyshev_macBlockInfoDensity₀₁₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₀₁₂ := (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | macBlockInfoDensity₀₁₂ n p₀ p₁ p₂ W z ≤ (n : ℝ) * (I₀₁₂ - δ)}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₀₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) := by
  dsimp only; simp_rw [macBlockInfoDensity₀₁₂_def]; rw [macInfoVariance₀₁₂_eq_sub_mutualInfoRV]
  exact sum_macCommonBlockJointPMF_chebyshev_le n hn p₀ p₁ p₂ W (macInfoDensity₀₁₂ p₀ p₁ p₂ W) _
    (sum_macCommonJointPMF_mul_macInfoDensity₀₁₂ p₀ p₁ p₂ W) hδ

end WithMeasurable

end BlockExpectationsAndChebyshev

private lemma macCommonBlockJointPMF_coord_pos (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    {v : Fin n → V₀} {x₁ : Fin n → X₁} {x₂ : Fin n → X₂} {y : Fin n → Y}
    (hpos : 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W (v, x₁, x₂, y)).toReal) (i : Fin n) :
    0 < (p₀ (v i)).toReal ∧ 0 < (p₁ (v i) (x₁ i)).toReal ∧
      0 < (p₂ (v i) (x₂ i)).toReal ∧ 0 < (W (x₁ i, x₂ i) (y i)).toReal := by
  rw [macCommonBlockJointPMF_eq_pi, PMF.pi_apply, ENNReal.toReal_prod] at hpos
  have hi := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg) hpos i
  rw [macCommonJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hi
  have h012 := pos_of_mul_pos_left hi ENNReal.toReal_nonneg
  have h01 := pos_of_mul_pos_left h012 ENNReal.toReal_nonneg
  exact ⟨pos_of_mul_pos_left h01 ENNReal.toReal_nonneg,
    pos_of_mul_pos_right h01 ENNReal.toReal_nonneg,
    pos_of_mul_pos_right h012 (by positivity), pos_of_mul_pos_right hi (by positivity)⟩

private lemma blockInfoDensity_le_of_not_threshold_aux {n : ℕ}
    {W : DiscreteChannel (X₁ × X₂) Y} {x₁ : Fin n → X₁} {x₂ : Fin n → X₂}
    {y : Fin n → Y} {Q : Fin n → PMF Y}
    (hw_pos : ∀ i : Fin n, 0 < (W (x₁ i, x₂ i) (y i)).toReal)
    (hq_pos : ∀ i : Fin n, 0 < (Q i (y i)).toReal) {τ : ℝ}
    (hnot : ¬ Real.exp τ * (PMF.pi Q y).toReal <
      (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) :
    (∑ i : Fin n, Real.log ((W (x₁ i, x₂ i) (y i)).toReal / (Q i (y i)).toReal)) ≤ τ := by
  have hwn_pos : 0 < (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ ↦ hw_pos i
  have hqn_pos : 0 < (PMF.pi Q y).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i
  have hratio : (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal / (PMF.pi Q y).toReal ≤
      Real.exp τ := (div_le_iff₀ hqn_pos).mpr (by simpa [mul_comm] using not_lt.mp hnot)
  have hsum : (∑ i : Fin n, Real.log ((W (x₁ i, x₂ i) (y i)).toReal / (Q i (y i)).toReal)) =
      Real.log ((dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal / (PMF.pi Q y).toReal) := by
    rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_div_distrib, Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne']
  rw [hsum]; exact (Real.log_le_log (div_pos hwn_pos hqn_pos) hratio).trans_eq (Real.log_exp τ)

/-- On the positive-mass support of `macCommonBlockJointPMF`, failing the likelihood-ratio
threshold for `macCondYGivenV₂` implies `macBlockInfoDensity₁ ≤ τ`. -/
theorem macBlockInfoDensity₁_le_of_not_threshold [Finite X₁] (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)}
    (hpos : 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) {τ : ℝ}
    (hnot : ¬ Real.exp τ *
        (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (z.1 i) (z.2.2.1 i)) z.2.2.2).toReal <
      (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal) :
    macBlockInfoDensity₁ n p₁ W z ≤ τ := by
  rcases z with ⟨v, x₁, x₂, y⟩
  have hc := fun i ↦ macCommonBlockJointPMF_coord_pos n p₀ p₁ p₂ W hpos i
  exact blockInfoDensity_le_of_not_threshold_aux (fun i ↦ (hc i).2.2.2)
    (fun i ↦ pos_macCondYGivenV₂ (hc i).2.1 (hc i).2.2.2) hnot

/-- On the positive-mass support of `macCommonBlockJointPMF`, failing the likelihood-ratio
threshold for `macCondYGivenV₁` implies `macBlockInfoDensity₂ ≤ τ`. -/
theorem macBlockInfoDensity₂_le_of_not_threshold [Finite X₂] (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)}
    (hpos : 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) {τ : ℝ}
    (hnot : ¬ Real.exp τ *
        (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (z.1 i) (z.2.1 i)) z.2.2.2).toReal <
      (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal) :
    macBlockInfoDensity₂ n p₂ W z ≤ τ := by
  rcases z with ⟨v, x₁, x₂, y⟩
  have hc := fun i ↦ macCommonBlockJointPMF_coord_pos n p₀ p₁ p₂ W hpos i
  exact blockInfoDensity_le_of_not_threshold_aux (fun i ↦ (hc i).2.2.2)
    (fun i ↦ pos_macCondYGivenV₁ (hc i).2.2.1 (hc i).2.2.2) hnot

/-- On the positive-mass support of `macCommonBlockJointPMF`, failing the likelihood-ratio
threshold for `macCondYGivenV` implies `macBlockInfoDensity₁₂ ≤ τ`. -/
theorem macBlockInfoDensity₁₂_le_of_not_threshold [Finite X₁] [Finite X₂] (n : ℕ) (p₀ : PMF V₀)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)}
    (hpos : 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) {τ : ℝ}
    (hnot : ¬ Real.exp τ *
        (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (z.1 i)) z.2.2.2).toReal <
      (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal) :
    macBlockInfoDensity₁₂ n p₁ p₂ W z ≤ τ := by
  rcases z with ⟨v, x₁, x₂, y⟩
  have hc := fun i ↦ macCommonBlockJointPMF_coord_pos n p₀ p₁ p₂ W hpos i
  exact blockInfoDensity_le_of_not_threshold_aux (fun i ↦ (hc i).2.2.2)
    (fun i ↦ pos_macCondYGivenV (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2) hnot

/-- On the positive-mass support of `macCommonBlockJointPMF`, failing the likelihood-ratio
threshold for `macOutputPMF` implies `macBlockInfoDensity₀₁₂ ≤ τ`. -/
theorem macBlockInfoDensity₀₁₂_le_of_not_threshold [Finite V₀] [Finite X₁] [Finite X₂]
    (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y)
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)}
    (hpos : 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) {τ : ℝ}
    (hnot : ¬ Real.exp τ *
        (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) z.2.2.2).toReal <
      (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal) :
    macBlockInfoDensity₀₁₂ n p₀ p₁ p₂ W z ≤ τ := by
  have := Fintype.ofFinite V₀
  rcases z with ⟨v, x₁, x₂, y⟩
  have hc := fun i ↦ macCommonBlockJointPMF_coord_pos n p₀ p₁ p₂ W hpos i
  refine blockInfoDensity_le_of_not_threshold_aux (fun i ↦ (hc i).2.2.2) (fun i ↦ ?_) hnot
  have hcond := pos_macCondYGivenV (W := W) (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2
  rw [toReal_macOutputPMF]
  exact lt_of_lt_of_le (mul_pos (hc i).1 hcond) (Finset.single_le_sum
    (f := fun v' : V₀ ↦ (p₀ v').toReal * (macCondYGivenV p₁ p₂ W v' (y i)).toReal)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ (v i)))

private lemma chebyshev_not_macThreshold_aux [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    {P Q : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) → Prop}
    (himp : ∀ z, 0 < (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal → P z → Q z) :
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | P z}.indicator (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      ∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
        {z | Q z}.indicator (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z := by
  classical
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : P z
  · rw [Set.indicator_of_mem hz]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := macCommonBlockJointPMF n p₀ p₁ p₂ W z)) with
      h0 | hpos
    · rw [← h0]; exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    · rw [Set.indicator_of_mem (himp z hpos hz)]
  · rw [Set.indicator_of_notMem hz]; exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

section ThresholdChebyshev

variable [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
  [MeasurableSpace V₀] [MeasurableSingletonClass V₀]
  [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Chebyshev bound for the likelihood-ratio threshold complement of `macCondYGivenV₂`. -/
theorem chebyshev_not_macThreshold₁ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₁ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | ¬ Real.exp ((n : ℝ) * (I₁ - δ)) *
          (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (z.1 i) (z.2.2.1 i)) z.2.2.2).toReal <
          (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₁ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
  (chebyshev_not_macThreshold_aux n p₀ p₁ p₂ W fun _ hpos hz ↦
    macBlockInfoDensity₁_le_of_not_threshold n p₀ p₁ p₂ W hpos hz).trans
    (chebyshev_macBlockInfoDensity₁ hn p₀ p₁ p₂ W hδ)

/-- Chebyshev bound for the likelihood-ratio threshold complement of `macCondYGivenV₁`. -/
theorem chebyshev_not_macThreshold₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | ¬ Real.exp ((n : ℝ) * (I₂ - δ)) *
          (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (z.1 i) (z.2.1 i)) z.2.2.2).toReal <
          (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
  (chebyshev_not_macThreshold_aux n p₀ p₁ p₂ W fun _ hpos hz ↦
    macBlockInfoDensity₂_le_of_not_threshold n p₀ p₁ p₂ W hpos hz).trans
    (chebyshev_macBlockInfoDensity₂ hn p₀ p₁ p₂ W hδ)

/-- Chebyshev bound for the likelihood-ratio threshold complement of `macCondYGivenV`. -/
theorem chebyshev_not_macThreshold₁₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₁₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | ¬ Real.exp ((n : ℝ) * (I₁₂ - δ)) *
          (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (z.1 i)) z.2.2.2).toReal <
          (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
  (chebyshev_not_macThreshold_aux n p₀ p₁ p₂ W fun _ hpos hz ↦
    macBlockInfoDensity₁₂_le_of_not_threshold n p₀ p₁ p₂ W hpos hz).trans
    (chebyshev_macBlockInfoDensity₁₂ hn p₀ p₁ p₂ W hδ)

/-- Chebyshev bound for the likelihood-ratio threshold complement of `macOutputPMF`. -/
theorem chebyshev_not_macThreshold₀₁₂ {n : ℕ} (hn : 1 ≤ n) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {δ : ℝ} (hδ : 0 < δ) :
    let I₀₁₂ := (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal
    (∑ z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      {z | ¬ Real.exp ((n : ℝ) * (I₀₁₂ - δ)) *
          (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) z.2.2.2).toReal <
          (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
      macInfoVariance₀₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
  (chebyshev_not_macThreshold_aux n p₀ p₁ p₂ W fun _ hpos hz ↦
    macBlockInfoDensity₀₁₂_le_of_not_threshold n p₀ p₁ p₂ W hpos hz).trans
    (chebyshev_macBlockInfoDensity₀₁₂ hn p₀ p₁ p₂ W hδ)

end ThresholdChebyshev

end BlockLaws

end InformationTheory

end
