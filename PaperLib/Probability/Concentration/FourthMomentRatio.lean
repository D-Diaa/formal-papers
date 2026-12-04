module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Directional Fourth-Moment Hypercontractivity Ratios for Random Vectors

This module defines directional `L²` and `L⁴` seminorms and the uniform fourth-to-second moment
hypercontractivity ratio `σ = sup_{v ≠ 0} (‖⟪v, Z⟫‖_{L⁴} / ‖⟪v, Z⟫‖_{L²})²` of a random vector `Z`
on a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`, proving finite-dimensional
boundedness under coordinate fourth-moment integrability and directional nondegeneracy, the
universal lower bound `1 ≤ σ`, uniform directional fourth-moment domination
`E[⟪v, Z⟫⁴] ≤ σ² E[⟪v, Z⟫²]²`, and the exact evaluation `σ = √3` for standard Gaussian measures
under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.quadFormL2Norm`,
  `ProbabilityTheory.quadFormL4Norm`,
  `ProbabilityTheory.quadFormFourthMomentRatio`: directional `L²` and `L⁴` seminorms and the
  supremum fourth-to-second moment ratio `σ = sup_{v ≠ 0} (‖⟪v, Z⟫‖_{L⁴} / ‖⟪v, Z⟫‖_{L²})²`.
- `ProbabilityTheory.bddAbove_quadFormFourthMomentRatio`,
  `ProbabilityTheory.quadFormFourthMomentRatio_ge_one`,
  `ProbabilityTheory.integral_inner_pow_four_le_sq_mul_sq`,
  `ProbabilityTheory.quadFormFourthMomentRatio_stdGaussian_id`: boundedness, lower bound `1 ≤ σ`,
  uniform directional fourth-moment domination `E[⟪v, Z⟫⁴] ≤ σ² E[⟪v, Z⟫²]²`, and exact Gaussian
  evaluation `σ = √3`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Directional `L²` and `L⁴` Seminorms and Fourth-Moment Ratio -/

section Definitions

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Directional `L²(μ)` seminorm `√(∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ)` of a random vector `Z` in
`EuclideanSpace ℝ ι` along direction `v`. -/
def quadFormL2Norm (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  √(∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ)

/-- Definitional unfolding of `quadFormL2Norm`. -/
theorem quadFormL2Norm_def (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    quadFormL2Norm μ Z v = √(∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ) := by
  rfl

@[simp, grind =]
theorem quadFormL2Norm_zero (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) :
    quadFormL2Norm μ Z 0 = 0 := by
  simp [quadFormL2Norm]

/-- `quadFormL2Norm μ Z v` is always nonnegative. -/
theorem quadFormL2Norm_nonneg (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ quadFormL2Norm μ Z v := by
  rw [quadFormL2Norm_def]
  exact Real.sqrt_nonneg _

/-- Squaring `quadFormL2Norm μ Z v` recovers the directional second moment
`∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ`. -/
theorem quadFormL2Norm_sq (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    (quadFormL2Norm μ Z v) ^ 2 = ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ := by
  rw [quadFormL2Norm_def]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Positive homogeneity of `quadFormL2Norm` under scalar multiplication. -/
theorem quadFormL2Norm_smul (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (c : ℝ) (v : EuclideanSpace ℝ ι) :
    quadFormL2Norm μ Z (c • v) = |c| * quadFormL2Norm μ Z v := by
  have h : (∫ ω, ⟪c • v, Z ω⟫_ℝ ^ 2 ∂μ) = c ^ 2 * ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ := by
    simp_rw [real_inner_smul_left, mul_pow, integral_const_mul]
  rw [quadFormL2Norm_def, quadFormL2Norm_def, h, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Directional `L⁴(μ)` seminorm `(∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ) ^ (1 / 4)` of a random vector `Z` in
`EuclideanSpace ℝ ι` along direction `v`. -/
def quadFormL4Norm (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  (∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ) ^ ((4 : ℝ)⁻¹)

/-- Definitional unfolding of `quadFormL4Norm`. -/
theorem quadFormL4Norm_def (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    quadFormL4Norm μ Z v = (∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ) ^ ((4 : ℝ)⁻¹) := by
  rfl

@[simp, grind =]
theorem quadFormL4Norm_zero (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) :
    quadFormL4Norm μ Z 0 = 0 := by
  simp [quadFormL4Norm]

/-- `quadFormL4Norm μ Z v` is always nonnegative. -/
theorem quadFormL4Norm_nonneg (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    0 ≤ quadFormL4Norm μ Z v := by
  rw [quadFormL4Norm_def]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

/-- Raising `quadFormL4Norm μ Z v` to the fourth power recovers `∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ`. -/
theorem quadFormL4Norm_pow_four (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    (quadFormL4Norm μ Z v) ^ 4 = ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := by
  have h0 : 0 ≤ ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [quadFormL4Norm_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul h0]
  norm_num

/-- Squaring `quadFormL4Norm μ Z v` yields `√(∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ)`. -/
theorem quadFormL4Norm_sq (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    (quadFormL4Norm μ Z v) ^ 2 = √(∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ) := by
  have h0 : 0 ≤ ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [quadFormL4Norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h0, Real.sqrt_eq_rpow]
  norm_num

/-- Positive homogeneity of `quadFormL4Norm` under scalar multiplication. -/
theorem quadFormL4Norm_smul (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι)
    (c : ℝ) (v : EuclideanSpace ℝ ι) :
    quadFormL4Norm μ Z (c • v) = |c| * quadFormL4Norm μ Z v := by
  have h0 : 0 ≤ ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
  have h : (∫ ω, ⟪c • v, Z ω⟫_ℝ ^ 4 ∂μ) = |c| ^ 4 * ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := by
    have hc4 : c ^ 4 = |c| ^ 4 := by
      have hsq : |c| ^ 2 = c ^ 2 := sq_abs c
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (|c| ^ 2) ^ 2 := by rw [hsq]
        _ = |c| ^ 4 := by ring
    simp_rw [real_inner_smul_left, mul_pow, integral_const_mul, hc4]
  rw [quadFormL4Norm_def, quadFormL4Norm_def, h, Real.mul_rpow (by positivity) h0,
    ← Real.rpow_natCast |c| 4, ← Real.rpow_mul (abs_nonneg c)]
  norm_num

/-- Oliveira's directional fourth-moment hypercontractivity parameter
`σ = sup_{v ≠ 0} (quadFormL4Norm μ Z v / quadFormL2Norm μ Z v) ^ 2`, whose square bounds the
uniform directional kurtosis `sup_{v ≠ 0} E[⟪v, Z⟫⁴] / E[⟪v, Z⟫²]²`. -/
def quadFormFourthMomentRatio (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) : ℝ :=
  sSup ((fun v ↦ (quadFormL4Norm μ Z v / quadFormL2Norm μ Z v) ^ 2) '' {v | v ≠ 0})

/-- Definitional unfolding of `quadFormFourthMomentRatio`. -/
theorem quadFormFourthMomentRatio_def (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) :
    quadFormFourthMomentRatio μ Z =
      sSup ((fun v ↦ (quadFormL4Norm μ Z v / quadFormL2Norm μ Z v) ^ 2) '' {v | v ≠ 0}) := by
  rfl

end Definitions

/-! ### 2. Integrability, Positivity, and Moment-Ratio Properties -/

section MomentRatioProps

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private lemma norm_sq_eq_sum_sq (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ j : ι, (x j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

private lemma integrable_norm_pow_four {μ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ := by
  have hsum : Integrable (fun ω ↦ (Fintype.card ι : ℝ) * ∑ j : ι, (Z ω j) ^ 4) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hZ4 j).const_mul _
  refine hsum.mono' ((continuous_norm.pow 4).measurable.comp_aemeasurable hZ_meas
    |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h0 : 0 ≤ ‖Z ω‖ ^ 4 := by positivity
  rw [Real.norm_of_nonneg h0]
  have h1 : ‖Z ω‖ ^ 4 = (∑ j : ι, (Z ω j) ^ 2) ^ 2 := by
    rw [← norm_sq_eq_sum_sq]
    ring
  rw [h1]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : ι ↦ (Z ω j) ^ 2)
  simp only [Finset.card_univ, ← pow_mul] at hcs
  exact hcs

private lemma integrable_norm_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) μ :=
    (integrable_const (1 : ℝ)).add (integrable_norm_pow_four hZ_meas hZ4)
  refine hdom.mono' ((continuous_norm.pow 2).measurable.comp_aemeasurable hZ_meas
    |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1)]

private lemma integrable_inner_pow_four {μ : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 4) μ := by
  have hdom : Integrable (fun ω ↦ ‖v‖ ^ 4 * ‖Z ω‖ ^ 4) μ :=
    (integrable_norm_pow_four hZ_meas hZ4).const_mul _
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫_ℝ ^ 4) :=
    ((continuous_const.inner continuous_id).pow 4)
  refine hdom.mono' (hcont.measurable.comp_aemeasurable hZ_meas |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcs : |⟪v, Z ω⟫_ℝ| ≤ ‖v‖ * ‖Z ω‖ := abs_real_inner_le_norm v (Z ω)
  have hpow : |⟪v, Z ω⟫_ℝ| ^ 4 ≤ (‖v‖ * ‖Z ω‖) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 4
  have habs4 : |⟪v, Z ω⟫_ℝ| ^ 4 = ⟪v, Z ω⟫_ℝ ^ 4 := by
    calc |⟪v, Z ω⟫_ℝ| ^ 4 = (|⟪v, Z ω⟫_ℝ| ^ 2) ^ 2 := by ring
      _ = (⟪v, Z ω⟫_ℝ ^ 2) ^ 2 := by rw [sq_abs]
      _ = ⟪v, Z ω⟫_ℝ ^ 4 := by ring
  linarith [hpow, habs4, mul_pow ‖v‖ ‖Z ω‖ 4]

private lemma integrable_inner_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ 1 + ⟪v, Z ω⟫_ℝ ^ 4) μ :=
    (integrable_const (1 : ℝ)).add (integrable_inner_pow_four hZ_meas hZ4 v)
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫_ℝ ^ 2) :=
    ((continuous_const.inner continuous_id).pow 2)
  refine hdom.mono' (hcont.measurable.comp_aemeasurable hZ_meas |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (⟪v, Z ω⟫_ℝ ^ 2 - 1)]

private lemma integrable_coord_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4_norm : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ) (j k : ι) :
    Integrable (fun ω ↦ Z ω j * Z ω k) μ := by
  have hdom : Integrable (fun ω ↦ 1 + ‖Z ω‖ ^ 4) μ :=
    (integrable_const (1 : ℝ)).add hZ4_norm
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ x j * x k) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).mul
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k)
  refine hdom.mono' (hcont.measurable.comp_aemeasurable hZ_meas |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hj : (Z ω j) ^ 2 ≤ ‖Z ω‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (Z ω i)) (Finset.mem_univ j)
  have hk : (Z ω k) ^ 2 ≤ ‖Z ω‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (Z ω i)) (Finset.mem_univ k)
  rw [Real.norm_eq_abs]
  have habs : |Z ω j * Z ω k| ≤ ‖Z ω‖ ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|Z ω j| - |Z ω k|), sq_abs (Z ω j), sq_abs (Z ω k),
      abs_nonneg (Z ω j), abs_nonneg (Z ω k)]
  nlinarith [sq_nonneg (‖Z ω‖ ^ 2 - 1)]

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ := by
    refine (hf2.add hg2).mono' (hf_meas.mul hg_meas) (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω),
      abs_nonneg (f ω), abs_nonneg (g ω)]
  set A := √(∫ ω, f ω ^ 2 ∂μ)
  set B := √(∫ ω, g ω ^ 2 ∂μ)
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  by_cases hA : A = 0
  · have hf0 : (fun ω ↦ f ω ^ 2) =ᵐ[μ] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf2).mp ?_
      nlinarith
    have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := by
      filter_upwards [hf0] with ω hω
      have : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [this]
    rw [integral_congr_ae hfg0]
    simp [hA]
  · by_cases hB : B = 0
    · have hg0 : (fun ω ↦ g ω ^ 2) =ᵐ[μ] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hg2).mp ?_
        nlinarith
      have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[μ] 0 := by
        filter_upwards [hg0] with ω hω
        have : g ω = 0 := sq_eq_zero_iff.mp hω
        simp [this]
      rw [integral_congr_ae hfg0]
      simp [hB]
    · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have h_sub : Integrable (fun ω ↦ B ^ 2 * f ω ^ 2 - 2 * A * B * (f ω * g ω)) μ :=
        (hf2.const_mul (B ^ 2)).sub (hfg.const_mul (2 * A * B))
      have h_term3 : Integrable (fun ω ↦ A ^ 2 * g ω ^ 2) μ := hg2.const_mul (A ^ 2)
      have hnonneg : 0 ≤ ∫ ω, (B * f ω - A * g ω) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexpand : ∫ ω, (B * f ω - A * g ω) ^ 2 ∂μ =
          B ^ 2 * (∫ ω, f ω ^ 2 ∂μ) - 2 * A * B * (∫ ω, f ω * g ω ∂μ) +
            A ^ 2 * (∫ ω, g ω ^ 2 ∂μ) := by
        have h1 : (fun ω ↦ (B * f ω - A * g ω) ^ 2) =
            fun ω ↦ (B ^ 2 * f ω ^ 2 - 2 * A * B * (f ω * g ω)) + A ^ 2 * g ω ^ 2 := by
          ext ω; ring
        rw [h1, integral_add h_sub h_term3,
          integral_sub (hf2.const_mul (B ^ 2)) (hfg.const_mul (2 * A * B)),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hexpand, ← hA_sq, ← hB_sq] at hnonneg
      have hAB_pos : 0 < A * B := mul_pos hA_pos hB_pos
      nlinarith

private lemma sq_integral_le_integral_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) μ := by simp
  have h := integral_mul_le_sqrt_mul_sqrt hf.aestronglyMeasurable aestronglyMeasurable_const hf2
    h1_int
  have h1 : (∫ ω, f ω * 1 ∂μ) = ∫ ω, f ω ∂μ := by simp
  have h2 : √(∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ) = 1 := by simp
  rw [h1, h2, mul_one] at h
  have h_neg := integral_mul_le_sqrt_mul_sqrt (f := fun ω ↦ -f ω) hf.neg.aestronglyMeasurable
    aestronglyMeasurable_const (by simpa using hf2) h1_int
  have h1' : (∫ ω, -f ω * 1 ∂μ) = -∫ ω, f ω ∂μ := by simp [integral_neg]
  have h2' : √(∫ ω, (-f ω) ^ 2 ∂μ) = √(∫ ω, f ω ^ 2 ∂μ) := by simp
  rw [h1', h2', h2, mul_one] at h_neg
  have h0 : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (∫ ω, f ω ^ 2 ∂μ)]

private lemma integral_inner_sq_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases h0.eq_or_lt with heq | hpos
  · exfalso
    have hae : (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_inner_sq hZ_meas hZ4 v)).mp heq.symm
    have hae0 : ∀ᵐ ω ∂μ, ⟪v, Z ω⟫_ℝ = 0 := by
      filter_upwards [hae] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hc : μ {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ = 0 := ae_iff.mp hae0
    have hmu1 : μ {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 := by
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = μ Set.univ := by simp
        _ = μ ({ω | ⟪v, Z ω⟫_ℝ = 0} ∪ {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ {ω | ⟪v, Z ω⟫_ℝ = 0} + μ {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ := measure_union_le _ _
        _ = μ {ω | ⟪v, Z ω⟫_ℝ = 0} := by simp [hc]
    have hreal1 : μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 := by
      simp [Measure.real, hmu1]
    exact hv (hnondeg v hreal1)
  · exact hpos

private def covMat (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ ω, Z ω j * Z ω k ∂μ

omit [Fintype ι] in
private lemma covMat_isSymm (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) :
    (covMat μ Z).IsSymm := by
  ext j k
  simp [Matrix.transpose_apply, covMat, mul_comm]

private lemma integral_inner_sq_eq_quad {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ = ∑ j : ι, ∑ k : ι, v j * v k * covMat μ Z j k := by
  have hZ4_norm := integrable_norm_pow_four hZ_meas hZ4
  have hexp : (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 2) =
      fun ω ↦ ∑ j : ι, ∑ k : ι, v j * v k * (Z ω j * Z ω k) := by
    ext ω
    rw [PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_coord_mul hZ_meas hZ4_norm j k).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (integrable_coord_mul hZ_meas hZ4_norm j k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  rfl

/-- Under finite fourth coordinate moments and directional nondegeneracy on a nonempty finite
index type, the set of squared directional `L⁴`/`L²` ratios defining
`quadFormFourthMomentRatio μ Z` is bounded above. -/
theorem bddAbove_quadFormFourthMomentRatio [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0) :
    BddAbove ((fun v ↦ (quadFormL4Norm μ Z v / quadFormL2Norm μ Z v) ^ 2) '' {v | v ≠ 0}) := by
  classical
  let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ∑ j : ι, ∑ k : ι, u j * u k * covMat μ Z j k
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let i₀ : ι := Classical.arbitrary ι
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single i₀ 1, by simp [S]⟩
  obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    simp [h0] at this
  have hq_eq : ∀ u, q u = ∫ ω, ⟪u, Z ω⟫_ℝ ^ 2 ∂μ := fun u ↦
    (integral_inner_sq_eq_quad hZ_meas hZ4 u).symm
  have hm_pos : 0 < q u₀ := by
    rw [hq_eq]
    exact integral_inner_sq_pos hZ_meas hZ4 hnondeg hu₀_ne
  refine ⟨√(∫ ω, ‖Z ω‖ ^ 4 ∂μ) / q u₀, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have huS : u ∈ S := by
    simp [S, u, norm_smul, hv_norm.ne']
  have hv_eq : v = ‖v‖ • u := by
    simp [u, smul_smul, hv_norm.ne']
  have hratio : quadFormL4Norm μ Z v / quadFormL2Norm μ Z v =
      quadFormL4Norm μ Z u / quadFormL2Norm μ Z u := by
    conv_lhs => rw [hv_eq]
    rw [quadFormL4Norm_smul, quadFormL2Norm_smul, abs_of_pos hv_norm,
      mul_div_mul_left _ _ hv_norm.ne']
  rw [hratio, div_pow, quadFormL4Norm_sq, quadFormL2Norm_sq]
  have hden_ge : q u₀ ≤ ∫ ω, ⟪u, Z ω⟫_ℝ ^ 2 ∂μ := by
    rw [← hq_eq]
    exact hu₀_min huS
  have hnum_le : ∫ ω, ⟪u, Z ω⟫_ℝ ^ 4 ∂μ ≤ ∫ ω, ‖Z ω‖ ^ 4 ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (integrable_norm_pow_four hZ_meas hZ4) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hu1 : ‖u‖ = 1 := by simpa [S] using huS
    have hcs : |⟪u, Z ω⟫_ℝ| ≤ ‖Z ω‖ := by
      simpa [hu1] using abs_real_inner_le_norm u (Z ω)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs 4
    have habs4 : |⟪u, Z ω⟫_ℝ| ^ 4 = ⟪u, Z ω⟫_ℝ ^ 4 := by
      calc |⟪u, Z ω⟫_ℝ| ^ 4 = (|⟪u, Z ω⟫_ℝ| ^ 2) ^ 2 := by ring
        _ = (⟪u, Z ω⟫_ℝ ^ 2) ^ 2 := by rw [sq_abs]
        _ = ⟪u, Z ω⟫_ℝ ^ 4 := by ring
    linarith
  exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnum_le) hm_pos hden_ge

/-- For any nondegenerate random vector with finite fourth coordinate moments on a nonempty
finite-dimensional Euclidean space, `1 ≤ quadFormFourthMomentRatio μ Z`. -/
theorem quadFormFourthMomentRatio_ge_one [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0) :
    1 ≤ quadFormFourthMomentRatio μ Z := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let v₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have : v₀ i₀ = 0 := by simp [h0]
    simp [v₀] at this
  have hpos : 0 < ∫ ω, ⟪v₀, Z ω⟫_ℝ ^ 2 ∂μ :=
    integral_inner_sq_pos hZ_meas hZ4 hnondeg hv₀
  have hjensen : (∫ ω, ⟪v₀, Z ω⟫_ℝ ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ⟪v₀, Z ω⟫_ℝ ^ 4 ∂μ := by
    have h24 : (fun ω ↦ (⟪v₀, Z ω⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪v₀, Z ω⟫_ℝ ^ 4 := by
      ext ω; ring
    have h := sq_integral_le_integral_sq (integrable_inner_sq hZ_meas hZ4 v₀)
      (h24.symm ▸ integrable_inner_pow_four hZ_meas hZ4 v₀)
    rwa [h24] at h
  have hsqrt : ∫ ω, ⟪v₀, Z ω⟫_ℝ ^ 2 ∂μ ≤ √(∫ ω, ⟪v₀, Z ω⟫_ℝ ^ 4 ∂μ) := by
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_le_sqrt hjensen
  have h1 : 1 ≤ (quadFormL4Norm μ Z v₀ / quadFormL2Norm μ Z v₀) ^ 2 := by
    rw [div_pow, quadFormL4Norm_sq, quadFormL2Norm_sq]
    exact (one_le_div hpos).mpr hsqrt
  exact h1.trans (le_csSup (bddAbove_quadFormFourthMomentRatio hZ_meas hZ4 hnondeg)
    ⟨v₀, hv₀, rfl⟩)

/-- Uniform directional fourth-moment domination: for every direction `v`,
`∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ ≤ (quadFormFourthMomentRatio μ Z) ^ 2 * (∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ) ^ 2`. -/
theorem integral_inner_pow_four_le_sq_mul_sq [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ ≤
      (quadFormFourthMomentRatio μ Z) ^ 2 * (∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ :=
      integral_inner_sq_pos hZ_meas hZ4 hnondeg hv
    have hle : (quadFormL4Norm μ Z v / quadFormL2Norm μ Z v) ^ 2 ≤
        quadFormFourthMomentRatio μ Z :=
      le_csSup (bddAbove_quadFormFourthMomentRatio hZ_meas hZ4 hnondeg) ⟨v, hv, rfl⟩
    rw [div_pow, quadFormL4Norm_sq, quadFormL2Norm_sq] at hle
    have hmul : √(∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ) ≤
        quadFormFourthMomentRatio μ Z * ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ :=
      (div_le_iff₀ hpos).mp hle
    have h0 : 0 ≤ ∫ ω, ⟪v, Z ω⟫_ℝ ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmul
    nlinarith [Real.mul_self_sqrt h0]

/-- For the canonical standard Gaussian measure on `EuclideanSpace ℝ ι` (`[Nonempty ι]`),
`quadFormFourthMomentRatio (stdGaussian (EuclideanSpace ℝ ι)) id = √3`. -/
theorem quadFormFourthMomentRatio_stdGaussian_id [Nonempty ι] :
    quadFormFourthMomentRatio (stdGaussian (EuclideanSpace ℝ ι)) id = √3 := by
  classical
  have himg : ((fun v : EuclideanSpace ℝ ι ↦
      (quadFormL4Norm (stdGaussian (EuclideanSpace ℝ ι)) id v /
        quadFormL2Norm (stdGaussian (EuclideanSpace ℝ ι)) id v) ^ 2) '' {v | v ≠ 0}) = {√3} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h2 : ∫ ω, ⟪v, ω⟫_ℝ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) = ‖v‖ ^ 2 :=
        TauCeti.Probability.integral_sq_inner_stdGaussian v
      have h4 : ∫ ω, ⟪v, ω⟫_ℝ ^ 4 ∂stdGaussian (EuclideanSpace ℝ ι) = 3 * ‖v‖ ^ 4 :=
        TauCeti.Probability.integral_pow_four_inner_stdGaussian v
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      rw [div_pow, quadFormL4Norm_sq, quadFormL2Norm_sq]
      dsimp only [id]
      rw [h2, h4, show (3 : ℝ) * ‖v‖ ^ 4 = 3 * (‖v‖ ^ 2) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hv_pos.le,
        mul_div_cancel_right₀ _ hv_pos.ne']
    · rintro rfl
      let i₀ : ι := Classical.arbitrary ι
      refine ⟨EuclideanSpace.single i₀ 1, ?_, ?_⟩
      · intro h0
        have : (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 := by simp [h0]
        simp at this
      · have h2 : ∫ ω, ⟪EuclideanSpace.single i₀ (1 : ℝ), ω⟫_ℝ ^ 2
            ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
          simpa using TauCeti.Probability.integral_sq_inner_stdGaussian
            (EuclideanSpace.single i₀ (1 : ℝ))
        have h4 : ∫ ω, ⟪EuclideanSpace.single i₀ (1 : ℝ), ω⟫_ℝ ^ 4
            ∂stdGaussian (EuclideanSpace ℝ ι) = 3 := by
          simpa using TauCeti.Probability.integral_pow_four_inner_stdGaussian
            (EuclideanSpace.single i₀ (1 : ℝ))
        rw [div_pow, quadFormL4Norm_sq, quadFormL2Norm_sq]
        dsimp only [id]
        simp [h2, h4]
  rw [quadFormFourthMomentRatio_def, himg, csSup_singleton]

end MomentRatioProps

end ProbabilityTheory
