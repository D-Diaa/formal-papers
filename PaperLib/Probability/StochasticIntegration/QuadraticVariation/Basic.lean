module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.BrownianMotion.QuadraticVariation

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Discrete Quadratic Covariation, Drift Invariance, and Independent Orthogonality

Discrete quadratic covariation along deterministic finite partitions, the Kunita–Watanabe
inequality, bounded-variation drift invariance for continuous trajectories and Brownian
semimartingales, and orthogonality of independent pre-Brownian motions:

1. **Discrete quadratic covariation (`TauCeti.Probability.quadraticCovariationSum`)**: symmetry,
   bilinearity, diagonal specialization to `TauCeti.Probability.quadraticSum`, polarization and
   parallelogram identities, pathwise Cauchy–Schwarz (Kunita–Watanabe) bounds, and limiting
   Kunita–Watanabe inequalities along pointwise and `TendstoInMeasure` limits.
2. **Bounded-variation drift invariance
   (`ProbabilityTheory.tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn`,
   `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_quadraticSum_add`)**: vanishing covariation
   between continuous paths and bounded-variation paths on `[a, b]` along vanishing-mesh grids,
   vanishing quadratic variation of continuous bounded-variation paths, pathwise quadratic-variation
   invariance under continuous bounded-variation perturbations, and convergence in probability of
   `quadraticSum (B + A)` to `(b : ℝ) - a` for a Brownian motion `B` perturbed by an almost-surely
   continuous bounded-variation drift `A`.
3. **Orthogonality of independent pre-Brownian motions
   (`ProbabilityTheory.IsPreBrownianReal.integral_sq_quadraticCovariationSum`)**: square
   integrability, zero expectation, exact second moment `∑ i, (t (i + 1) - t i) ^ 2`, mesh bound,
   and convergence to `0` in mean square and in probability along vanishing-mesh partitions.

## Main declarations

* `TauCeti.Probability.quadraticCovariationSum`, `TauCeti.Probability.quadraticCovariationSum_def`,
  `TauCeti.Probability.quadraticCovariationSum_apply`,
  `TauCeti.Probability.quadraticCovariationSum_self`,
  `TauCeti.Probability.quadraticCovariationSum_zero`,
  `TauCeti.Probability.quadraticCovariationSum_comm`,
  `TauCeti.Probability.quadraticCovariationSum_add_left`,
  `TauCeti.Probability.quadraticCovariationSum_add_right`,
  `TauCeti.Probability.quadraticCovariationSum_smul_left`,
  `TauCeti.Probability.quadraticCovariationSum_smul_right`,
  `TauCeti.Probability.quadraticCovariationSum_neg_left`,
  `TauCeti.Probability.quadraticCovariationSum_neg_right`,
  `TauCeti.Probability.quadraticCovariationSum_sub_left`,
  `TauCeti.Probability.quadraticCovariationSum_sub_right`,
  `TauCeti.Probability.quadraticCovariationSum_const_left`,
  `TauCeti.Probability.quadraticCovariationSum_const_right`.
* `TauCeti.Probability.quadraticSum_add`, `TauCeti.Probability.quadraticSum_sub`,
  `TauCeti.Probability.four_mul_quadraticCovariationSum`,
  `TauCeti.Probability.sq_quadraticCovariationSum_le`,
  `TauCeti.Probability.abs_quadraticCovariationSum_le`,
  `TauCeti.Probability.sq_le_mul_of_tendsto_quadraticCovariationSum`,
  `TauCeti.Probability.abs_le_sqrt_mul_sqrt_of_tendsto_quadraticCovariationSum`,
  `TauCeti.Probability.ae_sq_le_mul_of_tendstoInMeasure_quadraticCovariationSum`,
  `TauCeti.Probability.ae_abs_le_sqrt_mul_sqrt_of_tendstoInMeasure_quadraticCovariationSum`,
  `TauCeti.Probability.exists_nontrivial_quadraticCovariationSum_witness`.
* `ProbabilityTheory.tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_quadraticCovariationSum_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_quadraticSum_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_sum_sq_add_sub_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.tendsto_quadraticSum_add_sub_of_continuousOn_boundedVariationOn`,
  `ProbabilityTheory.IsBrownianReal.ae_tendsto_quadraticCovariationSum_of_boundedVariationOn`,
  `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_quadraticSum_add`.
* `ProbabilityTheory.IsPreBrownianReal.memLp_quadraticCovariationSum`,
  `ProbabilityTheory.IsPreBrownianReal.integral_quadraticCovariationSum`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sq_quadraticCovariationSum`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sq_quadraticCovariationSum_le`,
  `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_quadraticCovariationSum`,
  `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_quadraticCovariationSum`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-! ### 1. Discrete quadratic covariation, polarization, and Kunita–Watanabe inequality -/

section DiscreteCovariation

variable {Ω : Type*} {n : ℕ}

/-- The discrete quadratic covariation sum of two real-valued processes `X, Y : ℝ≥0 → Ω → ℝ` along
a finite grid `t : Fin (n + 1) → ℝ≥0`, defined at `ω : Ω` by
`∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω)`. -/
def quadraticCovariationSum (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω)

/-- Definitional formula for `quadraticCovariationSum X Y t` as a function on `Ω`. -/
theorem quadraticCovariationSum_def (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X Y t =
      fun ω ↦ ∑ i : Fin n,
        (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω) := by
  rfl

/-- Pointwise evaluation of `quadraticCovariationSum X Y t` at a sample `ω : Ω`. -/
@[simp, grind =]
theorem quadraticCovariationSum_apply (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    quadraticCovariationSum X Y t ω =
      ∑ i : Fin n,
        (X (t i.succ) ω - X (t i.castSucc) ω) * (Y (t i.succ) ω - Y (t i.castSucc) ω) := by
  rfl

/-- Diagonal specialization: the discrete quadratic covariation of `X` with itself equals
`quadraticSum X t`. -/
@[simp, grind =]
theorem quadraticCovariationSum_self (X : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X X t = quadraticSum X t := by
  ext ω; simp [quadraticSum_def, sq]

/-- On a trivial one-point grid `Fin 1 → ℝ≥0`, the discrete quadratic covariation vanishes. -/
@[simp, grind =]
theorem quadraticCovariationSum_zero (X Y : ℝ≥0 → Ω → ℝ) (t : Fin 1 → ℝ≥0) :
    quadraticCovariationSum X Y t = 0 := by
  ext ω; simp

/-- Symmetry of discrete quadratic covariation in the two processes. -/
theorem quadraticCovariationSum_comm (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X Y t = quadraticCovariationSum Y X t := by
  ext ω; simp only [quadraticCovariationSum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Additivity of `quadraticCovariationSum` in its first process argument. -/
theorem quadraticCovariationSum_add_left (X₁ X₂ Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum (X₁ + X₂) Y t =
      quadraticCovariationSum X₁ Y t + quadraticCovariationSum X₂ Y t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `quadraticCovariationSum` in its second process argument. -/
theorem quadraticCovariationSum_add_right (X Y₁ Y₂ : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X (Y₁ + Y₂) t =
      quadraticCovariationSum X Y₁ t + quadraticCovariationSum X Y₂ t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `quadraticCovariationSum` in its first process argument. -/
theorem quadraticCovariationSum_smul_left (c : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum (c • X) Y t = c • quadraticCovariationSum X Y t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `quadraticCovariationSum` in its second process argument. -/
theorem quadraticCovariationSum_smul_right (c : ℝ) (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X (c • Y) t = c • quadraticCovariationSum X Y t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation in the first argument of `quadraticCovariationSum`. -/
@[simp, grind =]
theorem quadraticCovariationSum_neg_left (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum (-X) Y t = -quadraticCovariationSum X Y t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation in the second argument of `quadraticCovariationSum`. -/
@[simp, grind =]
theorem quadraticCovariationSum_neg_right (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X (-Y) t = -quadraticCovariationSum X Y t := by
  ext ω; simp only [quadraticCovariationSum_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction in the first argument of `quadraticCovariationSum`. -/
theorem quadraticCovariationSum_sub_left (X₁ X₂ Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum (X₁ - X₂) Y t =
      quadraticCovariationSum X₁ Y t - quadraticCovariationSum X₂ Y t := by
  rw [sub_eq_add_neg, quadraticCovariationSum_add_left, quadraticCovariationSum_neg_left,
    sub_eq_add_neg]

/-- Subtraction in the second argument of `quadraticCovariationSum`. -/
theorem quadraticCovariationSum_sub_right (X Y₁ Y₂ : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X (Y₁ - Y₂) t =
      quadraticCovariationSum X Y₁ t - quadraticCovariationSum X Y₂ t := by
  rw [sub_eq_add_neg, quadraticCovariationSum_add_right, quadraticCovariationSum_neg_right,
    sub_eq_add_neg]

/-- Time-constant processes have zero quadratic covariation on the left with any process. -/
@[simp]
theorem quadraticCovariationSum_const_left (ξ : Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum (fun _ ↦ ξ) Y t = 0 := by
  ext ω; simp

/-- Time-constant processes have zero quadratic covariation on the right with any process. -/
@[simp]
theorem quadraticCovariationSum_const_right (X : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) :
    quadraticCovariationSum X (fun _ ↦ ξ) t = 0 := by
  ext ω; simp

/-- Quadratic expansion of `quadraticSum (X + Y)` in terms of `quadraticCovariationSum X Y`. -/
theorem quadraticSum_add (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    quadraticSum (X + Y) t ω =
      quadraticSum X t ω + 2 * quadraticCovariationSum X Y t ω + quadraticSum Y t ω := by
  simp only [← quadraticCovariationSum_self, quadraticCovariationSum_add_left,
    quadraticCovariationSum_add_right, quadraticCovariationSum_comm Y X, Pi.add_apply]
  ring

/-- Quadratic expansion of `quadraticSum (X - Y)` in terms of `quadraticCovariationSum X Y`. -/
theorem quadraticSum_sub (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    quadraticSum (X - Y) t ω =
      quadraticSum X t ω - 2 * quadraticCovariationSum X Y t ω + quadraticSum Y t ω := by
  simp only [← quadraticCovariationSum_self, quadraticCovariationSum_sub_left,
    quadraticCovariationSum_sub_right, quadraticCovariationSum_comm Y X, Pi.sub_apply]
  ring

/-- Polarization identity expressing `4 * quadraticCovariationSum X Y t ω` as the difference of
`quadraticSum (X + Y) t ω` and `quadraticSum (X - Y) t ω`. -/
theorem four_mul_quadraticCovariationSum (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    4 * quadraticCovariationSum X Y t ω = quadraticSum (X + Y) t ω - quadraticSum (X - Y) t ω := by
  rw [quadraticSum_add, quadraticSum_sub]; ring

/-- **Pathwise Kunita–Watanabe (squared Cauchy–Schwarz) inequality** on finite grids. -/
theorem sq_quadraticCovariationSum_le (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    (quadraticCovariationSum X Y t ω) ^ 2 ≤ quadraticSum X t ω * quadraticSum Y t ω := by
  simp only [quadraticCovariationSum_apply, quadraticSum_def]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ X (t i.succ) ω - X (t i.castSucc) ω)
    (fun i : Fin n ↦ Y (t i.succ) ω - Y (t i.castSucc) ω)

/-- **Pathwise Kunita–Watanabe inequality** on finite grids. -/
theorem abs_quadraticCovariationSum_le (X Y : ℝ≥0 → Ω → ℝ) (t : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    |quadraticCovariationSum X Y t ω| ≤
      Real.sqrt (quadraticSum X t ω) * Real.sqrt (quadraticSum Y t ω) := by
  rw [← Real.sqrt_mul (quadraticSum_nonneg X t ω), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_quadraticCovariationSum_le X Y t ω)

/-- Limiting pointwise squared Kunita–Watanabe inequality along any nontrivial filter. -/
theorem sq_le_mul_of_tendsto_quadraticCovariationSum
    {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {qXY qX qY : ℝ}
    (hXY : Tendsto (fun k ↦ quadraticCovariationSum X Y (grid k) ω) l (𝓝 qXY))
    (hX : Tendsto (fun k ↦ quadraticSum X (grid k) ω) l (𝓝 qX))
    (hY : Tendsto (fun k ↦ quadraticSum Y (grid k) ω) l (𝓝 qY)) :
    qXY ^ 2 ≤ qX * qY :=
  le_of_tendsto_of_tendsto (hXY.pow 2) (hX.mul hY)
    (Eventually.of_forall fun k ↦ sq_quadraticCovariationSum_le X Y (grid k) ω)

/-- Limiting pointwise Kunita–Watanabe inequality along any nontrivial filter. -/
theorem abs_le_sqrt_mul_sqrt_of_tendsto_quadraticCovariationSum
    {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {qXY qX qY : ℝ}
    (hXY : Tendsto (fun k ↦ quadraticCovariationSum X Y (grid k) ω) l (𝓝 qXY))
    (hX : Tendsto (fun k ↦ quadraticSum X (grid k) ω) l (𝓝 qX))
    (hY : Tendsto (fun k ↦ quadraticSum Y (grid k) ω) l (𝓝 qY)) :
    |qXY| ≤ Real.sqrt qX * Real.sqrt qY :=
  le_of_tendsto_of_tendsto hXY.abs
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hX).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp hY))
    (Eventually.of_forall fun k ↦ abs_quadraticCovariationSum_le X Y (grid k) ω)

/-- Limiting almost-everywhere squared Kunita–Watanabe inequality along any countably generated
nontrivial filter under `TendstoInMeasure`. -/
theorem ae_sq_le_mul_of_tendstoInMeasure_quadraticCovariationSum
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {qXY qX qY : Ω → ℝ}
    (hXY : TendstoInMeasure P (fun k ↦ quadraticCovariationSum X Y (grid k)) l qXY)
    (hX : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l qX)
    (hY : TendstoInMeasure P (fun k ↦ quadraticSum Y (grid k)) l qY) :
    ∀ᵐ ω ∂P, (qXY ω) ^ 2 ≤ qX ω * qY ω := by
  obtain ⟨u₁, hu₁, haeXY⟩ := hXY.exists_seq_tendsto_ae'
  obtain ⟨u₂, hu₂, haeX⟩ := (hX.comp hu₁).exists_seq_tendsto_ae
  obtain ⟨u₃, hu₃, haeY⟩ := ((hY.comp hu₁).comp hu₂.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [haeXY, haeX, haeY] with ω hωXY hωX hωY
  exact sq_le_mul_of_tendsto_quadraticCovariationSum (grid := fun m ↦ grid (u₁ (u₂ (u₃ m))))
    ((hωXY.comp hu₂.tendsto_atTop).comp hu₃.tendsto_atTop) (hωX.comp hu₃.tendsto_atTop) hωY

/-- Limiting almost-everywhere Kunita–Watanabe inequality along any countably generated nontrivial
filter under `TendstoInMeasure`. -/
theorem ae_abs_le_sqrt_mul_sqrt_of_tendstoInMeasure_quadraticCovariationSum
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {qXY qX qY : Ω → ℝ}
    (hXY : TendstoInMeasure P (fun k ↦ quadraticCovariationSum X Y (grid k)) l qXY)
    (hX : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l qX)
    (hY : TendstoInMeasure P (fun k ↦ quadraticSum Y (grid k)) l qY) :
    ∀ᵐ ω ∂P, |qXY ω| ≤ Real.sqrt (qX ω) * Real.sqrt (qY ω) := by
  obtain ⟨u₁, hu₁, haeXY⟩ := hXY.exists_seq_tendsto_ae'
  obtain ⟨u₂, hu₂, haeX⟩ := (hX.comp hu₁).exists_seq_tendsto_ae
  obtain ⟨u₃, hu₃, haeY⟩ := ((hY.comp hu₁).comp hu₂.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [haeXY, haeX, haeY] with ω hωXY hωX hωY
  exact abs_le_sqrt_mul_sqrt_of_tendsto_quadraticCovariationSum
    (grid := fun m ↦ grid (u₁ (u₂ (u₃ m))))
    ((hωXY.comp hu₂.tendsto_atTop).comp hu₃.tendsto_atTop) (hωX.comp hu₃.tendsto_atTop) hωY

end DiscreteCovariation

/-- **Deterministic `[Nontrivial]` non-vacuity and separation witness for
`quadraticCovariationSum`.** On the nontrivial sample space `ℝ` and the monotone two-step grid
`(0, 1, 2)`, there exist processes `X, Y : ℝ≥0 → ℝ → ℝ` with strictly positive quadratic variation
`2` at `ω = 1` such that `quadraticCovariationSum X X t 1 = 2 ≠ 0` (saturating the Kunita–Watanabe
bound) whereas `quadraticCovariationSum X Y t 1 = 0` (strict Kunita–Watanabe inequality). -/
theorem exists_nontrivial_quadraticCovariationSum_witness :
    Nontrivial ℝ ∧
      ∃ (X Y : ℝ≥0 → ℝ → ℝ) (t : Fin 3 → ℝ≥0),
        Monotone t ∧
        quadraticSum X t 1 = 2 ∧
        quadraticSum Y t 1 = 2 ∧
        quadraticCovariationSum X X t 1 = 2 ∧
        quadraticCovariationSum X Y t 1 = 0 := by
  refine ⟨inferInstance, fun s ω ↦ ω * (s : ℝ), fun s ω ↦ ω * (1 - |(s : ℝ) - 1|),
    fun j ↦ (j : ℝ≥0), fun i j hij ↦ Nat.cast_le.mpr hij, ?_, ?_, ?_, ?_⟩
  · norm_num [quadraticSum_def, Fin.sum_univ_two]
  · norm_num [quadraticSum_def, Fin.sum_univ_two]
  · simp
  · simp [Fin.sum_univ_two]

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### 2. Bounded-variation drift invariance (deterministic and Brownian semimartingale) -/

section BoundedVariationDrift

private lemma sum_abs_sub_le_toReal_eVariationOn {a b : ℝ≥0} {v : ℝ≥0 → ℝ}
    (hv : BoundedVariationOn v (Set.Icc a b)) {n : ℕ} {t : Fin (n + 1) → ℝ≥0}
    (ht : Monotone t) (ht0 : t 0 = a) (htn : t (Fin.last n) = b) :
    ∑ i : Fin n, |v (t i.succ) - v (t i.castSucc)| ≤ (eVariationOn v (Set.Icc a b)).toReal := by
  let u : ℕ → ℝ≥0 := fun j ↦ if hj : j ≤ n then t ⟨j, Nat.lt_succ_of_le hj⟩ else b
  have hu_mono : MonotoneOn u (Set.Iic n) := fun i hi j hj hij ↦ by
    rw [Set.mem_Iic] at hi hj; simp only [u, hi, hj, ↓reduceDIte]; exact ht (Fin.mk_le_mk.mpr hij)
  have hu_mem : ∀ j ≤ n, u j ∈ Set.Icc a b := fun j hj ↦ by
    simp only [u, hj, ↓reduceDIte, Set.mem_Icc]
    exact ⟨ht0 ▸ ht (Fin.zero_le _), htn ▸ ht (Fin.le_last _)⟩
  have hle := eVariationOn.sum_le_of_monotoneOn_Iic (f := v) hu_mono hu_mem
  have heq : ∑ i ∈ Finset.range n, edist (v (u (i + 1))) (v (u i)) =
      ENNReal.ofReal (∑ i : Fin n, |v (t i.succ) - v (t i.castSucc)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : (i : ℕ) + 1 ≤ n := i.isLt
    have hi0 : (i : ℕ) ≤ n := i.isLt.le
    simp only [u, hi1, hi0, ↓reduceDIte, edist_dist, Real.dist_eq]; rfl
  rw [heq] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hv).mp hle

private lemma tendstoInMeasure_add_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ l g₁) (h₂ : TendstoInMeasure P f₂ l g₂) :
    TendstoInMeasure P (fun k ω ↦ f₁ k ω + f₂ k ω) l (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto (fun i ↦ P {x | ε / 2 ≤ ‖f₁ i x - g₁ x‖} +
      P {x | ε / 2 ≤ ‖f₂ i x - g₂ x‖}) l (𝓝 0) := by
    simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have htri : |f₁ k ω + f₂ k ω - (g₁ ω + g₂ ω)| ≤ |f₁ k ω - g₁ ω| + |f₂ k ω - g₂ ω| := by
    convert abs_add_le (f₁ k ω - g₁ ω) (f₂ k ω - g₂ ω) using 2; ring
  linarith

/-- **Vanishing discrete covariation of a continuous trajectory with a bounded-variation path.**
For `x, v : ℝ≥0 → ℝ` with `x` continuous on `Set.Icc a b` and `v` of bounded variation on
`Set.Icc a b`, the discrete covariation sums along any vanishing-mesh family of monotone grids on
`[a, b]` converge to `0`. -/
theorem tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {x v : ℝ≥0 → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hv : BoundedVariationOn v (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      (x (grid k i.succ) - x (grid k i.castSucc)) *
        (v (grid k i.succ) - v (grid k i.castSucc))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : ℝ := (eVariationOn v (Set.Icc a b)).toReal
  have hV_pos : 0 < V + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  obtain ⟨γ, hγ, hux_γ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) (ε / (V + 1)) (div_pos hε hV_pos)
  filter_upwards [hδ.eventually (gt_mem_nhds hγ)] with k hk
  rw [Real.dist_eq, sub_zero]
  have hmem (j : Fin (N k + 1)) : grid k j ∈ Set.Icc a b :=
    ⟨ha k ▸ ht k (Fin.zero_le j), hb k ▸ ht k (Fin.le_last j)⟩
  calc |∑ i : Fin (N k), (x (grid k i.succ) - x (grid k i.castSucc)) *
          (v (grid k i.succ) - v (grid k i.castSucc))|
      ≤ ∑ i : Fin (N k), |(x (grid k i.succ) - x (grid k i.castSucc)) *
          (v (grid k i.succ) - v (grid k i.castSucc))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (N k), (ε / (V + 1)) * |v (grid k i.succ) - v (grid k i.castSucc)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hle : (grid k i.castSucc : ℝ) ≤ grid k i.succ := by
          exact_mod_cast ht k (Fin.castSucc_le_succ i)
        have hdist : dist (grid k i.succ) (grid k i.castSucc) < γ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (hmesh k i).trans_lt hk
        exact (by simpa [Real.dist_eq] using hux_γ _ (hmem i.succ) _ (hmem i.castSucc) hdist :
          |x (grid k i.succ) - x (grid k i.castSucc)| < ε / (V + 1)).le
    _ = (ε / (V + 1)) * ∑ i : Fin (N k), |v (grid k i.succ) - v (grid k i.castSucc)| := by
        rw [← Finset.mul_sum]
    _ ≤ (ε / (V + 1)) * V := by
        gcongr; exact sum_abs_sub_le_toReal_eVariationOn hv (ht k) (ha k) (hb k)
    _ < (ε / (V + 1)) * (V + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε hV_pos.ne'

/-- Process form of `tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn` at a fixed sample
point `ω`. -/
theorem tendsto_quadraticCovariationSum_of_continuousOn_boundedVariationOn
    {Ω ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {X A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : ContinuousOn (X · ω) (Set.Icc a b)) (hA : BoundedVariationOn (A · ω) (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ quadraticCovariationSum X A (grid k) ω) l (𝓝 0) :=
  tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn hX hA ht ha hb hmesh hδ

/-- A continuous path of bounded variation on `Set.Icc a b` has vanishing discrete quadratic
variation along every vanishing-mesh family of monotone grids. -/
theorem tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {v : ℝ≥0 → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc a b)) (hv : BoundedVariationOn v (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i : Fin (N k), (v (grid k i.succ) - v (grid k i.castSucc)) ^ 2)
      l (𝓝 0) := by
  simpa only [sq] using
    tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn hv_cont hv ht ha hb hmesh hδ

/-- Process form of `tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn` at `ω`. -/
theorem tendsto_quadraticSum_of_continuousOn_boundedVariationOn
    {Ω ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA_cont : ContinuousOn (A · ω) (Set.Icc a b)) (hA : BoundedVariationOn (A · ω) (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ quadraticSum A (grid k) ω) l (𝓝 0) := by
  simpa only [quadraticSum_def] using
    tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn hA_cont hA ht ha hb hmesh hδ

/-- **Deterministic quadratic-variation drift invariance.** Perturbing a continuous trajectory `x`
on `Set.Icc a b` by a continuous bounded-variation trajectory `v` changes the discrete quadratic
variation by an error converging to `0` along vanishing-mesh monotone grids. -/
theorem tendsto_sum_sq_add_sub_of_continuousOn_boundedVariationOn
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {x v : ℝ≥0 → ℝ}
    (hx : ContinuousOn x (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv : BoundedVariationOn v (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦
      ∑ i : Fin (N k),
        ((x (grid k i.succ) + v (grid k i.succ)) -
          (x (grid k i.castSucc) + v (grid k i.castSucc))) ^ 2 -
      ∑ i : Fin (N k), (x (grid k i.succ) - x (grid k i.castSucc)) ^ 2) l (𝓝 0) := by
  have hcov := tendsto_sum_mul_sub_of_continuousOn_boundedVariationOn hx hv ht ha hb hmesh hδ
  have hqv := tendsto_sum_sq_sub_of_continuousOn_boundedVariationOn hv_cont hv ht ha hb hmesh hδ
  have hlin : Tendsto (fun k ↦
      2 * (∑ i : Fin (N k), (x (grid k i.succ) - x (grid k i.castSucc)) *
        (v (grid k i.succ) - v (grid k i.castSucc))) +
      ∑ i : Fin (N k), (v (grid k i.succ) - v (grid k i.castSucc)) ^ 2) l (𝓝 0) := by
    simpa using (hcov.const_mul 2).add hqv
  refine hlin.congr fun k ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, eq_sub_iff_add_eq', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Process form of `tendsto_sum_sq_add_sub_of_continuousOn_boundedVariationOn` at `ω`. -/
theorem tendsto_quadraticSum_add_sub_of_continuousOn_boundedVariationOn
    {Ω ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} {X A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : ContinuousOn (X · ω) (Set.Icc a b)) (hA_cont : ContinuousOn (A · ω) (Set.Icc a b))
    (hA : BoundedVariationOn (A · ω) (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ quadraticSum (X + A) (grid k) ω - quadraticSum X (grid k) ω) l (𝓝 0) := by
  simpa only [quadraticSum_def, Pi.add_apply] using
    tendsto_sum_sq_add_sub_of_continuousOn_boundedVariationOn hX hA_cont hA ht ha hb hmesh hδ

namespace IsBrownianReal

/-- For a Brownian motion `B` and any process `A` whose sample paths have almost surely bounded
variation on `Set.Icc a b`, `quadraticCovariationSum B A (grid k)` converges almost surely to `0`
along any vanishing-mesh family of monotone grids. -/
theorem ae_tendsto_quadraticCovariationSum_of_boundedVariationOn
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B A : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {a b : ℝ≥0}
    (hA : ∀ᵐ ω ∂P, BoundedVariationOn (A · ω) (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ι → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ quadraticCovariationSum B A (grid k) ω) l (𝓝 0) := by
  filter_upwards [hB.cont, hA] with ω hBω hAω
  exact tendsto_quadraticCovariationSum_of_continuousOn_boundedVariationOn
    hBω.continuousOn hAω ht ha hb hmesh hδ

/-- **Semimartingale quadratic-variation drift invariance.** If `B` is a Brownian motion under `P`
and `A` has almost surely continuous paths of bounded variation on `Set.Icc a b` with measurable
evaluations, then `quadraticSum (B + A) (grid k)` converges in `P`-measure to `(b : ℝ) - a` as
`k → ∞` along any vanishing-mesh sequence of monotone grids. -/
theorem tendstoInMeasure_quadraticSum_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B A : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P)
    {N : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0} {a b : ℝ≥0}
    (hA_meas : ∀ t, AEMeasurable (A t) P)
    (hA : ∀ᵐ ω ∂P, ContinuousOn (A · ω) (Set.Icc a b) ∧ BoundedVariationOn (A · ω) (Set.Icc a b))
    (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ quadraticSum (B + A) (grid k)) atTop (fun _ ↦ (b : ℝ) - a) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_inm := hB.toIsPreBrownianReal.tendstoInMeasure_quadraticSum ht ha hb hmesh hδ
  let diff (k : ℕ) (ω : Ω) : ℝ := quadraticSum (B + A) (grid k) ω - quadraticSum B (grid k) ω
  have hdiff_meas (k : ℕ) : AEStronglyMeasurable (diff k) P := by
    have hBA_meas : AEStronglyMeasurable (quadraticSum (B + A) (grid k)) P := by
      rw [quadraticSum_def]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      exact (((hB.aemeasurable _).add (hA_meas _)).sub
        ((hB.aemeasurable _).add (hA_meas _))).aestronglyMeasurable.pow 2
    exact hBA_meas.sub (hB.memLp_quadraticSum (grid k)).aestronglyMeasurable
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ diff k ω) atTop (𝓝 0) := by
    filter_upwards [hB.cont, hA] with ω hBω ⟨hA_cont, hA_bv⟩
    exact tendsto_quadraticSum_add_sub_of_continuousOn_boundedVariationOn
      hBω.continuousOn hA_cont hA_bv ht ha hb hmesh hδ
  have hsum := tendstoInMeasure_add_real hB_inm (tendstoInMeasure_of_tendsto_ae hdiff_meas hdiff_ae)
  refine (hsum.congr_left fun k ↦ Eventually.of_forall fun ω ↦ ?_).congr_right
    (Eventually.of_forall fun _ ↦ add_zero _)
  dsimp [diff]; ring

end IsBrownianReal

end BoundedVariationDrift

/-! ### 3. Orthogonality of independent pre-Brownian motions -/

namespace IsPreBrownianReal

section IndependentOrthogonality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B₁ B₂ : ℝ≥0 → Ω → ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ≥0}

private lemma indepFun_sub_sub (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (u v : ℝ≥0) :
    IndepFun (fun ω ↦ B₁ v ω - B₁ u ω) (fun ω ↦ B₂ v ω - B₂ u ω) P :=
  hind.comp ((measurable_pi_apply v).sub (measurable_pi_apply u))
    ((measurable_pi_apply v).sub (measurable_pi_apply u))

/-- The discrete quadratic covariation of two pre-Brownian motions is square-integrable on any
finite grid (without requiring independence or grid monotonicity). -/
theorem memLp_quadraticCovariationSum (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (t : Fin (n + 1) → ℝ≥0) :
    MemLp (quadraticCovariationSum B₁ B₂ t) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  rw [quadraticCovariationSum_def]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have h₁ : MemLp (B₁ (t i.succ) - B₁ (t i.castSucc)) 4 P :=
    (hB₁.hasLaw_sub (t i.succ) (t i.castSucc)).memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have h₂ : MemLp (B₂ (t i.succ) - B₂ (t i.castSucc)) 4 P :=
    (hB₂.hasLaw_sub (t i.succ) (t i.castSucc)).memLp (memLp_id_gaussianReal' 4 (by norm_num))
  simpa only [Pi.mul_def, Pi.sub_def] using (h₁.mul h₂ : MemLp (_ * _) 2 P)

/-- Independent pre-Brownian motions have zero expected discrete quadratic covariation on any
finite grid. -/
theorem integral_quadraticCovariationSum (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (t : Fin (n + 1) → ℝ≥0) :
    ∫ ω, quadraticCovariationSum B₁ B₂ t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  have hL₁ (i : Fin n) : MemLp (fun ω ↦ B₁ (t i.succ) ω - B₁ (t i.castSucc) ω) 2 P :=
    (hB₁.hasLaw_sub (t i.succ) (t i.castSucc)).memLp (memLp_id_gaussianReal 2)
  have hL₂ (i : Fin n) : MemLp (fun ω ↦ B₂ (t i.succ) ω - B₂ (t i.castSucc) ω) 2 P :=
    (hB₂.hasLaw_sub (t i.succ) (t i.castSucc)).memLp (memLp_id_gaussianReal 2)
  simp_rw [quadraticCovariationSum_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ?_]
  swap
  · exact (hL₁ i).integrable_mul (hL₂ i)
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hfac := (indepFun_sub_sub hind (t i.castSucc) (t i.succ)).integral_fun_mul_eq_mul_integral
    (hL₁ i).aestronglyMeasurable (hL₂ i).aestronglyMeasurable
  have hm₁ : ∫ ω, B₁ (t i.succ) ω - B₁ (t i.castSucc) ω ∂P = 0 := by
    simpa only [Pi.sub_apply] using
      (hB₁.hasLaw_sub (t i.succ) (t i.castSucc)).integral_eq.trans integral_id_gaussianReal
  rw [hfac, hm₁, zero_mul]

/-- **Second moment of discrete quadratic covariation of independent pre-Brownian motions.**
Along any monotone grid `t : Fin (n + 1) → ℝ≥0`,
`∫ ω, (quadraticCovariationSum B₁ B₂ t ω) ^ 2 ∂P =
∑ i : Fin n, ((t i.succ : ℝ) - t i.castSucc) ^ 2`. -/
theorem integral_sq_quadraticCovariationSum (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (ht : Monotone t) :
    ∫ ω, (quadraticCovariationSum B₁ B₂ t ω) ^ 2 ∂P =
      ∑ i : Fin n, ((t i.succ : ℝ) - t i.castSucc) ^ 2 := by
  have : IsProbabilityMeasure P := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  let Δ₁ : Fin n → Ω → ℝ := fun i ω ↦ B₁ (t i.succ) ω - B₁ (t i.castSucc) ω
  let Δ₂ : Fin n → Ω → ℝ := fun i ω ↦ B₂ (t i.succ) ω - B₂ (t i.castSucc) ω
  let Z : Fin n → Ω → ℝ := fun i ω ↦ Δ₁ i ω * Δ₂ i ω
  have hind_sub (i : Fin n) : IndepFun (Δ₁ i) (Δ₂ i) P :=
    indepFun_sub_sub hind (t i.castSucc) (t i.succ)
  have hL₁ (i : Fin n) : MemLp (Δ₁ i) 2 P :=
    (hB₁.hasLaw_sub_of_le (ht (Fin.castSucc_le_succ i))).memLp (memLp_id_gaussianReal 2)
  have hL₂ (i : Fin n) : MemLp (Δ₂ i) 2 P :=
    (hB₂.hasLaw_sub_of_le (ht (Fin.castSucc_le_succ i))).memLp (memLp_id_gaussianReal 2)
  have hZ (i : Fin n) : MemLp (Z i) 2 P := by
    have hi := ((hind_sub i).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2)).integrable_mul (hL₁ i).integrable_sq (hL₂ i).integrable_sq
    exact (memLp_two_iff_integrable_sq ((hL₁ i).aestronglyMeasurable.mul
      (hL₂ i).aestronglyMeasurable)).2
      (by simpa only [Pi.mul_def, Function.comp_apply, id_eq, mul_pow] using hi)
  have hmean₁ (i : Fin n) : ∫ ω, Δ₁ i ω ∂P = 0 := by
    simpa only [Pi.sub_apply] using
      (hB₁.hasLaw_sub_of_le (ht (Fin.castSucc_le_succ i))).integral_eq.trans
        integral_id_gaussianReal
  have hpair (i j : Fin n) (hij : i ≠ j) : ∫ ω, Z i ω * Z j ω ∂P = 0 := by
    let ψ : (ℝ≥0 → ℝ) → ℝ := fun f ↦
      (f (t i.succ) - f (t i.castSucc)) * (f (t j.succ) - f (t j.castSucc))
    have hψ : Measurable ψ := by
      change Measurable fun f : ℝ≥0 → ℝ ↦
        (f (t i.succ) - f (t i.castSucc)) * (f (t j.succ) - f (t j.castSucc))
      fun_prop
    have h12 : Integrable (fun ω ↦ Δ₁ i ω * Δ₁ j ω) P := (hL₁ i).integrable_mul (hL₁ j)
    have h22 : Integrable (fun ω ↦ Δ₂ i ω * Δ₂ j ω) P := (hL₂ i).integrable_mul (hL₂ j)
    have hind_ij : IndepFun (fun ω ↦ Δ₁ i ω * Δ₁ j ω) (fun ω ↦ Δ₂ i ω * Δ₂ j ω) P :=
      hind.comp hψ hψ
    have hfac := hind_ij.integral_fun_mul_eq_mul_integral
      h12.aestronglyMeasurable h22.aestronglyMeasurable
    change ∫ ω, (Δ₁ i ω * Δ₁ j ω) * (Δ₂ i ω * Δ₂ j ω) ∂P =
      (∫ ω, Δ₁ i ω * Δ₁ j ω ∂P) * ∫ ω, Δ₂ i ω * Δ₂ j ω ∂P at hfac
    have hf1 := ((hB₁.hasIndepIncrements n t ht).indepFun hij).integral_fun_mul_eq_mul_integral
      (hL₁ i).aestronglyMeasurable (hL₁ j).aestronglyMeasurable
    change ∫ ω, Δ₁ i ω * Δ₁ j ω ∂P = (∫ ω, Δ₁ i ω ∂P) * ∫ ω, Δ₁ j ω ∂P at hf1
    have hrew : (fun ω ↦ Z i ω * Z j ω) = fun ω ↦ (Δ₁ i ω * Δ₁ j ω) * (Δ₂ i ω * Δ₂ j ω) := by
      ext ω; dsimp [Z]; ring
    rw [hrew, hfac, hf1, hmean₁ i, zero_mul, zero_mul]
  have hiso := TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
    (X := Z) (s := Finset.univ)
    (fun i _ j _ ↦ by simpa only [Real.inner_apply, Pi.mul_def] using (hZ i).integrable_mul (hZ j))
    (fun i _ j _ hij ↦ by simpa only [Real.inner_apply] using hpair i j hij)
  simp only [Real.norm_eq_abs, sq_abs] at hiso
  change ∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂P = _
  rw [hiso]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (fun ω ↦ Z i ω ^ 2) = fun ω ↦ Δ₁ i ω ^ 2 * Δ₂ i ω ^ 2 := by ext ω; dsimp [Z]; ring
  rw [hsq]
  have hfac := ((hind_sub i).comp (measurable_id.pow_const 2)
    (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      (hL₁ i).integrable_sq.aestronglyMeasurable (hL₂ i).integrable_sq.aestronglyMeasurable
  simp only [Function.comp_apply, id_eq] at hfac
  rw [hfac, hB₁.integral_sq_sub_of_le (ht (Fin.castSucc_le_succ i)),
    hB₂.integral_sq_sub_of_le (ht (Fin.castSucc_le_succ i)), sq]

/-- Mesh bound for the second moment of discrete quadratic covariation of independent pre-Brownian
motions. -/
theorem integral_sq_quadraticCovariationSum_le (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    (ht : Monotone t) {δ : ℝ} (hmesh : ∀ i : Fin n, (t i.succ : ℝ) - t i.castSucc ≤ δ) :
    ∫ ω, (quadraticCovariationSum B₁ B₂ t ω) ^ 2 ∂P ≤
      ((t (Fin.last n) : ℝ) - t 0) * δ := by
  rw [hB₁.integral_sq_quadraticCovariationSum hB₂ hind ht]
  have hsum := Fin.sum_univ_succ_sub_castSucc (fun i ↦ (t i : ℝ))
  calc ∑ i : Fin n, ((t i.succ : ℝ) - t i.castSucc) ^ 2
      ≤ ∑ i : Fin n, ((t i.succ : ℝ) - t i.castSucc) * δ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 ≤ (t i.succ : ℝ) - t i.castSucc :=
          sub_nonneg.mpr (by exact_mod_cast ht (Fin.castSucc_le_succ i))
        nlinarith [mul_le_mul_of_nonneg_left (hmesh i) hpos]
    _ = ((t (Fin.last n) : ℝ) - t 0) * δ := by rw [← Finset.sum_mul, hsum]

/-- Mean-square convergence to `0` of `quadraticCovariationSum B₁ B₂ (grid k)` for independent
pre-Brownian motions along any bounded-horizon vanishing-mesh family of monotone grids. -/
theorem tendsto_integral_sq_quadraticCovariationSum (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {T : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (hT : ∀ k, grid k (Fin.last (N k)) ≤ T)
    {δ : ι → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (quadraticCovariationSum B₁ B₂ (grid k) ω) ^ 2 ∂P) l (𝓝 0) := by
  have hm0 : Tendsto (fun k ↦ max (δ k) 0) l (𝓝 0) := by
    simpa using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hm0.const_mul (T : ℝ))
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hmesh' (i : Fin (N k)) : (grid k i.succ : ℝ) - grid k i.castSucc ≤ max (δ k) 0 :=
    (hmesh k i).trans (le_max_left _ _)
  refine (hB₁.integral_sq_quadraticCovariationSum_le hB₂ hind (ht k) hmesh').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
  exact (sub_le_self _ (grid k 0).coe_nonneg).trans (by exact_mod_cast hT k)

/-- Convergence in measure to `0` of `quadraticCovariationSum B₁ B₂ (grid k)` for independent
pre-Brownian motions along any bounded-horizon vanishing-mesh family of monotone grids. -/
theorem tendstoInMeasure_quadraticCovariationSum (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {T : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (hT : ∀ k, grid k (Fin.last (N k)) ≤ T)
    {δ : ι → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ quadraticCovariationSum B₁ B₂ (grid k)) l 0 := by
  have : IsProbabilityMeasure P := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hB₁.tendsto_integral_sq_quadraticCovariationSum hB₂ hind ht hT hmesh hδ).div_const (ε ^ 2))
  simp only [zero_div, ENNReal.ofReal_zero, Function.comp_def] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun k ↦ ?_
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs] using
    TauCeti.meas_ge_le_integral_norm_sq_div_sq
      (hB₁.memLp_quadraticCovariationSum hB₂ (grid k)).norm.integrable_sq hε

end IndependentOrthogonality

end IsPreBrownianReal

end ProbabilityTheory
