module

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import PaperLib.Probability.StochasticApproximation.VarianceReduction

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Robbins–Siegmund Convergence and Stochastic Gradient Descent Rates

Unified Hilbert-space theory for Robbins–Siegmund almost-sure supermartingale convergence,
projected and unconstrained SGD rates, and mini-batch variance reduction under standard Lean axioms.

## Main Results

* `Optimization.Stochastic.Core.IsRobbinsSiegmundSequence`,
  `Optimization.Stochastic.Core.robbinsSiegmund_almostSure_supermartingale`, and
  `Optimization.Stochastic.Core.robbinsSiegmund_almostSure_of_summable_integral`:
  almost-sure convergence of nonnegative adapted processes with summable dissipation.
* `Optimization.Stochastic.Core.projSgdStep`, `Optimization.Stochastic.Core.weightedAvgIterate`,
  `Optimization.Stochastic.Core.uniformAvgIterate`,
  `Optimization.Stochastic.Core.norm_projSgdStep_sub_sq_le`, and
  `Optimization.Stochastic.Core.integral_inner_eq_zero_of_condExp_zero`:
  projected SGD step, weighted iterate averaging, distance contraction, and orthogonality.
* `Optimization.Stochastic.Core.sgd_convex_averaged_rate`:
  `O(G D / √T)` convergence rate of uniformly averaged projected SGD for convex objectives.
* `Optimization.Stochastic.Core.sgd_smoothConvex_averaged_rate` and
  `Optimization.Stochastic.Core.sgd_smoothConvex_expectedSmoothness_averaged_rate`:
  `O(L D² / T + σ D / √T)` rate for smooth convex SGD under bounded variance / expected smoothness.
* `Optimization.Stochastic.Core.sgd_stronglyConvex_stich_polynomial_rate`,
  `Optimization.Stochastic.Core.sgd_stronglyConvex_expWeighted_rate`, and
  `Optimization.Stochastic.Core.sgd_stronglyConvex_stich_exp_rate`:
  Robbins–Monro polynomial-averaged `O(L² D² / (μ T²) + σ² / (μ T))` rate, exponentially weighted
  rate, and Stich two-phase exponential-decay rate `O(L D² exp(-μ T / (2 L)) + σ² / (μ T))`.
* `Optimization.Stochastic.Core.minibatch_variance_reduction_identity` and
  `Optimization.Stochastic.Core.minibatch_variance_eq_div_card`:
  exact `1 / B` variance scaling for pairwise independent Hilbert-space mini-batches.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace BigOperators

namespace Optimization.Stochastic.Core

/-! ### Section 1: Robbins–Siegmund Almost-Sure Convergence -/

section RobbinsSiegmund

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Four real-valued discrete-time processes `V, a, b, c : ℕ → Ω → ℝ` form a
**Robbins–Siegmund sequence** with respect to a filtration `ℱ` and measure `μ` if all four
processes are strongly adapted to `ℱ`, each `V k` is `μ`-integrable, all four processes are
`μ`-almost everywhere nonnegative, and
`μ[V (k + 1) | ℱ k] ≤ᵐ[μ] (1 + a k) * V k + b k - c k` for every `k : ℕ`. -/
@[expose] def IsRobbinsSiegmundSequence (V a b c : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (μ : Measure Ω) : Prop :=
  StronglyAdapted ℱ V ∧ StronglyAdapted ℱ a ∧ StronglyAdapted ℱ b ∧ StronglyAdapted ℱ c ∧
    (∀ k, Integrable (V k) μ) ∧ (∀ k, 0 ≤ᵐ[μ] V k) ∧ (∀ k, 0 ≤ᵐ[μ] a k) ∧
    (∀ k, 0 ≤ᵐ[μ] b k) ∧ (∀ k, 0 ≤ᵐ[μ] c k) ∧
    ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + a k ω) * V k ω + b k ω - c k ω

/-- Definitional unfolding of `IsRobbinsSiegmundSequence`. -/
theorem isRobbinsSiegmundSequence_def (V a b c : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsRobbinsSiegmundSequence V a b c ℱ μ =
      (StronglyAdapted ℱ V ∧ StronglyAdapted ℱ a ∧ StronglyAdapted ℱ b ∧ StronglyAdapted ℱ c ∧
        (∀ k, Integrable (V k) μ) ∧ (∀ k, 0 ≤ᵐ[μ] V k) ∧ (∀ k, 0 ≤ᵐ[μ] a k) ∧
        (∀ k, 0 ≤ᵐ[μ] b k) ∧ (∀ k, 0 ≤ᵐ[μ] c k) ∧
        ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + a k ω) * V k ω + b k ω - c k ω) := rfl

/-- Characterization of `IsRobbinsSiegmundSequence`. -/
theorem isRobbinsSiegmundSequence_iff {V a b c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsRobbinsSiegmundSequence V a b c ℱ μ ↔
      StronglyAdapted ℱ V ∧ StronglyAdapted ℱ a ∧ StronglyAdapted ℱ b ∧ StronglyAdapted ℱ c ∧
        (∀ k, Integrable (V k) μ) ∧ (∀ k, 0 ≤ᵐ[μ] V k) ∧ (∀ k, 0 ≤ᵐ[μ] a k) ∧
        (∀ k, 0 ≤ᵐ[μ] b k) ∧ (∀ k, 0 ≤ᵐ[μ] c k) ∧
        ∀ k, μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + a k ω) * V k ω + b k ω - c k ω := Iff.rfl

namespace IsRobbinsSiegmundSequence
variable {V a b c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
variable (h : IsRobbinsSiegmundSequence V a b c ℱ μ)
include h
theorem stronglyAdapted_V : StronglyAdapted ℱ V := h.1
theorem stronglyAdapted_a : StronglyAdapted ℱ a := h.2.1
theorem stronglyAdapted_b : StronglyAdapted ℱ b := h.2.2.1
theorem stronglyAdapted_c : StronglyAdapted ℱ c := h.2.2.2.1
theorem integrable_V (k : ℕ) : Integrable (V k) μ := h.2.2.2.2.1 k
theorem ae_nonneg_V (k : ℕ) : 0 ≤ᵐ[μ] V k := h.2.2.2.2.2.1 k
theorem ae_nonneg_a (k : ℕ) : 0 ≤ᵐ[μ] a k := h.2.2.2.2.2.2.1 k
theorem ae_nonneg_b (k : ℕ) : 0 ≤ᵐ[μ] b k := h.2.2.2.2.2.2.2.1 k
theorem ae_nonneg_c (k : ℕ) : 0 ≤ᵐ[μ] c k := h.2.2.2.2.2.2.2.2.1 k
theorem condExp_le (k : ℕ) :
    μ[V (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦ (1 + a k ω) * V k ω + b k ω - c k ω := h.2.2.2.2.2.2.2.2.2 k
end IsRobbinsSiegmundSequence

/-- Equivalence between `IsRobbinsSiegmundSequence V a b c ℱ μ` and
`MeasureTheory.IsAlmostSupermartingale V a c b ℱ μ`. -/
theorem isRobbinsSiegmundSequence_iff_isAlmostSupermartingale
    {V a b c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsRobbinsSiegmundSequence V a b c ℱ μ ↔ MeasureTheory.IsAlmostSupermartingale V a c b ℱ μ := by
  rw [isRobbinsSiegmundSequence_iff, MeasureTheory.isAlmostSupermartingale_iff]
  exact ⟨fun ⟨hV, ha, hb, hc, hVi, hV0, ha0, hb0, hc0, hs⟩ ↦
      ⟨hV, ha, hc, hb, hVi, hV0, ha0, hc0, hb0, fun k ↦ (hs k).mono fun ω hω ↦ by linarith⟩,
    fun ⟨hV, ha, hc, hb, hVi, hV0, ha0, hc0, hb0, hs⟩ ↦
      ⟨hV, ha, hb, hc, hVi, hV0, ha0, hb0, hc0, fun k ↦ (hs k).mono fun ω hω ↦ by linarith⟩⟩

/-- **Robbins–Siegmund almost-sure supermartingale convergence theorem**: on a finite measure
space, if `(V, a, b, c)` is a Robbins–Siegmund sequence with almost-surely summable multiplicative
growth `∑ k, a k` and additive perturbation `∑ k, b k`, then `V k` converges almost surely to a
finite nonnegative limit and `∑ k, c k` is almost surely summable. -/
theorem robbinsSiegmund_almostSure_supermartingale {μ : Measure Ω} [IsFiniteMeasure μ]
    {V a b c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (h : IsRobbinsSiegmundSequence V a b c ℱ μ)
    (ha : ∀ᵐ ω ∂μ, Summable (fun k ↦ a k ω)) (hb : ∀ᵐ ω ∂μ, Summable (fun k ↦ b k ω)) :
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Filter.Tendsto (fun k ↦ V k ω) Filter.atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ c k ω)) :=
  ((isRobbinsSiegmundSequence_iff_isAlmostSupermartingale.mp h).ae_summable_and_exists_tendsto
    ha hb).symm

/-- Integrable-summable corollary of the Robbins–Siegmund theorem. -/
theorem robbinsSiegmund_almostSure_of_summable_integral {μ : Measure Ω} [IsFiniteMeasure μ]
    {V a b c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (h : IsRobbinsSiegmundSequence V a b c ℱ μ)
    (ha_int : ∀ k, Integrable (a k) μ) (hb_int : ∀ k, Integrable (b k) μ)
    (ha_sum : Summable (fun k ↦ ∫ ω, a k ω ∂μ)) (hb_sum : Summable (fun k ↦ ∫ ω, b k ω ∂μ)) :
    (∀ᵐ ω ∂μ, ∃ v ≥ 0, Filter.Tendsto (fun k ↦ V k ω) Filter.atTop (𝓝 v)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ c k ω)) := by
  obtain ⟨_, _, hc, hV⟩ := (isRobbinsSiegmundSequence_iff_isAlmostSupermartingale.mp
    h).ae_summable_and_exists_tendsto_of_summable_integral ha_int hb_int ha_sum hb_sum
  exact ⟨hV, hc⟩

end RobbinsSiegmund

/-! ### Section 2: Projected SGD Step, Weighted Averaging, and Conditional Orthogonality -/

section ProjectedStepAndAveraging

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One step of projected stochastic gradient descent onto `C : Set H` with stepsize `η : ℝ` and
gradient estimate `g : H` starting from `x : H`. -/
@[expose] noncomputable def projSgdStep (C : Set H) (η : ℝ) (g x : H) : H :=
  Optimization.metricProj C (x - η • g)

/-- Definitional unfolding of `projSgdStep`. -/
theorem projSgdStep_def (C : Set H) (η : ℝ) (g x : H) :
    projSgdStep C η g x = Optimization.metricProj C (x - η • g) := rfl

/-- Unconstrained projected SGD step onto `Set.univ` reduces to `x - η • g`. -/
@[simp, grind =]
theorem projSgdStep_univ (η : ℝ) (g x : H) :
    projSgdStep (Set.univ : Set H) η g x = x - η • g := by
  rw [projSgdStep_def, Optimization.metricProj_eq_self (Set.mem_univ _)]

/-- A projected SGD step with zero stepsize reduces to the metric projection of `x`. -/
@[simp]
theorem projSgdStep_zero_step (C : Set H) (g x : H) :
    projSgdStep C 0 g x = Optimization.metricProj C x := by
  rw [projSgdStep_def, zero_smul, sub_zero]

/-- On a nonempty closed convex constraint set `C`, `projSgdStep C η g x` belongs to `C`. -/
theorem projSgdStep_mem {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (η : ℝ) (g x : H) : projSgdStep C η g x ∈ C :=
  Optimization.metricProj_mem hne hclosed hconv (x - η • g)

/-- One-step Hilbert-space squared-distance contraction inequality for projected SGD. -/
theorem norm_projSgdStep_sub_sq_le {C : Set H} {xStar : H} (hxStar : xStar ∈ C) (η : ℝ) (g x : H) :
    ‖projSgdStep C η g x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪g, x - xStar⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
  have hlip := (Optimization.lipschitzWith_one_metricProj C).norm_sub_le (x - η • g) xStar
  rw [Optimization.metricProj_eq_self hxStar, NNReal.coe_one, one_mul] at hlip
  have hsq : ‖projSgdStep C η g x - xStar‖ ^ 2 ≤ ‖(x - η • g) - xStar‖ ^ 2 := by
    rw [projSgdStep_def]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hexp : ‖(x - η • g) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪g, x - xStar⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [show (x - η • g) - xStar = (x - xStar) - η • g by abel, norm_sub_sq_real,
      inner_smul_right, real_inner_comm (x - xStar) g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  linarith

end ProjectedStepAndAveraging

section WeightedAveraging

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Weighted average of the first `T` iterates `x 0, …, x (T - 1)` with weights `w : ℕ → ℝ`. -/
@[expose] noncomputable def weightedAvgIterate (w : ℕ → ℝ) (x : ℕ → H) (T : ℕ) : H :=
  (∑ k ∈ Finset.range T, w k)⁻¹ • ∑ k ∈ Finset.range T, w k • x k

/-- Definitional unfolding of `weightedAvgIterate`. -/
theorem weightedAvgIterate_def (w : ℕ → ℝ) (x : ℕ → H) (T : ℕ) :
    weightedAvgIterate w x T =
      (∑ k ∈ Finset.range T, w k)⁻¹ • ∑ k ∈ Finset.range T, w k • x k := rfl

/-- Uniform average of the first `T` iterates `x 0, …, x (T - 1)`. -/
@[expose] noncomputable def uniformAvgIterate (x : ℕ → H) (T : ℕ) : H :=
  weightedAvgIterate (fun _ ↦ 1) x T

/-- Definitional unfolding of `uniformAvgIterate`. -/
theorem uniformAvgIterate_def (x : ℕ → H) (T : ℕ) :
    uniformAvgIterate x T = weightedAvgIterate (fun _ ↦ 1) x T := rfl

/-- Explicit formula for `uniformAvgIterate`. -/
theorem uniformAvgIterate_eq_inv_smul_sum (x : ℕ → H) (T : ℕ) :
    uniformAvgIterate x T = (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x k := by
  simp [uniformAvgIterate_def, weightedAvgIterate_def]

/-- A nonnegative weighted average with positive total weight of points in a convex set `C`
remains in `C`. -/
theorem weightedAvgIterate_mem {C : Set H} (hconv : Convex ℝ C)
    {w : ℕ → ℝ} {x : ℕ → H} {T : ℕ} (hx : ∀ k < T, x k ∈ C) (hw : ∀ k < T, 0 ≤ w k)
    (hW : 0 < ∑ k ∈ Finset.range T, w k) : weightedAvgIterate w x T ∈ C := by
  set W : ℝ := ∑ k ∈ Finset.range T, w k
  have hsum_one : ∑ k ∈ Finset.range T, W⁻¹ * w k = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne']
  have hcm : weightedAvgIterate w x T =
      Finset.centerMass (Finset.range T) (fun k ↦ W⁻¹ * w k) x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_one, weightedAvgIterate_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_smul W⁻¹ (w k) (x k)
  rw [hcm]
  exact hconv.centerMass_mem
    (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hw k (Finset.mem_range.mp hk)))
    (by linarith) (fun k hk ↦ hx k (Finset.mem_range.mp hk))

/-- The uniform average of `T ≥ 1` iterates in a convex set `C` remains in `C`. -/
theorem uniformAvgIterate_mem {C : Set H} (hconv : Convex ℝ C)
    {x : ℕ → H} {T : ℕ} (hT : 1 ≤ T) (hx : ∀ k < T, x k ∈ C) : uniformAvgIterate x T ∈ C := by
  rw [uniformAvgIterate_def]
  refine weightedAvgIterate_mem hconv hx (fun _ _ ↦ zero_le_one) ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)

/-- Jensen's inequality for `weightedAvgIterate` applied to a convex function `f` on `C`. -/
theorem apply_weightedAvgIterate_le {C : Set H} {f : H → ℝ} (hf : ConvexOn ℝ C f)
    {w : ℕ → ℝ} {x : ℕ → H} {T : ℕ} (hx : ∀ k < T, x k ∈ C) (hw : ∀ k < T, 0 ≤ w k)
    (hW : 0 < ∑ k ∈ Finset.range T, w k) :
    f (weightedAvgIterate w x T) ≤
      (∑ k ∈ Finset.range T, w k)⁻¹ * ∑ k ∈ Finset.range T, w k * f (x k) := by
  set W : ℝ := ∑ k ∈ Finset.range T, w k
  have hsum_one : ∑ k ∈ Finset.range T, W⁻¹ * w k = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne']
  have hconv_le := hf.map_sum_le (t := Finset.range T) (w := fun k ↦ W⁻¹ * w k) (p := x)
    (fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hw k (Finset.mem_range.mp hk)))
    hsum_one (fun k hk ↦ hx k (Finset.mem_range.mp hk))
  have harg : ∑ k ∈ Finset.range T, (W⁻¹ * w k) • x k = weightedAvgIterate w x T := by
    rw [weightedAvgIterate_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_smul W⁻¹ (w k) (x k)).symm
  have hrhs : ∑ k ∈ Finset.range T, (W⁻¹ * w k) • f (x k) =
      W⁻¹ * ∑ k ∈ Finset.range T, w k * f (x k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, mul_assoc]
  rwa [harg, hrhs] at hconv_le

/-- Jensen's inequality for `uniformAvgIterate` applied to a convex function `f` on `C`. -/
theorem apply_uniformAvgIterate_le {C : Set H} {f : H → ℝ} (hf : ConvexOn ℝ C f)
    {x : ℕ → H} {T : ℕ} (hT : 1 ≤ T) (hx : ∀ k < T, x k ∈ C) :
    f (uniformAvgIterate x T) ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f (x k) := by
  have hW : 0 < ∑ _k ∈ Finset.range T, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  simpa [uniformAvgIterate_def] using apply_weightedAvgIterate_le hf hx (fun _ _ ↦ zero_le_one) hW

end WeightedAveraging

section ConditionalOrthogonality

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma integrable_inner_of_memLp {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX hY)

/-- Conditional-expectation orthogonality in a Hilbert space: if `X` is strongly
`ℱ k`-measurable in `L²(P; H)` and `Y ∈ L²(P; H)` has zero conditional expectation given `ℱ k`,
then `∫ ⟪X, Y⟫ ∂P = 0`. -/
theorem integral_inner_eq_zero_of_condExp_zero [IsFiniteMeasure P]
    {X Y : Ω → H} {k : ℕ}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P)
    (hY_L2 : MemLp Y 2 P) (hY_zero : P[Y | ℱ k] =ᵐ[P] 0) :
    ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P = 0 := by
  have hX_sq := hX_L2.integrable_norm_pow (by norm_num)
  have hY_sq := hY_L2.integrable_norm_pow (by norm_num)
  have hinner := integrable_inner_of_memLp hX_L2 hY_L2
  have hcond := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    hX_meas hX_L2 hY_L2 hY_zero (Z := X + Y) EventuallyEq.rfl
  have hint_lhs : ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
    calc
      ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P = ∫ ω, P[(fun ω ↦ ‖(X + Y) ω‖ ^ 2) | ℱ k] ω ∂P :=
        (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, (‖X ω‖ ^ 2 + P[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] ω) ∂P := integral_congr_ae hcond
      _ = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, P[(fun ω ↦ ‖Y ω‖ ^ 2) | ℱ k] ω ∂P :=
        integral_add hX_sq integrable_condExp
      _ = ∫ ω, ‖X ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by rw [integral_condExp (ℱ.le k)]
  have hexp : ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P =
      (∫ ω, ‖X ω‖ ^ 2 ∂P + 2 * ∫ ω, ⟪X ω, Y ω⟫_ℝ ∂P) + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
    have hpt : (fun ω ↦ ‖X ω + Y ω‖ ^ 2) =
        fun ω ↦ (‖X ω‖ ^ 2 + 2 * ⟪X ω, Y ω⟫_ℝ) + ‖Y ω‖ ^ 2 := by ext ω; rw [norm_add_sq_real]
    have h1 := integral_add (hX_sq.add (hinner.const_mul 2)) hY_sq
    have h2 := integral_add hX_sq (hinner.const_mul 2)
    dsimp only [Pi.add_apply] at h1 h2
    rw [hpt, h1, h2, integral_const_mul]
  linarith

private lemma condExp_sub_condExp_ae_zero [IsFiniteMeasure P]
    {G M : Ω → H} {k : ℕ} (hG_L2 : MemLp G 2 P) (hM_L2 : MemLp M 2 P)
    (hG_eq : P[G | ℱ k] =ᵐ[P] M) :
    P[G - P[G | ℱ k] | ℱ k] =ᵐ[P] 0 := by
  have hM'_L2 : MemLp (P[G | ℱ k]) 2 P := hM_L2.ae_eq hG_eq.symm
  have hsub := condExp_sub (hG_L2.integrable one_le_two) (hM'_L2.integrable one_le_two) (ℱ k)
  have hfix : P[P[G | ℱ k] | ℱ k] = P[G | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
      (hM'_L2.integrable one_le_two)
  filter_upwards [hsub] with ω hω
  simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
  rw [hω, hfix, sub_self]

/-- If `P[G | ℱ k] =ᵐ[P] M` and `X` is strongly `ℱ k`-measurable in `L²`, then
`∫ ⟪G, X⟫ ∂P = ∫ ⟪M, X⟫ ∂P`. -/
theorem integral_inner_eq_integral_inner_of_condExp_eq [IsFiniteMeasure P]
    {X G M : Ω → H} {k : ℕ}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P)
    (hG_L2 : MemLp G 2 P) (hM_L2 : MemLp M 2 P)
    (hG_eq : P[G | ℱ k] =ᵐ[P] M) :
    ∫ ω, ⟪G ω, X ω⟫_ℝ ∂P = ∫ ω, ⟪M ω, X ω⟫_ℝ ∂P := by
  let M' : Ω → H := P[G | ℱ k]
  have hM'_L2 : MemLp M' 2 P := hM_L2.ae_eq hG_eq.symm
  have horth := integral_inner_eq_zero_of_condExp_zero hX_meas hX_L2 (hG_L2.sub hM'_L2)
    (condExp_sub_condExp_ae_zero hG_L2 hM_L2 hG_eq)
  have hsub_eq : (fun ω ↦ ⟪X ω, (G - M') ω⟫_ℝ) = fun ω ↦ ⟪G ω, X ω⟫_ℝ - ⟪M' ω, X ω⟫_ℝ := by
    ext ω; simp [inner_sub_right, real_inner_comm]
  rw [hsub_eq, integral_sub (integrable_inner_of_memLp hG_L2 hX_L2)
    (integrable_inner_of_memLp hM'_L2 hX_L2)] at horth
  have hcongr : ∫ ω, ⟪M' ω, X ω⟫_ℝ ∂P = ∫ ω, ⟪M ω, X ω⟫_ℝ ∂P :=
    integral_congr_ae (hG_eq.mono fun ω hω ↦ by dsimp only [M']; rw [hω])
  linarith

/-- Conditional Pythagorean decomposition of the second moment: if `P[G | ℱ k] =ᵐ[P] M` with
`G, M ∈ L²(P; H)`, then `∫ ‖G‖² ∂P = ∫ ‖M‖² ∂P + ∫ ‖G - M‖² ∂P`. -/
theorem integral_norm_sq_eq_add_condExp_sub [IsFiniteMeasure P]
    {G M : Ω → H} {k : ℕ}
    (hG_L2 : MemLp G 2 P) (hM_L2 : MemLp M 2 P)
    (hG_eq : P[G | ℱ k] =ᵐ[P] M) :
    ∫ ω, ‖G ω‖ ^ 2 ∂P = ∫ ω, ‖M ω‖ ^ 2 ∂P + ∫ ω, ‖G ω - M ω‖ ^ 2 ∂P := by
  let M' : Ω → H := P[G | ℱ k]
  have hM'_L2 : MemLp M' 2 P := hM_L2.ae_eq hG_eq.symm
  have hY_L2 : MemLp (G - M') 2 P := hG_L2.sub hM'_L2
  have horth : ∫ ω, ⟪M' ω, (G - M') ω⟫_ℝ ∂P = 0 := integral_inner_eq_zero_of_condExp_zero
    (stronglyMeasurable_condExp (μ := P) (m := ℱ k) (f := G)) hM'_L2 hY_L2
    (condExp_sub_condExp_ae_zero hG_L2 hM_L2 hG_eq)
  have hpt : (fun ω ↦ ‖G ω‖ ^ 2) =
      fun ω ↦ (‖M' ω‖ ^ 2 + 2 * ⟪M' ω, (G - M') ω⟫_ℝ) + ‖(G - M') ω‖ ^ 2 := by
    ext ω; conv_lhs => rw [show G ω = M' ω + (G - M') ω by simp [Pi.sub_apply], norm_add_sq_real]
  have hstep : ∫ ω, ‖G ω‖ ^ 2 ∂P = ∫ ω, ‖M' ω‖ ^ 2 ∂P + ∫ ω, ‖G ω - M' ω‖ ^ 2 ∂P := by
    have h1 := integral_add ((hM'_L2.integrable_norm_pow (by norm_num)).add
      ((integrable_inner_of_memLp hM'_L2 hY_L2).const_mul 2))
      (hY_L2.integrable_norm_pow (by norm_num))
    have h2 := integral_add (hM'_L2.integrable_norm_pow (by norm_num))
      ((integrable_inner_of_memLp hM'_L2 hY_L2).const_mul 2)
    dsimp only [Pi.add_apply] at h1 h2
    rw [hpt, h1, h2, integral_const_mul]; simp only [Pi.sub_apply] at horth ⊢; linarith
  have h1 : ∫ ω, ‖M' ω‖ ^ 2 ∂P = ∫ ω, ‖M ω‖ ^ 2 ∂P :=
    integral_congr_ae (hG_eq.mono fun ω hω ↦ by dsimp only [M']; rw [hω])
  have h2 : ∫ ω, ‖G ω - M' ω‖ ^ 2 ∂P = ∫ ω, ‖G ω - M ω‖ ^ 2 ∂P :=
    integral_congr_ae (hG_eq.mono fun ω hω ↦ by dsimp only [M']; rw [hω])
  rw [hstep, h1, h2]

end ConditionalOrthogonality

/-! ### Private Shared Helpers for Projected and Unconstrained SGD -/

section PrivateSGDHelpers

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_projSgdStep_iterates [CompleteSpace H] [IsFiniteMeasure P]
    {C : Set H} {xStar : H} (hxStar : xStar ∈ C) {η : ℕ → ℝ} {x g : ℕ → Ω → H}
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hrec : ∀ k ω, x (k + 1) ω = projSgdStep C (η k) (g k ω) (x k ω)) :
    ∀ k, MemLp (x k) 2 P := by
  intro k; induction k with
  | zero => exact hx0_L2
  | succ k ih =>
    have hsub := ih.sub ((hg_L2 k).const_smul (η k))
    have hmeas : AEStronglyMeasurable (x (k + 1)) P := by
      rw [show x (k + 1) = fun ω ↦ Optimization.metricProj C (x k ω - η k • g k ω) from
        funext (hrec k)]
      exact (Optimization.continuous_metricProj C).comp_aestronglyMeasurable
        hsub.aestronglyMeasurable
    refine (((hsub.sub (memLp_const xStar)).norm).add (memLp_const ‖xStar‖)).mono' hmeas ?_
    filter_upwards with ω
    rw [hrec k ω, projSgdStep_def]
    have hlip := (Optimization.lipschitzWith_one_metricProj C).norm_sub_le
      (x k ω - η k • g k ω) xStar
    rw [Optimization.metricProj_eq_self hxStar, NNReal.coe_one, one_mul] at hlip
    calc ‖Optimization.metricProj C (x k ω - η k • g k ω)‖
        = ‖(Optimization.metricProj C (x k ω - η k • g k ω) - xStar) + xStar‖ := by congr 1; abel
      _ ≤ ‖Optimization.metricProj C (x k ω - η k • g k ω) - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ ‖x k ω - η k • g k ω - xStar‖ + ‖xStar‖ := by linarith

private lemma mem_projSgdStep_iterates [CompleteSpace H] {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {η : ℕ → ℝ} {x g : ℕ → Ω → H}
    (hx0 : ∀ ω, x 0 ω ∈ C) (hrec : ∀ k ω, x (k + 1) ω = projSgdStep C (η k) (g k ω) (x k ω)) :
    ∀ k ω, x k ω ∈ C := by
  intro k; induction k with
  | zero => exact hx0
  | succ k _ => intro ω; rw [hrec k ω]; exact projSgdStep_mem hne hclosed hconv _ _ _

private lemma memLp_weightedAvgIterate
    {w : ℕ → ℝ} {x : ℕ → Ω → H} (hx : ∀ k, MemLp (x k) 2 P) (T : ℕ) :
    MemLp (fun ω ↦ weightedAvgIterate w (fun k ↦ x k ω) T) 2 P :=
  (memLp_finsetSum (Finset.range T) fun k _ ↦ (hx k).const_smul (w k)).const_smul
    (∑ k ∈ Finset.range T, w k)⁻¹

private lemma stronglyMeasurable_weightedAvgIterate
    {w : ℕ → ℝ} {x : ℕ → Ω → H} (hx : ∀ k, StronglyMeasurable (x k)) (T : ℕ) :
    StronglyMeasurable (fun ω ↦ weightedAvgIterate w (fun k ↦ x k ω) T) := by
  have hsum : StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range T, w k • x k ω) := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range T, w k • x k ω) = ∑ k ∈ Finset.range T, (w k • x k) by
      ext ω; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range T) fun k _ ↦ (hx k).const_smul (w k)
  exact hsum.const_smul (∑ k ∈ Finset.range T, w k)⁻¹

private lemma integral_projSgdStep_sq_le [CompleteSpace H] [IsFiniteMeasure P]
    {C : Set H} {xStar : H} (hxStar : xStar ∈ C) {η : ℝ} {k : ℕ}
    {xk xk1 gk gradk : Ω → H} (hxk_meas : StronglyMeasurable[ℱ k] xk)
    (hxk_L2 : MemLp xk 2 P) (hxk1_L2 : MemLp xk1 2 P)
    (hgk_L2 : MemLp gk 2 P) (hgradk_L2 : MemLp gradk 2 P)
    (hrec : ∀ ω, xk1 ω = projSgdStep C η (gk ω) (xk ω))
    (hunbiased : P[gk | ℱ k] =ᵐ[P] gradk) :
    ∫ ω, ‖xk1 ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖xk ω - xStar‖ ^ 2 ∂P - 2 * η * ∫ ω, ⟪gradk ω, xk ω - xStar⟫_ℝ ∂P +
        η ^ 2 * ∫ ω, ‖gk ω‖ ^ 2 ∂P := by
  have hxk_sq := (hxk_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hxk1_sq := (hxk1_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hgk_sq := hgk_L2.integrable_norm_pow (by norm_num)
  have hinner_g := integrable_inner_of_memLp hgk_L2 (hxk_L2.sub (memLp_const xStar))
  have h1 := integral_mono hxk1_sq
    ((hxk_sq.sub (hinner_g.const_mul (2 * η))).add (hgk_sq.const_mul (η ^ 2))) fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]; rw [hrec ω]
      exact norm_projSgdStep_sub_sq_le hxStar η (gk ω) (xk ω)
  have h2 := integral_add (hxk_sq.sub (hinner_g.const_mul (2 * η))) (hgk_sq.const_mul (η ^ 2))
  have h3 := integral_sub hxk_sq (hinner_g.const_mul (2 * η))
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h2, h3, integral_const_mul, integral_const_mul] at h1
  have hcond := integral_inner_eq_integral_inner_of_condExp_eq
    (hxk_meas.sub stronglyMeasurable_const)
    (hxk_L2.sub (memLp_const xStar)) hgk_L2 hgradk_L2 hunbiased
  change ∫ ω, ⟪gk ω, xk ω - xStar⟫_ℝ ∂P = ∫ ω, ⟪gradk ω, xk ω - xStar⟫_ℝ ∂P at hcond
  rwa [hcond] at h1

private lemma integral_weightedAvg_sub_le
    {C : Set H} {f : H → ℝ} {xStar : H} (hf : ConvexOn ℝ C f)
    {w : ℕ → ℝ} {x : ℕ → Ω → H} {T : ℕ}
    (hx_mem : ∀ k < T, ∀ ω, x k ω ∈ C) (hw : ∀ k < T, 0 ≤ w k) (hW : 0 < ∑ k ∈ Finset.range T, w k)
    (hf_int : ∀ k < T, Integrable (fun ω ↦ f (x k ω) - f xStar) P)
    (havg_int : Integrable (fun ω ↦ f (weightedAvgIterate w (fun k ↦ x k ω) T) - f xStar) P) :
    ∫ ω, (f (weightedAvgIterate w (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      (∑ k ∈ Finset.range T, w k)⁻¹ *
        ∑ k ∈ Finset.range T, w k * ∫ ω, (f (x k ω) - f xStar) ∂P := by
  set W : ℝ := ∑ k ∈ Finset.range T, w k
  have hsum_int : Integrable (fun ω ↦ W⁻¹ * ∑ k ∈ Finset.range T, w k * (f (x k ω) - f xStar)) P :=
    (integrable_finsetSum (Finset.range T) fun k hk ↦
      (hf_int k (Finset.mem_range.mp hk)).const_mul (w k)).const_mul W⁻¹
  have h1 := integral_mono havg_int hsum_int fun ω ↦ by
    have hj := apply_weightedAvgIterate_le hf (fun k hk ↦ hx_mem k hk ω) hw hW
    have hsub : W⁻¹ * ∑ k ∈ Finset.range T, w k * f (x k ω) - f xStar =
        W⁻¹ * ∑ k ∈ Finset.range T, w k * (f (x k ω) - f xStar) := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_sub, ← mul_assoc,
        inv_mul_cancel₀ hW.ne', one_mul]
    linarith
  rw [integral_const_mul, integral_finsetSum (Finset.range T) fun k hk ↦
    (hf_int k (Finset.mem_range.mp hk)).const_mul (w k)] at h1
  simp_rw [integral_const_mul] at h1; exact h1

private lemma integrable_sub_of_hasLipschitzGrad [IsFiniteMeasure P]
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {z : Ω → H} (hz_L2 : MemLp z 2 P) : Integrable (fun ω ↦ f (z ω) - f xStar) P := by
  refine (((hz_L2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul
    (L / 2)).mono' ((hsmooth.continuous.sub continuous_const).comp_aestronglyMeasurable
      hz_L2.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ _)))]
  exact hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (z ω)

private lemma memLp_grad_of_hasLipschitzGrad [IsFiniteMeasure P]
    {L : ℝ} {f : H → ℝ} {gradf : H → H} {xStar : H}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {z : Ω → H} (hz_L2 : MemLp z 2 P) : MemLp (fun ω ↦ gradf (z ω)) 2 P := by
  refine ((hz_L2.sub (memLp_const xStar)).norm.const_mul L).mono'
    (hsmooth.continuous_grad.comp_aestronglyMeasurable hz_L2.aestronglyMeasurable) ?_
  filter_upwards with ω
  simpa [hsmooth.grad_eq_zero_of_isMin hmin] using hsmooth.lipschitz (z ω) xStar

private lemma sum_range_linear_weights (γ : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, ((k : ℝ) + γ - 1) = (T : ℝ) * ((T : ℝ) + 2 * γ - 3) / 2 := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq (ne_of_lt hq1), show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    field_simp [h1.ne', sub_ne_zero.mpr (ne_of_lt hq1)]; ring, div_eq_mul_inv]
  nlinarith [inv_pos.mpr h1, pow_nonneg hq0 N]

private lemma one_sub_pow_le_exp_neg {a : ℝ} (ha1 : a ≤ 1) (N : ℕ) :
    (1 - a) ^ N ≤ Real.exp (-a * (N : ℝ)) := by
  have hpow : (1 - a) ^ N ≤ (Real.exp (-a)) ^ N :=
    pow_le_pow_left₀ (sub_nonneg.mpr ha1) (by linarith [Real.add_one_le_exp (-a)]) N
  rw [← Real.exp_nat_mul] at hpow; simpa [mul_comm] using hpow

private lemma uniformAvg_sub_integral_le_of_step
    {C : Set H} {f : H → ℝ} {xStar : H} (hf : ConvexOn ℝ C f)
    {x : ℕ → Ω → H} {c D η : ℝ} (hc_pos : 0 < c) {T : ℕ} (hT : 1 ≤ T)
    (hx_mem : ∀ k < T, ∀ ω, x k ω ∈ C)
    (hf_int : ∀ k < T, Integrable (fun ω ↦ f (x k ω) - f xStar) P)
    (havg_int : Integrable (fun ω ↦ f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) P)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2)
    (hstep : ∀ k < T, c * ∫ ω, (f (x k ω) - f xStar) ∂P ≤
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P + η) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      D ^ 2 / (c * (T : ℝ)) + η / c := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsum_le : c * ∑ k ∈ Finset.range T, ∫ ω, (f (x k ω) - f xStar) ∂P ≤ D ^ 2 + (T : ℝ) * η := by
    have h1 := Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range_sub' (fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) T] at h1
    linarith [show 0 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂P from integral_nonneg fun ω ↦ sq_nonneg _]
  have hW_pos : 0 < ∑ _k ∈ Finset.range T, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; exact hTpos
  have hjensen := integral_weightedAvg_sub_le hf hx_mem (fun _ _ ↦ zero_le_one)
    hW_pos hf_int havg_int
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul,
    ← uniformAvgIterate_def] at hjensen
  have hdenom : 0 < c * (T : ℝ) := mul_pos hc_pos hTpos
  rw [show D ^ 2 / (c * (T : ℝ)) + η / c = (D ^ 2 + (T : ℝ) * η) / (c * (T : ℝ)) by
    field_simp [hc_pos.ne', hTpos.ne'], le_div_iff₀ hdenom]
  have hmul : (T : ℝ)⁻¹ * (∑ k ∈ Finset.range T, ∫ ω, (f (x k ω) - f xStar) ∂P) *
      (c * (T : ℝ)) = c * ∑ k ∈ Finset.range T, ∫ ω, (f (x k ω) - f xStar) ∂P := by
    field_simp [hTpos.ne']
  nlinarith [mul_le_mul_of_nonneg_right hjensen hdenom.le]

private lemma integral_smooth_sgd_oneStep_le [CompleteSpace H] [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ A η : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (L + A)))
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {xk xk1 gk : Ω → H} {k : ℕ} (hxk_meas : StronglyMeasurable[ℱ k] xk)
    (hxk_L2 : MemLp xk 2 P) (hxk1_L2 : MemLp xk1 2 P) (hgk_L2 : MemLp gk 2 P)
    (hrec : ∀ ω, xk1 ω = projSgdStep Set.univ η (gk ω) (xk ω))
    (hunbiased : P[gk | ℱ k] =ᵐ[P] fun ω ↦ gradf (xk ω))
    (hstrong : ∫ ω, (f (xk ω) - f xStar) ∂P + (μ / 2) * ∫ ω, ‖xk ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, ⟪gradf (xk ω), xk ω - xStar⟫_ℝ ∂P)
    (hvar : ∫ ω, ‖gk ω - gradf (xk ω)‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (xk ω) - f xStar) ∂P + σ ^ 2) :
    ∫ ω, ‖xk1 ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * η) * ∫ ω, ‖xk ω - xStar‖ ^ 2 ∂P -
        η * ∫ ω, (f (xk ω) - f xStar) ∂P + η ^ 2 * σ ^ 2 := by
  have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hsmooth hmin hxk_L2
  have hf_int := integrable_sub_of_hasLipschitzGrad hsmooth hmin hxk_L2
  have hint_le := integral_projSgdStep_sq_le (Set.mem_univ xStar) hxk_meas hxk_L2 hxk1_L2
    hgk_L2 hgrad_L2 hrec hunbiased
  have hpyth := integral_norm_sq_eq_add_condExp_sub hgk_L2 hgrad_L2 hunbiased
  have hsmooth_sq : ∫ ω, ‖gradf (xk ω)‖ ^ 2 ∂P ≤ 2 * L * ∫ ω, (f (xk ω) - f xStar) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hgrad_L2.integrable_norm_pow (by norm_num))
      (hf_int.const_mul (2 * L)) fun ω ↦ hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin (xk ω)
  have hLA_pos : 0 < 2 * (L + A) := by linarith
  have hηLA : 2 * (L + A) * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hη_le hLA_pos.le; rwa [mul_one_div_cancel hLA_pos.ne'] at this
  have hs_nonneg : 0 ≤ ∫ ω, (f (xk ω) - f xStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hη_sq_bound := mul_le_mul_of_nonneg_left
    (by linarith : ∫ ω, ‖gk ω‖ ^ 2 ∂P ≤ 2 * (L + A) * ∫ ω, (f (xk ω) - f xStar) ∂P + σ ^ 2)
    (sq_nonneg η)
  have hcoeff : η ≤ 2 * η - η ^ 2 * (2 * (L + A)) := by nlinarith
  nlinarith

end PrivateSGDHelpers

/-! ### Section 3: General Lipschitz Convex Projected SGD -/

section ConvexProjectedSGD

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrable_sub_of_subgrad [IsFiniteMeasure P]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconvC : Convex ℝ C)
    {f : H → ℝ} {gradf : H → H} {xStar : H} (hxStar : xStar ∈ C) (hf_cont : ContinuousOn f C)
    (hsubgrad : ∀ u ∈ C, ∀ v ∈ C, f u + ⟪gradf u, v - u⟫_ℝ ≤ f v)
    {z : Ω → H} (hz_meas : StronglyMeasurable z) (hz_mem : ∀ ω, z ω ∈ C)
    (hz_L2 : MemLp z 2 P) (hgrad_L2 : MemLp (fun ω ↦ gradf (z ω)) 2 P) :
    Integrable (fun ω ↦ f (z ω) - f xStar) P := by
  have hcomp_cont : Continuous (fun u ↦ f (Optimization.metricProj C u) - f xStar) :=
    (hf_cont.comp_continuous (Optimization.continuous_metricProj C)
      (Optimization.metricProj_mem hne hclosed hconvC)).sub continuous_const
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (z ω) - f xStar) P := by
    rw [show (fun ω ↦ f (z ω) - f xStar) =
      fun ω ↦ f (Optimization.metricProj C (z ω)) - f xStar from
        funext fun ω ↦ by rw [Optimization.metricProj_eq_self (hz_mem ω)]]
    exact (hcomp_cont.comp_stronglyMeasurable hz_meas).aestronglyMeasurable
  have hdiff := hz_L2.sub (memLp_const xStar)
  refine ((memLp_one_iff_integrable.mp (hgrad_L2.norm.mul hdiff.norm)).add
    ((hdiff.norm.integrable one_le_two).const_mul ‖gradf xStar‖)).mono' hmeas ?_
  filter_upwards with ω
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  have h1 := hsubgrad (z ω) (hz_mem ω) xStar hxStar
  have h2 := hsubgrad xStar hxStar (z ω) (hz_mem ω)
  have hneg : ⟪gradf (z ω), xStar - z ω⟫_ℝ = -⟪gradf (z ω), z ω - xStar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hle1 := (by linarith : f (z ω) - f xStar ≤ ⟪gradf (z ω), z ω - xStar⟫_ℝ).trans
    (real_inner_le_norm _ _)
  have hle2 : -(‖gradf xStar‖ * ‖z ω - xStar‖) ≤ f (z ω) - f xStar := by
    linarith [abs_real_inner_le_norm (gradf xStar) (z ω - xStar),
      neg_le_abs (⟪gradf xStar, z ω - xStar⟫_ℝ)]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [norm_nonneg (gradf (z ω)), norm_nonneg (gradf xStar),
    norm_nonneg (z ω - xStar)]

/-- General constant-stepsize convergence bound for uniformly averaged projected SGD on a nonempty
closed convex set `C`:
`E[f(x̄_T) - f(x*)] ≤ D² / (2 η T) + η G² / 2`. -/
theorem sgd_convex_averaged_rate_of_step [IsProbabilityMeasure P]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconvC : Convex ℝ C)
    {f : H → ℝ} {gradf : H → H} {xStar : H} (hxStar : xStar ∈ C)
    (hf : ConvexOn ℝ C f) (hf_cont : ContinuousOn f C)
    (hsubgrad : ∀ u ∈ C, ∀ v ∈ C, f u + ⟪gradf u, v - u⟫_ℝ ≤ f v)
    {x g : ℕ → Ω → H} {η G D : ℝ} (hη : 0 < η)
    (hx_adp : StronglyAdapted ℱ x) (hx0_mem : ∀ ω, x 0 ω ∈ C)
    (hrec : ∀ k ω, x (k + 1) ω = projSgdStep C η (g k ω) (x k ω))
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 := by
  have hx_mem := mem_projSgdStep_iterates hne hclosed hconvC hx0_mem hrec
  have hx_L2 := memLp_projSgdStep_iterates hxStar hx0_L2 hg_L2 hrec
  have hgrad_L2 : ∀ k, MemLp (fun ω ↦ gradf (x k ω)) 2 P := fun k ↦
    ((hg_L2 k).condExp (by norm_num)).ae_eq (hunbiased k)
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) P := fun k ↦
    integrable_sub_of_subgrad hne hclosed hconvC hxStar hf_cont hsubgrad
      ((hx_adp k).mono (ℱ.le k)) (hx_mem k) (hx_L2 k) (hgrad_L2 k)
  have hstep : ∀ k < T, (2 * η) * ∫ ω, (f (x k ω) - f xStar) ∂P ≤
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P + η ^ 2 * G ^ 2 := by
    intro k _
    have hint_le := integral_projSgdStep_sq_le hxStar (hx_adp k) (hx_L2 k) (hx_L2 (k + 1))
      (hg_L2 k) (hgrad_L2 k) (hrec k) (hunbiased k)
    have hsub_le : ∫ ω, (f (x k ω) - f xStar) ∂P ≤
        ∫ ω, ⟪gradf (x k ω), x k ω - xStar⟫_ℝ ∂P := by
      refine integral_mono (hf_int k)
        (integrable_inner_of_memLp (hgrad_L2 k) ((hx_L2 k).sub (memLp_const xStar))) fun ω ↦ ?_
      have h1 := hsubgrad (x k ω) (hx_mem k ω) xStar hxStar
      have h2 : ⟪gradf (x k ω), xStar - x k ω⟫_ℝ = -⟪gradf (x k ω), x k ω - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hG_term := mul_le_mul_of_nonneg_left (hG k) (sq_nonneg η)
    nlinarith
  have havg_mem : ∀ ω, uniformAvgIterate (fun k ↦ x k ω) T ∈ C := fun ω ↦
    uniformAvgIterate_mem hconvC hT fun k _ ↦ hx_mem k ω
  have havg_int : Integrable (fun ω ↦ f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) P := by
    have hcomp_cont : Continuous (fun u ↦ f (Optimization.metricProj C u) - f xStar) :=
      (hf_cont.comp_continuous (Optimization.continuous_metricProj C)
        (Optimization.metricProj_mem hne hclosed hconvC)).sub continuous_const
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) P := by
      rw [show (fun ω ↦ f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) =
        fun ω ↦ f (Optimization.metricProj C (uniformAvgIterate (fun k ↦ x k ω) T)) - f xStar
        from funext fun ω ↦ by rw [Optimization.metricProj_eq_self (havg_mem ω)]]
      exact (hcomp_cont.comp_stronglyMeasurable
        (stronglyMeasurable_weightedAvgIterate (fun k ↦ (hx_adp k).mono (ℱ.le k))
          T)).aestronglyMeasurable
    have havg_L2 := (memLp_weightedAvgIterate (w := fun _ ↦ 1) hx_L2 T).sub (memLp_const xStar)
    refine (((integrable_finsetSum (Finset.range T) fun k _ ↦ (hf_int k).abs).const_mul
      (T : ℝ)⁻¹).add ((havg_L2.norm.integrable one_le_two).const_mul ‖gradf xStar‖)).mono'
      hmeas ?_
    filter_upwards with ω
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hj := apply_uniformAvgIterate_le hf hT (fun k _ ↦ hx_mem k ω)
    have hsum_sub : (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f (x k ω) - f xStar =
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (f (x k ω) - f xStar) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
    have hup : f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar ≤
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, |f (x k ω) - f xStar| := by
      have habs : ∑ k ∈ Finset.range T, (f (x k ω) - f xStar) ≤
          ∑ k ∈ Finset.range T, |f (x k ω) - f xStar| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      linarith [mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hTpos.le)]
    have hlo : -(‖gradf xStar‖ * ‖uniformAvgIterate (fun k ↦ x k ω) T - xStar‖) ≤
        f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar := by
      have h1 := hsubgrad xStar hxStar (uniformAvgIterate (fun k ↦ x k ω) T) (havg_mem ω)
      linarith [abs_real_inner_le_norm (gradf xStar) (uniformAvgIterate (fun k ↦ x k ω) T - xStar),
        neg_le_abs (⟪gradf xStar, uniformAvgIterate (fun k ↦ x k ω) T - xStar⟫_ℝ)]
    rw [Real.norm_eq_abs, abs_le]
    have hnn1 : 0 ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, |f (x k ω) - f xStar| :=
      mul_nonneg (inv_nonneg.mpr hTpos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hnn2 : 0 ≤ ‖gradf xStar‖ * ‖uniformAvgIterate (fun k ↦ x k ω) T - xStar‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simp only [uniformAvgIterate_def] at hup hlo hnn2 ⊢
    constructor <;> linarith
  have hmain := uniformAvg_sub_integral_le_of_step hf (by positivity) hT (fun k _ ω ↦ hx_mem k ω)
    (fun k _ ↦ hf_int k) havg_int hD hstep
  have hrhs : D ^ 2 / (2 * η * (T : ℝ)) + η ^ 2 * G ^ 2 / (2 * η) =
      D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 := by field_simp [hη.ne']
  linarith

/-- **General Lipschitz convex projected SGD convergence rate**: with the optimal stepsize
`η = D / (G √T)`, the uniformly averaged iterate achieves `E[f(x̄_T) - f(x*)] ≤ G D / √T`. -/
theorem sgd_convex_averaged_rate [IsProbabilityMeasure P]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconvC : Convex ℝ C)
    {f : H → ℝ} {gradf : H → H} {xStar : H} (hxStar : xStar ∈ C)
    (hf : ConvexOn ℝ C f) (hf_cont : ContinuousOn f C)
    (hsubgrad : ∀ u ∈ C, ∀ v ∈ C, f u + ⟪gradf u, v - u⟫_ℝ ≤ f v)
    {x g : ℕ → Ω → H} {G D : ℝ} (hG_pos : 0 < G) (hD_pos : 0 < D)
    {T : ℕ} (hT : 1 ≤ T)
    (hx_adp : StronglyAdapted ℱ x) (hx0_mem : ∀ ω, x 0 ω ∈ C)
    (hrec : ∀ k ω, x (k + 1) ω =
      projSgdStep C (D / (G * Real.sqrt (T : ℝ))) (g k ω) (x k ω))
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hG : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      G * D / Real.sqrt (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hrate := sgd_convex_averaged_rate_of_step hne hclosed hconvC hxStar hf hf_cont hsubgrad
    (by positivity) hx_adp hx0_mem hrec hx0_L2 hg_L2 hunbiased hG hD hT
  have hcalc : D ^ 2 / (2 * (D / (G * Real.sqrt (T : ℝ))) * (T : ℝ)) +
      D / (G * Real.sqrt (T : ℝ)) * G ^ 2 / 2 = G * D / Real.sqrt (T : ℝ) := by
    have hsq := Real.sq_sqrt hTpos.le
    field_simp [hG_pos.ne', hD_pos.ne', hsqrt.ne', hTpos.ne']; nlinarith [hsq]
  linarith

end ConvexProjectedSGD

/-! ### Section 4: Smooth Convex SGD -/

section SmoothConvexSGD

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Constant-stepsize convergence bound for smooth convex unconstrained SGD under expected
smoothness noise `E[‖g_k - ∇f(x_k)‖²] ≤ 2 A E[f(x_k) - f(x*)] + σ²`:
for `0 < η ≤ 1 / (2 (L + A))`, `E[f(x̄_T) - f(x*)] ≤ D² / (η T) + η σ²`. -/
theorem sgd_smoothConvex_expectedSmoothness_step_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {L A σ D η : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * (L + A)))
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H}
    (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω = x k ω - η • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x k ω) - f xStar) ∂P + σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      D ^ 2 / (η * (T : ℝ)) + η * σ ^ 2 := by
  have hrec_proj : ∀ k ω, x (k + 1) ω = projSgdStep Set.univ η (g k ω) (x k ω) := fun k ω ↦ by
    rw [projSgdStep_univ]; exact hrec k ω
  have hx_L2 := memLp_projSgdStep_iterates (Set.mem_univ xStar) hx0_L2 hg_L2 hrec_proj
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) P := fun k ↦
    integrable_sub_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
  have hstep : ∀ k < T, η * ∫ ω, (f (x k ω) - f xStar) ∂P ≤
      ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P - ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P + η ^ 2 * σ ^ 2 := by
    intro k _
    have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
    have hstrong : ∫ ω, (f (x k ω) - f xStar) ∂P + (0 / 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P ≤
        ∫ ω, ⟪gradf (x k ω), x k ω - xStar⟫_ℝ ∂P := by
      rw [zero_div, zero_mul, add_zero]
      refine integral_mono (hf_int k)
        (integrable_inner_of_memLp hgrad_L2 ((hx_L2 k).sub (memLp_const xStar))) fun ω ↦ ?_
      have h1 := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x k ω)) xStar
      have h2 : ⟪gradf (x k ω), xStar - x k ω⟫_ℝ = -⟪gradf (x k ω), x k ω - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    linarith [integral_smooth_sgd_oneStep_le hL hA hη_pos hη_le hsmooth hmin (hx_adp k)
      (hx_L2 k) (hx_L2 (k + 1)) (hg_L2 k) (hrec_proj k) (hunbiased k) hstrong (hvar k)]
  have hmain := uniformAvg_sub_integral_le_of_step hf hη_pos hT (fun _ _ _ ↦ Set.mem_univ _)
    (fun k _ ↦ hf_int k) (integrable_sub_of_hasLipschitzGrad hsmooth hmin
      (memLp_weightedAvgIterate (w := fun _ ↦ 1) hx_L2 T)) hD hstep
  have hrhs : D ^ 2 / (η * (T : ℝ)) + η ^ 2 * σ ^ 2 / η = D ^ 2 / (η * (T : ℝ)) + η * σ ^ 2 := by
    field_simp [hη_pos.ne']
  linarith

/-- Tuned smooth convex SGD convergence rate under expected-smoothness noise:
at `η = D / (2 (L + A) D + σ √T)`,
`E[f(x̄_T) - f(x*)] ≤ 2 (L + A) D² / T + 2 σ D / √T`. -/
theorem sgd_smoothConvex_expectedSmoothness_averaged_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {L A σ D : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hD_pos : 0 < D)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H} {T : ℕ} (hT : 1 ≤ T)
    (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω =
      x k ω - (D / (2 * (L + A) * D + σ * Real.sqrt (T : ℝ))) • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x k ω) - f xStar) ∂P + σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      2 * (L + A) * D ^ 2 / (T : ℝ) + 2 * σ * D / Real.sqrt (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  set denom : ℝ := 2 * (L + A) * D + σ * Real.sqrt (T : ℝ)
  have hLA_pos : 0 < 2 * (L + A) := by linarith
  have hdenom_pos : 0 < denom := by nlinarith [mul_nonneg hσ hsqrt.le]
  have hη_pos : 0 < D / denom := div_pos hD_pos hdenom_pos
  have hη_le : D / denom ≤ 1 / (2 * (L + A)) := by
    rw [div_le_div_iff₀ hdenom_pos hLA_pos]; nlinarith [mul_nonneg hσ hsqrt.le]
  have hrate := sgd_smoothConvex_expectedSmoothness_step_rate hL hA hη_pos hη_le hf hsmooth hmin
    hx_adp hrec hx0_L2 hg_L2 hunbiased hvar hD hT
  have hterm1 : D ^ 2 / ((D / denom) * (T : ℝ)) =
      2 * (L + A) * D ^ 2 / (T : ℝ) + σ * D / Real.sqrt (T : ℝ) := by
    have hsq := Real.sq_sqrt hTpos.le
    field_simp [hD_pos.ne', hdenom_pos.ne', hTpos.ne', hsqrt.ne']; dsimp [denom]; nlinarith [hsq]
  have hterm2 : (D / denom) * σ ^ 2 ≤ σ * D / Real.sqrt (T : ℝ) := by
    by_cases hσ0 : σ = 0
    · simp [hσ0]
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      have hle : D / denom ≤ D / (σ * Real.sqrt (T : ℝ)) := by
        refine div_le_div_of_nonneg_left hD_pos.le (mul_pos hσ_pos hsqrt) ?_
        dsimp [denom]; nlinarith
      calc (D / denom) * σ ^ 2 ≤ (D / (σ * Real.sqrt (T : ℝ))) * σ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg σ)
        _ = σ * D / Real.sqrt (T : ℝ) := by field_simp [hσ_pos.ne', hsqrt.ne']
  rw [hterm1] at hrate
  linarith [show 2 * (L + A) * D ^ 2 / (T : ℝ) + 2 * σ * D / Real.sqrt (T : ℝ) =
    (2 * (L + A) * D ^ 2 / (T : ℝ) + σ * D / Real.sqrt (T : ℝ)) + σ * D / Real.sqrt (T : ℝ) by
      ring]

/-- **Smooth convex SGD convergence rate**: under bounded variance `E[‖g_k - ∇f(x_k)‖²] ≤ σ²`,
at `η = D / (2 L D + σ √T)` the uniformly averaged iterate achieves
`E[f(x̄_T) - f(x*)] ≤ 2 L D² / T + 2 σ D / √T`. -/
theorem sgd_smoothConvex_averaged_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {L σ D : ℝ}
    (hL : 0 < L) (hσ : 0 ≤ σ) (hD_pos : 0 < D)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H} {T : ℕ} (hT : 1 ≤ T)
    (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω =
      x k ω - (D / (2 * L * D + σ * Real.sqrt (T : ℝ))) • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) :
    ∫ ω, (f (uniformAvgIterate (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      2 * L * D ^ 2 / (T : ℝ) + 2 * σ * D / Real.sqrt (T : ℝ) := by
  simpa using sgd_smoothConvex_expectedSmoothness_averaged_rate (A := 0) hL le_rfl hσ hD_pos
    hf hsmooth hmin hT hx_adp (by simpa using hrec) hx0_L2 hg_L2 hunbiased
    (fun k ↦ by simpa using hvar k) hD

end SmoothConvexSGD

/-! ### Section 5: Strongly Convex SGD — Robbins–Monro, Stich Polynomial & Exponential Rates -/

section StronglyConvexSGD

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step expected squared-distance recursion for strongly convex smooth unconstrained SGD:
when `0 < η k ≤ 1 / (2 L)`,
`E[‖x_{k+1} - x*‖²] ≤ (1 - μ η_k) E[‖x_k - x*‖²] - η_k E[f(x_k) - f(x*)] + η_k² σ²`. -/
theorem sgd_stronglyConvex_oneStep_recursion [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ : ℝ}
    (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H} {η : ℕ → ℝ}
    (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω = x k ω - η k • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    {k : ℕ} (hη_pos : 0 < η k) (hη_le : η k ≤ 1 / (2 * L)) :
    ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * η k) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P -
        η k * ∫ ω, (f (x k ω) - f xStar) ∂P + (η k) ^ 2 * σ ^ 2 := by
  have hrec_proj : ∀ j ω, x (j + 1) ω = projSgdStep Set.univ (η j) (g j ω) (x j ω) := fun j ω ↦ by
    rw [projSgdStep_univ]; exact hrec j ω
  have hx_L2 := memLp_projSgdStep_iterates (Set.mem_univ xStar) hx0_L2 hg_L2 hrec_proj
  have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
  have hf_int := integrable_sub_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
  have hxk_sq := ((hx_L2 k).sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have hinner_grad := integrable_inner_of_memLp hgrad_L2 ((hx_L2 k).sub (memLp_const xStar))
  have hstrong : ∫ ω, (f (x k ω) - f xStar) ∂P + (μ / 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, ⟪gradf (x k ω), x k ω - xStar⟫_ℝ ∂P := by
    have h1 := integral_mono (hf_int.add (hxk_sq.const_mul (μ / 2))) hinner_grad fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x k ω)) xStar
      have h2 : ⟪gradf (x k ω), xStar - x k ω⟫_ℝ = -⟪gradf (x k ω), x k ω - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [norm_sub_rev] at hsc; linarith
    have hadd := integral_add hf_int (hxk_sq.const_mul (μ / 2))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 hadd
    rw [hadd, integral_const_mul] at h1
    exact h1
  exact integral_smooth_sgd_oneStep_le hL le_rfl hη_pos (by simpa using hη_le)
    hsmooth hmin (hx_adp k) (hx_L2 k) (hx_L2 (k + 1)) (hg_L2 k) (hrec_proj k)
    (hunbiased k) hstrong (by simpa using hvar k)

private lemma geometric_contraction_unroll {r : ℕ → ℝ} {q b : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hb0 : 0 ≤ b)
    {N : ℕ} (hstep : ∀ k < N, r (k + 1) ≤ q * r k + b) :
    r N ≤ q ^ N * r 0 + (1 - q)⁻¹ * b := by
  have hunroll : ∀ n ≤ N, r n ≤ q ^ n * r 0 + (∑ j ∈ Finset.range n, q ^ j) * b := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn_lt := Nat.lt_of_succ_le hn
      have h1 := hstep n hn_lt
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hn_lt)) hq0
      have hsum : ∑ j ∈ Finset.range (n + 1), q ^ j = 1 + q * ∑ j ∈ Finset.range n, q ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [pow_succ']; ring
      rw [hsum, pow_succ']; linarith
  have hgeom := mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hq0 hq1 N) hb0
  linarith [hunroll N le_rfl]

/-- **Stich polynomial-averaging rate for strongly convex smooth SGD**:
with Robbins–Monro stepsizes `η k = 2 / (μ (k + γ))` (`γ ≥ max 2 (4 L / μ)`) and linear weights
`w k = k + γ - 1`,
`E[f(x̃_T) - f(x*)] ≤ μ γ (γ - 1) D² / (T (T + 2 γ - 3)) + 4 σ² / (μ (T + 2 γ - 3))`. -/
theorem sgd_stronglyConvex_stich_polynomial_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ D γ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hγ : max 2 (4 * L / μ) ≤ γ)
    (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H}
    (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω = x k ω - (2 / (μ * ((k : ℝ) + γ))) • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (f (weightedAvgIterate (fun k ↦ (k : ℝ) + γ - 1) (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      μ * γ * (γ - 1) * D ^ 2 / ((T : ℝ) * ((T : ℝ) + 2 * γ - 3)) +
        4 * σ ^ 2 / (μ * ((T : ℝ) + 2 * γ - 3)) := by
  have hγ2 : 2 ≤ γ := (le_max_left _ _).trans hγ
  have hγL : 4 * L / μ ≤ γ := (le_max_right _ _).trans hγ
  let η : ℕ → ℝ := fun k ↦ 2 / (μ * ((k : ℝ) + γ))
  let w : ℕ → ℝ := fun k ↦ (k : ℝ) + γ - 1
  let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  let s : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂P
  let Φ : ℕ → ℝ := fun k ↦ μ * ((k : ℝ) + γ - 1) * ((k : ℝ) + γ - 2) / 2
  have hrec_proj : ∀ k ω, x (k + 1) ω = projSgdStep Set.univ (η k) (g k ω) (x k ω) := fun k ω ↦ by
    rw [projSgdStep_univ]; exact hrec k ω
  have hx_L2 := memLp_projSgdStep_iterates (Set.mem_univ xStar) hx0_L2 hg_L2 hrec_proj
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) P := fun k ↦
    integrable_sub_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦ by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by
    dsimp [η]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; positivity
  have hη_le : ∀ k : ℕ, η k ≤ 1 / (2 * L) := fun k ↦ by
    dsimp [η]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 4 * L ≤ γ * μ := (div_le_iff₀ hμ).mp hγL
    have hμk : 4 * L ≤ μ * ((k : ℝ) + γ) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hstep : ∀ k : ℕ, w k * s k ≤ Φ k * r k - Φ (k + 1) * r (k + 1) + (2 / μ) * σ ^ 2 := by
    intro k
    have h1 := sgd_stronglyConvex_oneStep_recursion hL hf hsmooth hmin hx_adp hrec hx0_L2 hg_L2
      hunbiased hvar (k := k) (hη_pos k) (hη_le k)
    change r (k + 1) ≤ (1 - μ * η k) * r k - η k * s k + (η k) ^ 2 * σ ^ 2 at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos (hw_pos k) (hη_pos k)).le
    have hkg_pos : 0 < (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc1 : (w k / η k) * (1 - μ * η k) = Φ k := by
      dsimp [w, η, Φ]; field_simp [hμ.ne', hkg_pos.ne']
    have hc2 : w k / η k = Φ (k + 1) := by
      dsimp [w, η, Φ]; push_cast; field_simp [hμ.ne', hkg_pos.ne']; ring
    have hc3 : (w k / η k) * η k = w k := div_mul_cancel₀ (w k) (hη_pos k).ne'
    have hc4 : (w k / η k) * (η k) ^ 2 ≤ 2 / μ := by
      rw [show (w k / η k) * (η k) ^ 2 = w k * η k by field_simp [(hη_pos k).ne']]
      dsimp [w, η]
      rw [show ((k : ℝ) + γ - 1) * (2 / (μ * ((k : ℝ) + γ))) =
        (2 / μ) * (((k : ℝ) + γ - 1) / ((k : ℝ) + γ)) by field_simp [hμ.ne', hkg_pos.ne']]
      have hfrac : ((k : ℝ) + γ - 1) / ((k : ℝ) + γ) ≤ 1 := by rw [div_le_one hkg_pos]; linarith
      linarith [mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ 2 / μ)]
    have hσ_term : Φ (k + 1) * (η k) ^ 2 * σ ^ 2 ≤ (2 / μ) * σ ^ 2 := by
      rw [← hc2]; exact mul_le_mul_of_nonneg_right hc4 (sq_nonneg σ)
    have hlin : (w k / η k) * ((1 - μ * η k) * r k - η k * s k + (η k) ^ 2 * σ ^ 2) =
        Φ k * r k - w k * s k + Φ (k + 1) * (η k) ^ 2 * σ ^ 2 := by
      calc (w k / η k) * ((1 - μ * η k) * r k - η k * s k + (η k) ^ 2 * σ ^ 2)
          = (w k / η k * (1 - μ * η k)) * r k - (w k / η k * η k) * s k +
              (w k / η k * (η k) ^ 2) * σ ^ 2 := by ring
        _ = Φ k * r k - w k * s k + Φ (k + 1) * (η k) ^ 2 * σ ^ 2 := by rw [hc1, hc3, ← hc2]
    rw [hlin, hc2] at hmul; linarith
  have hsum_le : ∑ k ∈ Finset.range T, w k * s k ≤
      (μ * γ * (γ - 1) / 2) * D ^ 2 + (T : ℝ) * ((2 / μ) * σ ^ 2) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (fun k ↦ Φ k * r k) T] at h1
    have hΦT_nn : 0 ≤ Φ T := by
      dsimp [Φ]; have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      exact div_nonneg (mul_nonneg (mul_nonneg hμ.le (by linarith)) (by linarith)) (by norm_num)
    have hcoeff_nn : 0 ≤ μ * γ * (γ - 1) / 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hμ.le (by linarith)) (by linarith)) (by norm_num)
    have hΦ0_r0 : Φ 0 * r 0 ≤ (μ * γ * (γ - 1) / 2) * D ^ 2 :=
      (mul_le_mul_of_nonneg_right (by dsimp [Φ]; push_cast; nlinarith)
        (integral_nonneg fun ω ↦ sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hD hcoeff_nn)
    nlinarith [mul_nonneg hΦT_nn (integral_nonneg fun ω ↦ sq_nonneg _ : 0 ≤ r T)]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hW_eq := sum_range_linear_weights γ T
  have hlin_pos : 0 < (T : ℝ) + 2 * γ - 3 := by linarith
  have hW_pos : 0 < ∑ k ∈ Finset.range T, w k := by rw [hW_eq]; positivity
  have hjensen_int := integral_weightedAvg_sub_le (hf.convexOn (fun r ↦ by positivity))
    (fun _ _ _ ↦ Set.mem_univ _) (fun k _ ↦ (hw_pos k).le) hW_pos (fun k _ ↦ hf_int k)
    (integrable_sub_of_hasLipschitzGrad hsmooth hmin (memLp_weightedAvgIterate (w := w) hx_L2 T))
  have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hW_pos.le)
  have halg : (∑ k ∈ Finset.range T, w k)⁻¹ *
      ((μ * γ * (γ - 1) / 2) * D ^ 2 + (T : ℝ) * ((2 / μ) * σ ^ 2)) =
      μ * γ * (γ - 1) * D ^ 2 / ((T : ℝ) * ((T : ℝ) + 2 * γ - 3)) +
        4 * σ ^ 2 / (μ * ((T : ℝ) + 2 * γ - 3)) := by
    rw [hW_eq]; field_simp [hμ.ne', hTpos.ne', hlin_pos.ne']; ring
  linarith [hjensen_int]

/-- **Constant-stepsize exponentially weighted SGD rate** for strongly convex smooth objectives:
for `0 < η ≤ 1 / (2 L)` with weights `w k = ((1 - μ η) ^ (k + 1))⁻¹`,
`E[f(x̃_T) - f(x*)] ≤ (D² / η) exp(-μ η T) + η σ²`. -/
theorem sgd_stronglyConvex_expWeighted_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ D η : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L))
    (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hmin : IsMinOn f Set.univ xStar)
    {x g : ℕ → Ω → H} (hx_adp : StronglyAdapted ℱ x)
    (hrec : ∀ k ω, x (k + 1) ω = x k ω - η • g k ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (f (weightedAvgIterate (fun k ↦ ((1 - μ * η) ^ (k + 1))⁻¹)
        (fun k ↦ x k ω) T) - f xStar) ∂P ≤
      (D ^ 2 / η) * Real.exp (-μ * η * (T : ℝ)) + η * σ ^ 2 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [show (fun ω ↦ f (weightedAvgIterate (fun k ↦ ((1 - μ * η) ^ (k + 1))⁻¹)
      (fun k ↦ x k ω) T) - f xStar) = fun _ ↦ 0 by ext ω; simp [Subsingleton.elim _ xStar],
      integral_zero]
    positivity
  have hμη_pos : 0 < μ * η := mul_pos hμ hη_pos
  have hμη_le : μ * η ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hη_le hμ.le
    have h2 := mul_le_mul_of_nonneg_right (hf.le_of_hasLipschitzGrad hsmooth)
      (by positivity : (0 : ℝ) ≤ 1 / (2 * L))
    have h3 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL.ne']
    linarith
  set q : ℝ := 1 - μ * η
  have hq_pos : 0 < q := by dsimp [q]; linarith
  let w : ℕ → ℝ := fun k ↦ (q ^ (k + 1))⁻¹
  let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  let s : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂P
  have hrec_proj : ∀ k ω, x (k + 1) ω = projSgdStep Set.univ η (g k ω) (x k ω) := fun k ω ↦ by
    rw [projSgdStep_univ]; exact hrec k ω
  have hx_L2 := memLp_projSgdStep_iterates (Set.mem_univ xStar) hx0_L2 hg_L2 hrec_proj
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) P := fun k ↦
    integrable_sub_of_hasLipschitzGrad hsmooth hmin (hx_L2 k)
  have hw_pos : ∀ k : ℕ, 0 < w k := fun k ↦ inv_pos.mpr (pow_pos hq_pos (k + 1))
  have hstep : ∀ k : ℕ, η * (w k * s k) ≤
      (q ^ k)⁻¹ * r k - (q ^ (k + 1))⁻¹ * r (k + 1) + w k * (η ^ 2 * σ ^ 2) := by
    intro k
    have h1 := sgd_stronglyConvex_oneStep_recursion hL hf hsmooth hmin hx_adp hrec hx0_L2 hg_L2
      hunbiased hvar (k := k) hη_pos hη_le
    change r (k + 1) ≤ q * r k - η * s k + η ^ 2 * σ ^ 2 at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (hw_pos k).le
    have hwq : w k * q = (q ^ k)⁻¹ := by dsimp [w]; rw [pow_succ]; field_simp [hq_pos.ne']
    have hlin : w k * (q * r k - η * s k + η ^ 2 * σ ^ 2) =
        (q ^ k)⁻¹ * r k - η * (w k * s k) + w k * (η ^ 2 * σ ^ 2) := by
      rw [mul_add, mul_sub, ← mul_assoc, hwq, mul_left_comm (w k) η (s k)]
    rw [hlin] at hmul; dsimp [w] at hmul ⊢; linarith
  set W : ℝ := ∑ k ∈ Finset.range T, w k
  have hW_ge : (q ^ T)⁻¹ ≤ W := by
    simpa [w, Nat.sub_add_cancel hT] using Finset.single_le_sum (fun k _ ↦ (hw_pos k).le)
      (Finset.mem_range.mpr (Nat.sub_lt hT Nat.zero_lt_one))
  have hW_pos : 0 < W := lt_of_lt_of_le (inv_pos.mpr (pow_pos hq_pos T)) hW_ge
  have hsum_le : η * ∑ k ∈ Finset.range T, w k * s k ≤ D ^ 2 + W * (η ^ 2 * σ ^ 2) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_range_sub' (fun k ↦ (q ^ k)⁻¹ * r k) T, pow_zero, inv_one, one_mul] at h1
    nlinarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg hq_pos.le T))
      (integral_nonneg fun ω ↦ sq_nonneg _ : 0 ≤ r T)]
  have hjensen_int := integral_weightedAvg_sub_le (hf.convexOn (fun r ↦ by positivity))
    (fun _ _ _ ↦ Set.mem_univ _) (fun k _ ↦ (hw_pos k).le) hW_pos (fun k _ ↦ hf_int k)
    (integrable_sub_of_hasLipschitzGrad hsmooth hmin (memLp_weightedAvgIterate (w := w) hx_L2 T))
  have hinv_W : W⁻¹ ≤ q ^ T := by
    have := inv_anti₀ (inv_pos.mpr (pow_pos hq_pos T)) hW_ge; rwa [inv_inv] at this
  have hq_exp : q ^ T ≤ Real.exp (-μ * η * (T : ℝ)) := by
    simpa [q, neg_mul] using one_sub_pow_le_exp_neg (a := μ * η) (by linarith) T
  have h1 : W⁻¹ * ∑ k ∈ Finset.range T, w k * s k ≤ D ^ 2 / (η * W) + η * σ ^ 2 := by
    have hdenom : 0 < η * W := mul_pos hη_pos hW_pos
    rw [show D ^ 2 / (η * W) + η * σ ^ 2 = (D ^ 2 + W * (η ^ 2 * σ ^ 2)) / (η * W) by
      field_simp [hη_pos.ne', hW_pos.ne'], le_div_iff₀ hdenom]
    have hmul : W⁻¹ * (∑ k ∈ Finset.range T, w k * s k) * (η * W) =
        η * ∑ k ∈ Finset.range T, w k * s k := by field_simp [hW_pos.ne']
    linarith
  have h2 : D ^ 2 / (η * W) = (D ^ 2 / η) * W⁻¹ := by field_simp [hη_pos.ne', hW_pos.ne']
  have h3 := mul_le_mul_of_nonneg_left (hinv_W.trans hq_exp) (div_nonneg (sq_nonneg D) hη_pos.le)
  linarith [hjensen_int]

/-- **Two-phase constant-then-Robbins–Monro Stich SGD rate**: running `T₁` constant-stepsize
iterations at `η = 1 / (2 L)` followed by `T₂ ≥ 1` Robbins–Monro polynomial-averaged iterations
at `η_j = 2 / (μ (j + 4 L / μ))` with weights `w_j = j + 4 L / μ - 1` yields
`E[f(x̃_{T₁,T₂}) - f(x*)] ≤ (2 L D² / T₂) exp(-μ T₁ / (2 L)) + 5 σ² / (μ T₂)`. -/
theorem sgd_stronglyConvex_twoPhase_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ D : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hmin : IsMinOn f Set.univ xStar) {x g : ℕ → Ω → H} {T₁ T₂ : ℕ} (hT₂ : 1 ≤ T₂)
    (hx_adp : StronglyAdapted ℱ x)
    (hrec₁ : ∀ k < T₁, ∀ ω, x (k + 1) ω = x k ω - (1 / (2 * L)) • g k ω)
    (hrec₂ : ∀ j ω, x (T₁ + j + 1) ω =
      x (T₁ + j) ω - (2 / (μ * ((j : ℝ) + 4 * L / μ))) • g (T₁ + j) ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) :
    ∫ ω, (f (weightedAvgIterate (fun j ↦ (j : ℝ) + 4 * L / μ - 1)
        (fun j ↦ x (T₁ + j) ω) T₂) - f xStar) ∂P ≤
      (2 * L * D ^ 2 / (T₂ : ℝ)) * Real.exp (-μ * (T₁ : ℝ) / (2 * L)) +
        5 * σ ^ 2 / (μ * (T₂ : ℝ)) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [show (fun ω ↦ f (weightedAvgIterate (fun j ↦ (j : ℝ) + 4 * L / μ - 1)
      (fun j ↦ x (T₁ + j) ω) T₂) - f xStar) = fun _ ↦ 0 by ext ω; simp [Subsingleton.elim _ xStar],
      integral_zero]
    positivity
  have hμL : μ ≤ L := hf.le_of_hasLipschitzGrad hsmooth
  let η : ℕ → ℝ := fun k ↦
    if k < T₁ then 1 / (2 * L) else 2 / (μ * (((k - T₁ : ℕ) : ℝ) + 4 * L / μ))
  have hrec : ∀ k ω, x (k + 1) ω = x k ω - η k • g k ω := fun k ω ↦ by
    by_cases hk : k < T₁
    · simp only [η, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]; exact hrec₁ k hk ω
    · simp only [η, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hk)] using hrec₂ (k - T₁) ω
  have hx_L2 := memLp_projSgdStep_iterates (Set.mem_univ xStar) hx0_L2 hg_L2
    (fun k ω ↦ by rw [projSgdStep_univ]; exact hrec k ω)
  let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  set q : ℝ := 1 - μ / (2 * L)
  have hq_nonneg : 0 ≤ q := by
    have : μ / (2 * L) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_lt_one : q < 1 := by linarith [show (0 : ℝ) < μ / (2 * L) by positivity]
  have hphase1_step : ∀ k < T₁, r (k + 1) ≤ q * r k + (1 / (2 * L)) ^ 2 * σ ^ 2 := by
    intro k hk
    have hηk : η k = 1 / (2 * L) := ite_eq_left_iff.mpr fun h ↦ absurd hk h
    have h1 := sgd_stronglyConvex_oneStep_recursion hL hf hsmooth hmin hx_adp hrec hx0_L2 hg_L2
      hunbiased hvar (k := k) (by rw [hηk]; positivity) (by rw [hηk])
    have hs_nn : 0 ≤ ∫ ω, (f (x k ω) - f xStar) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
    rw [hηk] at h1
    change r (k + 1) ≤ (1 - μ * (1 / (2 * L))) * r k - (1 / (2 * L)) *
      ∫ ω, (f (x k ω) - f xStar) ∂P + (1 / (2 * L)) ^ 2 * σ ^ 2 at h1
    rw [show 1 - μ * (1 / (2 * L)) = q by dsimp [q]; ring] at h1
    nlinarith [show (0 : ℝ) < 1 / (2 * L) by positivity]
  have hrT1_le : r T₁ ≤ Real.exp (-μ * (T₁ : ℝ) / (2 * L)) * D ^ 2 + σ ^ 2 / (2 * L * μ) := by
    have hunroll := geometric_contraction_unroll hq_nonneg hq_lt_one (by positivity) hphase1_step
    have hq_exp : q ^ T₁ ≤ Real.exp (-μ * (T₁ : ℝ) / (2 * L)) := by
      have h := one_sub_pow_le_exp_neg (a := μ / (2 * L))
        (by rw [div_le_one (by positivity)]; linarith) T₁
      simpa [q, show -(μ / (2 * L)) * (T₁ : ℝ) = -μ * (T₁ : ℝ) / (2 * L) by ring] using h
    have hterm1 : q ^ T₁ * r 0 ≤ Real.exp (-μ * (T₁ : ℝ) / (2 * L)) * D ^ 2 :=
      (mul_le_mul_of_nonneg_right hq_exp (integral_nonneg fun ω ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le)
    have hterm2 : (1 - q)⁻¹ * ((1 / (2 * L)) ^ 2 * σ ^ 2) = σ ^ 2 / (2 * L * μ) := by
      dsimp [q]; field_simp [hL.ne', hμ.ne']; ring
    linarith
  let ℱ' : Filtration ℕ mΩ :=
    { seq := fun j ↦ ℱ (T₁ + j), mono' := fun i j hij ↦ ℱ.mono (Nat.add_le_add_left hij T₁),
      le' := fun j ↦ ℱ.le (T₁ + j) }
  set γ : ℝ := 4 * L / μ
  have hγ_ge4 : 4 ≤ γ := by dsimp [γ]; rw [le_div_iff₀ hμ]; linarith
  set D1Sq : ℝ := Real.exp (-μ * (T₁ : ℝ) / (2 * L)) * D ^ 2 + σ ^ 2 / (2 * L * μ)
  have hD1Sq_nn : 0 ≤ D1Sq := by dsimp [D1Sq]; positivity
  have hphase2 := sgd_stronglyConvex_stich_polynomial_rate (ℱ := ℱ')
    (x := fun j ↦ x (T₁ + j)) (g := fun j ↦ g (T₁ + j)) (D := Real.sqrt D1Sq) (γ := γ)
    hμ hL (max_le (by linarith) le_rfl) hf hsmooth hmin (fun j ↦ hx_adp (T₁ + j))
    (fun j ω ↦ by simpa [Nat.add_assoc] using hrec₂ j ω)
    (hx_L2 (T₁ + 0)) (fun j ↦ hg_L2 (T₁ + j))
    (fun j ↦ hunbiased (T₁ + j)) (fun j ↦ hvar (T₁ + j))
    (by rw [Nat.add_zero, Real.sq_sqrt hD1Sq_nn]; exact hrT1_le) hT₂
  rw [Real.sq_sqrt hD1Sq_nn] at hphase2
  have hT2_pos : (0 : ℝ) < T₂ := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₂)
  have hT2_ge1 : (1 : ℝ) ≤ T₂ := Nat.one_le_cast.mpr hT₂
  have hlin_pos : 0 < (T₂ : ℝ) + 2 * γ - 3 := by linarith
  have hratio_half : (γ - 1) / ((T₂ : ℝ) + 2 * γ - 3) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hlin_pos (by norm_num)]; linarith
  have htermA : μ * γ * (γ - 1) * D1Sq / ((T₂ : ℝ) * ((T₂ : ℝ) + 2 * γ - 3)) ≤
      (2 * L * D ^ 2 / (T₂ : ℝ)) * Real.exp (-μ * (T₁ : ℝ) / (2 * L)) + σ ^ 2 / (μ * (T₂ : ℝ)) := by
    have hsplit : μ * γ * (γ - 1) * D1Sq / ((T₂ : ℝ) * ((T₂ : ℝ) + 2 * γ - 3)) =
        (4 * L * D1Sq / (T₂ : ℝ)) * ((γ - 1) / ((T₂ : ℝ) + 2 * γ - 3)) := by
      dsimp [γ]; field_simp [hμ.ne', hT2_pos.ne', hlin_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hratio_half
      (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 * L by positivity) hD1Sq_nn) hT2_pos.le)
    have hsimp : (4 * L * D1Sq / (T₂ : ℝ)) * (1 / 2) =
        (2 * L * D ^ 2 / (T₂ : ℝ)) * Real.exp (-μ * (T₁ : ℝ) / (2 * L)) +
          σ ^ 2 / (μ * (T₂ : ℝ)) := by
      dsimp [D1Sq]; field_simp [hL.ne', hμ.ne', hT2_pos.ne']; ring
    linarith
  have htermB : 4 * σ ^ 2 / (μ * ((T₂ : ℝ) + 2 * γ - 3)) ≤ 4 * σ ^ 2 / (μ * (T₂ : ℝ)) := by
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos hμ hT2_pos) ?_; nlinarith
  have h5 : σ ^ 2 / (μ * (T₂ : ℝ)) + 4 * σ ^ 2 / (μ * (T₂ : ℝ)) =
      5 * σ ^ 2 / (μ * (T₂ : ℝ)) := by ring
  linarith [hphase2, htermA, htermB, h5]

/-- **Stich two-phase exponential-decay rate** (`T₁ = T₂ = T`):
running `T ≥ 1` constant-stepsize iterations followed by `T` Robbins–Monro polynomial-averaged
iterations achieves
`E[f(x̃_T) - f(x*)] ≤ 2 L D² exp(-μ T / (2 L)) + 5 σ² / (μ T)`. -/
theorem sgd_stronglyConvex_stich_exp_rate [IsProbabilityMeasure P]
    {f : H → ℝ} {gradf : H → H} {xStar : H} {μ L σ D : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hmin : IsMinOn f Set.univ xStar) {x g : ℕ → Ω → H} {T : ℕ} (hT : 1 ≤ T)
    (hx_adp : StronglyAdapted ℱ x)
    (hrec₁ : ∀ k < T, ∀ ω, x (k + 1) ω = x k ω - (1 / (2 * L)) • g k ω)
    (hrec₂ : ∀ j ω, x (T + j + 1) ω =
      x (T + j) ω - (2 / (μ * ((j : ℝ) + 4 * L / μ))) • g (T + j) ω)
    (hx0_L2 : MemLp (x 0) 2 P) (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hunbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω))
    (hvar : ∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hD : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P ≤ D ^ 2) :
    ∫ ω, (f (weightedAvgIterate (fun j ↦ (j : ℝ) + 4 * L / μ - 1)
        (fun j ↦ x (T + j) ω) T) - f xStar) ∂P ≤
      2 * L * D ^ 2 * Real.exp (-μ * (T : ℝ) / (2 * L)) + 5 * σ ^ 2 / (μ * (T : ℝ)) := by
  have h := sgd_stronglyConvex_twoPhase_rate hμ hL hf hsmooth hmin hT hx_adp hrec₁ hrec₂
    hx0_L2 hg_L2 hunbiased hvar hD
  have hdiv_le : 2 * L * D ^ 2 / (T : ℝ) ≤ 2 * L * D ^ 2 :=
    div_le_self (by positivity) (Nat.one_le_cast.mpr hT)
  have hexp_mul := mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos (-μ * (T : ℝ) / (2 * L))).le
  linarith

end StronglyConvexSGD

/-! ### Section 6: Exact `1 / B` Mini-Batch Variance Scaling -/

section MiniBatchVariance

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- **Exact mini-batch variance reduction identity**: for `B ≥ 1` pairwise independent
square-integrable Hilbert-space random vectors `X : Fin B → Ω → H` with common mean `m`,
`E[‖B⁻¹ ∑_i X_i - m‖²] = B⁻² ∑_i E[‖X_i - m‖²]`. -/
theorem minibatch_variance_reduction_identity [IsProbabilityMeasure P]
    {B : ℕ} (hB : 1 ≤ B) {X : Fin B → Ω → H} {m : H}
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ i : Fin B, MemLp (X i) 2 P) (hmean : ∀ i : Fin B, ∫ ω, X i ω ∂P = m) :
    ∫ ω, ‖(B : ℝ)⁻¹ • (∑ i : Fin B, X i ω) - m‖ ^ 2 ∂P =
      (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hsum_mean : ∑ i : Fin B, ∫ ω', X i ω' ∂P = (B : ℝ) • m := by
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ B m).symm
  have hpt : (fun ω ↦ ‖(B : ℝ)⁻¹ • (∑ i : Fin B, X i ω) - m‖ ^ 2) =
      fun ω ↦ (B : ℝ)⁻¹ ^ 2 * ‖(∑ i : Fin B, X i ω) - ∑ i : Fin B, ∫ ω', X i ω' ∂P‖ ^ 2 := by
    ext ω
    have hsmul : (B : ℝ)⁻¹ • (∑ i : Fin B, X i ω) - m =
        (B : ℝ)⁻¹ • ((∑ i : Fin B, X i ω) - ∑ i : Fin B, ∫ ω', X i ω' ∂P) := by
      rw [hsum_mean, smul_sub, smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hpt, integral_const_mul,
    Optimization.integral_norm_sum_sq_sub_integral_eq_of_indepFun hIndep hX]
  simp_rw [hmean]

/-- Mini-batch variance reduction stated directly in terms of `ProbabilityTheory.miniBatchAvg`. -/
theorem minibatch_variance_reduction_miniBatchAvg [IsProbabilityMeasure P]
    {B : ℕ} (hB : 1 ≤ B) {X : Fin B → Ω → H} {m : H}
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ i : Fin B, MemLp (X i) 2 P) (hmean : ∀ i : Fin B, ∫ ω, X i ω ∂P = m) :
    ∫ ω, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ X i ω) Finset.univ - m‖ ^ 2 ∂P =
      (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P := by
  have hcard : ((Finset.univ : Finset (Fin B)).card : ℝ) = (B : ℝ) := by
    simp [Finset.card_univ, Fintype.card_fin]
  simp_rw [ProbabilityTheory.miniBatchAvg_def, hcard]
  exact minibatch_variance_reduction_identity hB hIndep hX hmean

/-- Exact `σ² / B` mini-batch variance formula when each of the `B ≥ 1` pairwise independent
samples has common mean `m` and common variance `σ²`. -/
theorem minibatch_variance_eq_div_card [IsProbabilityMeasure P]
    {B : ℕ} (hB : 1 ≤ B) {X : Fin B → Ω → H} {m : H} {σ : ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hX : ∀ i : Fin B, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin B, ∫ ω, X i ω ∂P = m) (hvar : ∀ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P = σ ^ 2) :
    ∫ ω, ‖(B : ℝ)⁻¹ • (∑ i : Fin B, X i ω) - m‖ ^ 2 ∂P = σ ^ 2 / (B : ℝ) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  rw [minibatch_variance_reduction_identity hB hIndep hX hmean]
  simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hBpos.ne']

/-- Upper-bound `σ² / B` mini-batch variance inequality when each sample has variance at most
`σ²`. -/
theorem minibatch_variance_le_div_card [IsProbabilityMeasure P]
    {B : ℕ} (hB : 1 ≤ B) {X : Fin B → Ω → H} {m : H} {σ : ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P) (hX : ∀ i : Fin B, MemLp (X i) 2 P)
    (hmean : ∀ i : Fin B, ∫ ω, X i ω ∂P = m) (hvar : ∀ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖(B : ℝ)⁻¹ • (∑ i : Fin B, X i ω) - m‖ ^ 2 ∂P ≤ σ ^ 2 / (B : ℝ) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  rw [minibatch_variance_reduction_identity hB hIndep hX hmean]
  have hsum : ∑ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P ≤ (B : ℝ) * σ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hvar i).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  calc (B : ℝ)⁻¹ ^ 2 * ∑ i : Fin B, ∫ ω, ‖X i ω - m‖ ^ 2 ∂P
      ≤ (B : ℝ)⁻¹ ^ 2 * ((B : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = σ ^ 2 / (B : ℝ) := by field_simp [hBpos.ne']

end MiniBatchVariance

/-! ### Section 7: Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

private noncomputable def fairBoolMeasure : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac true) + ((1 / 2 : ENNReal) • Measure.dirac false)
private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩
private lemma fairBoolMeasure_univ_eq_one : fairBoolMeasure Set.univ = 1 :=
  isProbabilityMeasure_fairBoolMeasure.measure_univ
private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (f true + f false) / 2 := by
  rw [fairBoolMeasure,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
private lemma condExp_const_filtration_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (hℱ : ∀ k, ℱ k = mΩ) (k : ℕ) (f : Ω → ℝ) (hf_meas : StronglyMeasurable f)
    (hf_int : Integrable f μ) : μ[f | ℱ k] =ᵐ[μ] f := by
  have _ : SigmaFinite (μ.trim bot_le) := sigmaFinite_trim_bot_iff.mpr inferInstance
  have _ : SigmaFinite (μ.trim (ℱ.le k)) := sigmaFiniteTrim_mono (ℱ.le k) bot_le
  rw [condExp_of_stronglyMeasurable (ℱ.le k) (by rw [hℱ k]; exact hf_meas) hf_int]
private lemma stronglyMeasurable_bool (f : Bool → ℝ) : StronglyMeasurable f :=
  (measurable_of_finite f).stronglyMeasurable

/-- Non-degenerate positive witness for `IsRobbinsSiegmundSequence`. -/
theorem exists_robbinsSiegmund_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (V a b c : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsRobbinsSiegmundSequence V a b c ℱ μ ∧
      V 0 true ≠ V 0 false ∧ (∀ ω, Summable (fun k ↦ a k ω)) ∧
      (∀ ω, Summable (fun k ↦ b k ω)) ∧ (∀ k ω, 0 < c k ω) := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℕ (inferInstance : MeasurableSpace Bool) le_rfl
  refine ⟨fairBoolMeasure, ℱ, fun k b ↦ (1 / 2 : ℝ) ^ k * (if b then 2 else 1),
    fun k _ ↦ (1 / 4 : ℝ) ^ (k + 1), fun k _ ↦ (1 / 4 : ℝ) ^ (k + 1),
    fun k b ↦ (1 / 2 : ℝ) ^ (k + 1) * (if b then 2 else 1), inferInstance, ?_,
    by norm_num, ?_, ?_, fun k b ↦ by cases b <;> positivity⟩
  · have hmeas : ∀ (f : ℕ → Bool → ℝ), StronglyAdapted ℱ f := fun _ _ ↦ stronglyMeasurable_bool _
    refine isRobbinsSiegmundSequence_iff.mpr ⟨hmeas _, hmeas _, hmeas _, hmeas _,
      fun _ ↦ Integrable.of_finite,
      fun _ ↦ Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity,
      fun _ ↦ Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num, fun k ↦ ?_⟩
    filter_upwards [condExp_const_filtration_ae_eq (μ := fairBoolMeasure) ℱ (fun _ ↦ rfl) k
      _ (stronglyMeasurable_bool _) Integrable.of_finite] with b hb
    rw [hb]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      { rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity,
          show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity] }
  · intro _; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective
  · intro _; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective

/-- Negative sharpness witness for `IsRobbinsSiegmundSequence`: exponential growth fails. -/
theorem not_isRobbinsSiegmundSequence_exp_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ IsRobbinsSiegmundSequence (fun k _ ↦ (2 : ℝ) ^ k) 0 0 0 ℱ μ := by
  intro h; have hstep := h.condExp_le 0
  rw [condExp_const (ℱ.le 0) ((2 : ℝ) ^ (0 + 1))] at hstep
  obtain ⟨_, hω⟩ := hstep.exists; norm_num at hω

/-- Concrete non-degenerate 1D quadratic SGD witness (`μ = 1`, `L = 1`, `σ = 1`). -/
theorem exists_stronglyConvex_sgd_quadratic_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f gradf : ℝ → ℝ) (x g : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ StrongConvexOn Set.univ (1 : ℝ) f ∧
      TauCeti.HasLipschitzGrad 1 f gradf ∧ IsMinOn f Set.univ 0 ∧ StronglyAdapted ℱ x ∧
      (∀ k ω, x (k + 1) ω = x k ω - (2 / (1 * ((k : ℝ) + 4))) • g k ω) ∧
      MemLp (x 0) 2 P ∧ (∀ k, MemLp (g k) 2 P) ∧
      (∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradf (x k ω)) ∧
      (∀ k, ∫ ω, ‖g k ω - gradf (x k ω)‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      ∫ ω, ‖x 0 ω - 0‖ ^ 2 ∂P ≤ (1 : ℝ) ^ 2 ∧ x 1 true ≠ x 1 false := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k = 0 then ⊥ else inferInstance
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0; · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun k ↦ by by_cases hk : k = 0 <;> simp [hk] }
  let η : ℕ → ℝ := fun k ↦ 2 / (1 * ((k : ℝ) + 4))
  let x : ℕ → Bool → ℝ := fun k b ↦ Nat.rec (fun _ ↦ (1 : ℝ))
    (fun j prev b' ↦ if j = 0 then prev b' - η 0 * (prev b' + if b' then 1 else -1)
      else prev b' - η j * prev b') k b
  let g : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then x 0 b + (if b then 1 else -1) else x k b
  refine ⟨fairBoolMeasure, ℱ, fun u ↦ u ^ 2 / 2, id, x, g,
    inferInstance, ?_, ?_, ?_, ?_, ?_, memLp_const (1 : ℝ), ?_, ?_, ?_, ?_, by simp [x, η]⟩
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [show (a + b - 1) * (a * u ^ 2 + b * v ^ 2) = 0 by rw [hab]; ring]
  · simpa using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))
  · intro u _; change (0 : ℝ) ^ 2 / 2 ≤ u ^ 2 / 2; nlinarith [sq_nonneg u]
  · intro k; exact match k with | 0 => stronglyMeasurable_const | _ + 1 => stronglyMeasurable_bool _
  · intro k b; cases k <;> simp [x, g, η, smul_eq_mul]
  · intro k
    refine (memLp_const (|g k true| + |g k false|)).of_le
      (stronglyMeasurable_bool (g k)).aestronglyMeasurable (Filter.Eventually.of_forall fun b ↦ ?_)
    simp only [Real.norm_eq_abs]
    cases b <;> linarith [abs_nonneg (g k true), abs_nonneg (g k false),
      le_abs_self (|g k true| + |g k false|)]
  · intro k; cases k with
    | zero =>
      change fairBoolMeasure[g 0 | ⊥] =ᵐ[fairBoolMeasure] fun b ↦ x 0 b
      rw [condExp_bot' (g 0)]; refine Filter.Eventually.of_forall fun b ↦ ?_
      rw [measureReal_def, fairBoolMeasure_univ_eq_one, ENNReal.toReal_one, inv_one, one_smul,
        integral_fairBoolMeasure]; simp [g, x]
    | succ k =>
      have : SigmaFinite (fairBoolMeasure.trim bot_le) := sigmaFinite_trim_bot_iff.mpr inferInstance
      have : SigmaFinite (fairBoolMeasure.trim (ℱ.le (k + 1))) :=
        sigmaFiniteTrim_mono (ℱ.le (k + 1)) bot_le
      rw [condExp_of_stronglyMeasurable (ℱ.le (k + 1))
        (stronglyMeasurable_bool _) Integrable.of_finite]
      exact Filter.Eventually.of_forall fun b ↦ by simp [g]
  · intro k; cases k <;> rw [integral_fairBoolMeasure] <;> simp [g, x]
  · rw [integral_fairBoolMeasure]; simp [x]

/-- Non-degenerate `B = 2` mini-batch variance reduction witness on `Bool × Bool`. -/
theorem exists_minibatch_variance_reduction_witness :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Bool × Bool → ℝ),
      IsProbabilityMeasure P ∧ (Pairwise fun i j ↦ IndepFun (X i) (X j) P) ∧
      (∀ i, MemLp (X i) 2 P) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, ∫ ω, ‖X i ω - 0‖ ^ 2 ∂P = 1) ∧
      ∫ ω, ‖(2 : ℝ)⁻¹ • (∑ i : Fin 2, X i ω) - 0‖ ^ 2 ∂P = 1 / 2 := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let P : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
  let rademacher : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → Bool × Bool → ℝ := fun i p ↦ if i = 0 then rademacher p.1 else rademacher p.2
  have hindep01 : IndepFun (X 0) (X 1) P := by
    have hfst_snd : IndepFun (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
      have h1 : (Prod.fst : Bool × Bool → Bool) ⁻¹' s = s ×ˢ Set.univ := by ext p; simp
      have h2 : (Prod.snd : Bool × Bool → Bool) ⁻¹' t = Set.univ ×ˢ t := by ext p; simp
      rw [h1, h2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, fairBoolMeasure_univ_eq_one, one_mul, mul_one]
    exact hfst_snd.comp (measurable_of_finite rademacher) (measurable_of_finite rademacher)
  have hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hindep01 | exact hindep01.symm
  have hX : ∀ i, MemLp (X i) 2 P := fun i ↦
    (memLp_const (1 : ℝ)).of_le (measurable_of_finite (X i)).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨a, b⟩ ↦ by
        fin_cases i <;> cases a <;> cases b <;> simp [X, rademacher])
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    fin_cases i <;>
      { rw [integral_prod _ Integrable.of_finite]; simp [X, integral_fairBoolMeasure, rademacher] }
  have hvar : ∀ i, ∫ ω, ‖X i ω - 0‖ ^ 2 ∂P = 1 := fun i ↦ by
    have hpt : (fun p : Bool × Bool ↦ ‖X i p - 0‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ⟨a, b⟩; fin_cases i <;> cases a <;> cases b <;> simp [X, rademacher]
    rw [hpt, integral_const]; simp
  refine ⟨P, X, inferInstance, hIndep, hX, hmean, hvar, ?_⟩
  simpa using minibatch_variance_eq_div_card (B := 2) (by decide) hIndep hX hmean
    (σ := 1) (fun i ↦ by simpa using hvar i)

end Witnesses
end Optimization.Stochastic.Core
