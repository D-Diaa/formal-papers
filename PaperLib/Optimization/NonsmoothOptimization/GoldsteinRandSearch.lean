/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.GoldsteinCalculus
public import PaperLib.Optimization.NonsmoothOptimization.RayDifferentiability

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Randomized Goldstein Minimum-Norm Search: Definitions and Invariants

Measure-theoretic formulation, perturbation radius maps, recursive single-epoch execution, Borel
measurability, measure-preserving prefix projections, and pointwise and almost-sure trajectory
invariants for randomized minimum-norm Goldstein subgradient search on finite-dimensional real
inner product spaces.

## Main definitions

- `PaperLib.Optimization.NonsmoothOptimization.minNormSegmentWeight`: convex-combination weight
  of the second endpoint in `NonsmoothOptimization.minNormSegment`.
- `PaperLib.Optimization.NonsmoothOptimization.RandSearchResult`: finite convex-combination
  certificate `(dir, evals, numPts, pts, weights, subgrads)`.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchStepMeasure` and
  `PaperLib.Optimization.NonsmoothOptimization.randSearchEpochMeasure`: single-step product
  measure `(uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)` and `t`-step epoch space
  `(uniformBallMeasure z δ).prod (Measure.pi fun _ : Fin t ↦ randSearchStepMeasure)`.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchRadius` and
  `PaperLib.Optimization.NonsmoothOptimization.randSearchDescentConst`: canonical perturbation
  radius `(1 / 2) * ‖ζ‖ * √(1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)` and descent factor `1 / 4`.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchEpochGo` and
  `PaperLib.Optimization.NonsmoothOptimization.randSearchEpoch`: general recursive search
  parametrized by perturbation radius map `radius : E → ℝ` and descent constant `c : ℝ` over `t`
  ray-update steps (`≤ t + 1` evaluations), with canonical specializations
  `randSearchEpochGoStd` and `randSearchEpochStd`.

## Main results

- `PaperLib.Optimization.NonsmoothOptimization.measurable_normalize` and
  `PaperLib.Optimization.NonsmoothOptimization.measurable_gradient`: Borel measurability of
  vector normalization and Fréchet gradients.
- `PaperLib.Optimization.NonsmoothOptimization.measurable_minNormSegmentWeight`,
  `PaperLib.Optimization.NonsmoothOptimization.measurable_minNormSegment`, and
  `PaperLib.Optimization.NonsmoothOptimization.measurable_randSearchEpochGo_dir`: Borel
  measurability of segment projections and recursive search directions.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchEpochGo_invariants_pointwise`:
  closed-ball containment, convex-combination certificates in `genGoldsteinSubdiff`, norm
  bounds, and evaluation-count bounds under `0 ≤ δ` and `Icc 0 1` ray parameters.
- `PaperLib.Optimization.NonsmoothOptimization.ae_randSearchEpochGo_eq_gradient` and
  `PaperLib.Optimization.NonsmoothOptimization.randSearchEpoch_invariants_ae`: almost-sure
  agreement with `gradient h` and almost-sure trajectory invariants under standard Lean axioms.

## References

- A. A. Goldstein, *Optimization of Lipschitz continuous functions*, Math. Program. 13 (1977),
  14–22, doi:10.1007/BF01584320.
- D. Davis, D. Drusvyatskiy, Y. T. Lee, S. Padmanabhan, and G. Ye, *A gradient sampling method
  with complexity guarantees for Lipschitz functions in high and low dimensions*, NeurIPS 2022.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open NonsmoothOptimization
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization.NonsmoothOptimization

/-! ### 1. Probability Measures, Certificate Structure, and Single-Epoch Search -/

section RandSearchDefs

variable {E : Type*}

/-- Convex-combination weight `α ∈ [0, 1]` of `v` in `NonsmoothOptimization.minNormSegment u v`,
equal to `0` when `v - u = 0` and `max 0 (min 1 (⟪u, -(v - u)⟫ / ‖v - u‖ ^ 2))` otherwise. -/
def minNormSegmentWeight [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) : ℝ := by
  classical
  let d := v - u
  exact if d = 0 then 0 else max 0 (min 1 (⟪u, -d⟫ / ‖d‖ ^ 2))

/-- Value of `minNormSegmentWeight u v` when `v - u = 0`. -/
theorem minNormSegmentWeight_eq_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : v - u = 0) :
    minNormSegmentWeight u v = 0 := by
  classical
  unfold minNormSegmentWeight
  exact ite_eq_left h

/-- Value of `minNormSegmentWeight u v` when `v - u ≠ 0`. -/
theorem minNormSegmentWeight_of_ne [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : v - u ≠ 0) :
    minNormSegmentWeight u v = max 0 (min 1 (⟪u, -(v - u)⟫ / ‖v - u‖ ^ 2)) := by
  classical
  unfold minNormSegmentWeight
  exact ite_eq_right h

/-- Nonnegativity of `minNormSegmentWeight u v`. -/
theorem minNormSegmentWeight_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    0 ≤ minNormSegmentWeight u v := by
  classical
  dsimp only [minNormSegmentWeight]
  split_ifs <;> [exact le_rfl; exact le_max_left _ _]

/-- Upper bound `minNormSegmentWeight u v ≤ 1`. -/
theorem minNormSegmentWeight_le_one [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    minNormSegmentWeight u v ≤ 1 := by
  classical
  dsimp only [minNormSegmentWeight]
  split_ifs <;> [exact zero_le_one; exact max_le zero_le_one (min_le_left _ _)]

/-- Affine-combination representation of `minNormSegment u v` in terms of
`minNormSegmentWeight u v`. -/
theorem minNormSegment_eq_weight [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    minNormSegment u v =
      (1 - minNormSegmentWeight u v) • u + minNormSegmentWeight u v • v := by
  rw [minNormSegment_eq_affine]
  classical
  by_cases hd : v - u = 0
  · have hv : v = u := sub_eq_zero.1 hd
    rw [minNormSegmentWeight_eq_zero hd, hv]
    module
  · rw [minNormSegmentWeight_of_ne hd]

/-- Output certificate of randomized minimum-norm Goldstein subgradient search: the returned
convex-combination direction `dir`, total subgradient oracle evaluations `evals`, and the finite
convex-combination witness `(numPts, pts, weights, subgrads)`. -/
structure RandSearchResult (E : Type*) where
  /-- Approximate minimal-norm element of the generalized Goldstein `δ`-subdifferential. -/
  dir : E
  /-- Total number of subgradient oracle evaluations performed. -/
  evals : ℕ
  /-- Number of sample points in the convex combination representing `dir`. -/
  numPts : ℕ
  /-- Sample points in `Metric.closedBall z δ`. -/
  pts : Fin numPts → E
  /-- Nonnegative convex combination weights summing to `1`. -/
  weights : Fin numPts → ℝ
  /-- Subgradient oracle vectors evaluated at `pts`. -/
  subgrads : Fin numPts → E

/-- Product measure `(uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)` for one ray step
of randomized Goldstein search. -/
def randSearchStepMeasure [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (E × ℝ) :=
  (uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1)

/-- Definitional unfolding of `randSearchStepMeasure`. -/
theorem randSearchStepMeasure_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (randSearchStepMeasure : Measure (E × ℝ)) =
      (uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1) := by
  unfold randSearchStepMeasure; rfl

/-- `randSearchStepMeasure` is a probability measure on finite-dimensional Borel inner product
spaces. -/
theorem isProbabilityMeasure_randSearchStepMeasure [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbabilityMeasure (randSearchStepMeasure (E := E)) := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Product probability space `E × (Fin t → E × ℝ)` for one epoch of randomized Goldstein search
with `t` ray-update steps (initial point `y₀ ~ uniformBallMeasure z δ` plus `t` independent
`(u_i, s_i)` pairs). -/
def randSearchEpochMeasure [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (z : E) (δ : ℝ) (t : ℕ) :
    Measure (E × (Fin t → E × ℝ)) :=
  (uniformBallMeasure z δ).prod
    (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ)))

/-- Definitional unfolding of `randSearchEpochMeasure`. -/
theorem randSearchEpochMeasure_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (z : E) (δ : ℝ) (t : ℕ) :
    randSearchEpochMeasure z δ t =
      (uniformBallMeasure z δ).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ))) := by
  unfold randSearchEpochMeasure; rfl

/-- `randSearchEpochMeasure z δ t` is a probability measure whenever `0 ≤ δ`. -/
theorem isProbabilityMeasure_randSearchEpochMeasure [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {z : E} {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    IsProbabilityMeasure (randSearchEpochMeasure z δ t) := by
  have := isProbabilityMeasure_uniformBallMeasure (c := z) hδ
  have := isProbabilityMeasure_randSearchStepMeasure (E := E)
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Canonical perturbation radius `r = (1 / 2) * ‖ζ‖ * √(1 - (1 - ‖ζ‖^2 / (128 M^2))^2)`
satisfying `0 < r < ‖ζ‖ * √(1 - (1 - ‖ζ‖^2 / (128 M^2))^2)` whenever `0 < ‖ζ‖ ≤ M`. -/
def randSearchRadius [NormedAddCommGroup E] (M : ℝ) (ζ : E) : ℝ :=
  (1 / 2 : ℝ) * ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)

/-- Definitional unfolding of `randSearchRadius`. -/
theorem randSearchRadius_def [NormedAddCommGroup E] (M : ℝ) (ζ : E) :
    randSearchRadius M ζ =
      (1 / 2 : ℝ) * ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) := by
  unfold randSearchRadius; rfl

private lemma sqrt_randSearch_pos [NormedAddCommGroup E] {M : ℝ} {ζ : E} (hM : 0 < M)
    (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M) :
    0 < Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) := by
  rw [Real.sqrt_pos]
  have hc_pos : 0 < ‖ζ‖ ^ 2 / (128 * M ^ 2) := by positivity
  have hc_lt1 : ‖ζ‖ ^ 2 / (128 * M ^ 2) < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  nlinarith [sq_nonneg (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2))]

/-- Whenever `M > 0` and `0 < ‖ζ‖ ≤ M`, `randSearchRadius M ζ` satisfies both strict bounds
`0 < randSearchRadius M ζ` and
`randSearchRadius M ζ < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)`. -/
theorem randSearchRadius_pos_and_lt [NormedAddCommGroup E] {M : ℝ} {ζ : E} (hM : 0 < M)
    (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M) :
    0 < randSearchRadius M ζ ∧
      randSearchRadius M ζ < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) := by
  have hs := sqrt_randSearch_pos hM hζ hζM
  have hp : 0 < ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) := mul_pos hζ hs
  rw [randSearchRadius_def, mul_assoc]
  exact ⟨mul_pos (by norm_num) hp, by linarith⟩

/-- Whenever `M > 0` and `0 < ‖ζ‖ ≤ M`, `0 < randSearchRadius M ζ < ‖ζ‖`. -/
theorem randSearchRadius_lt_norm [NormedAddCommGroup E] {M : ℝ} {ζ : E} (hM : 0 < M)
    (hζ : 0 < ‖ζ‖) (hζM : ‖ζ‖ ≤ M) :
    0 < randSearchRadius M ζ ∧ randSearchRadius M ζ < ‖ζ‖ := by
  obtain ⟨hr_pos, hr_lt⟩ := randSearchRadius_pos_and_lt hM hζ hζM
  have hc_lt : ‖ζ‖ ^ 2 / (128 * M ^ 2) < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have hsqrt_lt : Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) < 1 :=
    (Real.sqrt_lt' one_pos).2 (by simpa using sub_lt_self 1 (sq_pos_of_pos (sub_pos.2 hc_lt)))
  exact ⟨hr_pos, hr_lt.trans (by nlinarith)⟩

/-- Canonical sufficient-descent constant `c = 1 / 4` used in randomized Goldstein search. -/
def randSearchDescentConst : ℝ := 1 / 4

/-- Definitional unfolding of `randSearchDescentConst`. -/
theorem randSearchDescentConst_def : randSearchDescentConst = (1 / 4 : ℝ) := by
  unfold randSearchDescentConst; rfl

/-- Recursive execution of one epoch of randomized Goldstein search with general perturbation
radius map `radius : E → ℝ` and descent constant `c : ℝ` over `t` ray-update steps (`1` initial
oracle call at `y₀` plus up to `t` ray-step updates, so at most `t + 1` evaluations), returning
a `RandSearchResult E` carrying the convex-combination certificate
`(numPts, pts, weights, subgrads)`. -/
def randSearchEpochGo [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) :
    (t : ℕ) → E → (Fin t → E × ℝ) → RandSearchResult E
  | 0, y₀, _ =>
    let g₀ := Gh y₀
    { dir := g₀
      evals := 1
      numPts := 1
      pts := fun _ ↦ y₀
      weights := fun _ ↦ 1
      subgrads := fun _ ↦ g₀ }
  | t + 1, y₀, steps =>
    let prev := randSearchEpochGo h Gh radius z δ ε c t y₀ (Fin.init steps)
    let st := steps (Fin.last t)
    if ‖prev.dir‖ ≤ ε then prev
    else if c * δ * ‖prev.dir‖ ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir)) then prev
    else
      let r := radius prev.dir
      let diru := NormedSpace.normalize (prev.dir + r • st.1)
      let s := raySample z diru δ st.2
      let g := Gh s
      let α := minNormSegmentWeight prev.dir g
      { dir := minNormSegment prev.dir g
        evals := prev.evals + 1
        numPts := prev.numPts + 1
        pts := Fin.snoc prev.pts s
        weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
        subgrads := Fin.snoc prev.subgrads g }

/-- Base-case unfolding of `randSearchEpochGo` at `t = 0`. -/
@[simp]
theorem randSearchEpochGo_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) (y₀ : E)
    (steps : Fin 0 → E × ℝ) :
    randSearchEpochGo h Gh radius z δ ε c 0 y₀ steps =
      let g₀ := Gh y₀
      { dir := g₀
        evals := 1
        numPts := 1
        pts := fun _ ↦ y₀
        weights := fun _ ↦ 1
        subgrads := fun _ ↦ g₀ } := by
  unfold randSearchEpochGo; rfl

/-- Step unfolding of `randSearchEpochGo` at `t + 1`. -/
theorem randSearchEpochGo_succ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) (t : ℕ) (y₀ : E)
    (steps : Fin (t + 1) → E × ℝ) :
    randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps =
      let prev := randSearchEpochGo h Gh radius z δ ε c t y₀ (Fin.init steps)
      let st := steps (Fin.last t)
      if ‖prev.dir‖ ≤ ε then prev
      else if c * δ * ‖prev.dir‖ ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir)) then prev
      else
        let r := radius prev.dir
        let diru := NormedSpace.normalize (prev.dir + r • st.1)
        let s := raySample z diru δ st.2
        let g := Gh s
        let α := minNormSegmentWeight prev.dir g
        { dir := minNormSegment prev.dir g
          evals := prev.evals + 1
          numPts := prev.numPts + 1
          pts := Fin.snoc prev.pts s
          weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
          subgrads := Fin.snoc prev.subgrads g } := by
  rw [randSearchEpochGo]

/-- Single epoch of randomized Goldstein search with `t` ray-update steps on sample
`ω : E × (Fin t → E × ℝ)`: evaluates `y₀ = ω.1` and up to `t` ray steps (`≤ t + 1` total
oracle evaluations), consuming all `t` coordinates of `ω.2`. -/
def randSearchEpoch [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) (t : ℕ)
    (ω : E × (Fin t → E × ℝ)) : RandSearchResult E :=
  randSearchEpochGo h Gh radius z δ ε c t ω.1 ω.2

/-- Definitional unfolding of `randSearchEpoch`. -/
theorem randSearchEpoch_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) (t : ℕ)
    (ω : E × (Fin t → E × ℝ)) :
    randSearchEpoch h Gh radius z δ ε c t ω =
      randSearchEpochGo h Gh radius z δ ε c t ω.1 ω.2 := by
  unfold randSearchEpoch; rfl

/-- Unfolding of `randSearchEpoch` at `t = 0`. -/
theorem randSearchEpoch_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ)
    (ω : E × (Fin 0 → E × ℝ)) :
    randSearchEpoch h Gh radius z δ ε c 0 ω =
      randSearchEpochGo h Gh radius z δ ε c 0 ω.1 ω.2 := by
  rw [randSearchEpoch_def]

/-- Unfolding of `randSearchEpoch` at `t + 1`. -/
theorem randSearchEpoch_succ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (radius : E → ℝ) (z : E) (δ ε c : ℝ) (t : ℕ)
    (ω : E × (Fin (t + 1) → E × ℝ)) :
    randSearchEpoch h Gh radius z δ ε c (t + 1) ω =
      randSearchEpochGo h Gh radius z δ ε c (t + 1) ω.1 ω.2 := by
  rw [randSearchEpoch_def]

/-- Canonical recursive randomized Goldstein search specialized to `randSearchRadius M` and
descent constant `c = 1 / 4`. -/
def randSearchEpochGoStd [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (t : ℕ)
    (y₀ : E) (steps : Fin t → E × ℝ) : RandSearchResult E :=
  randSearchEpochGo h Gh (randSearchRadius M) z δ ε randSearchDescentConst t y₀ steps

/-- Definitional unfolding of `randSearchEpochGoStd`. -/
theorem randSearchEpochGoStd_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (t : ℕ)
    (y₀ : E) (steps : Fin t → E × ℝ) :
    randSearchEpochGoStd h Gh z δ ε M t y₀ steps =
      randSearchEpochGo h Gh (randSearchRadius M) z δ ε (1 / 4) t y₀ steps := by
  unfold randSearchEpochGoStd randSearchDescentConst; rfl

/-- Canonical single-epoch randomized Goldstein search specialized to `randSearchRadius M` and
descent constant `c = 1 / 4` over `t` ray-update steps (`evals ≤ t + 1`). -/
def randSearchEpochStd [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (t : ℕ)
    (ω : E × (Fin t → E × ℝ)) : RandSearchResult E :=
  randSearchEpoch h Gh (randSearchRadius M) z δ ε randSearchDescentConst t ω

/-- Definitional unfolding of `randSearchEpochStd`. -/
theorem randSearchEpochStd_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (t : ℕ)
    (ω : E × (Fin t → E × ℝ)) :
    randSearchEpochStd h Gh z δ ε M t ω =
      randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) t ω := by
  unfold randSearchEpochStd randSearchDescentConst; rfl

end RandSearchDefs

/-! ### 2. Measurability and Pointwise Invariants -/

section RandSearchAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Measurability of vector normalization `NormedSpace.normalize : E → E` on a Borel real
normed space. -/
theorem measurable_normalize [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (NormedSpace.normalize : E → E) :=
  measurable_id.norm.inv.smul measurable_id

/-- Measurability of the Fréchet gradient `gradient f` for any function `f : E → 𝕜` on a
complete Borel inner product space. -/
theorem measurable_gradient {𝕜 : Type*} {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    (f : F → 𝕜) :
    Measurable (gradient f) :=
  (InnerProductSpace.toDual 𝕜 F).symm.continuous.measurable.comp (measurable_fderiv 𝕜 f)

omit [InnerProductSpace ℝ E] in
/-- Continuity of `randSearchRadius M`. -/
theorem continuous_randSearchRadius (M : ℝ) : Continuous (randSearchRadius M : E → ℝ) := by
  have hfun : (randSearchRadius M : E → ℝ) =
      fun ζ : E ↦ (1 / 2 : ℝ) * ‖ζ‖ * Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2) := by
    ext ζ; exact randSearchRadius_def M ζ
  rw [hfun]
  have h1 : Continuous (fun ζ : E ↦ (1 / 2 : ℝ) * ‖ζ‖) := continuous_const.mul continuous_norm
  have h2 : Continuous (fun ζ : E ↦
      Real.sqrt (1 - (1 - ‖ζ‖ ^ 2 / (128 * M ^ 2)) ^ 2)) :=
    ((continuous_const.sub (((continuous_const.sub
      ((continuous_norm.pow 2).div_const _)).pow 2))).sqrt)
  exact h1.mul h2

omit [InnerProductSpace ℝ E] in
/-- Measurability of `randSearchRadius M`. -/
theorem measurable_randSearchRadius [MeasurableSpace E] [BorelSpace E] (M : ℝ) :
    Measurable (randSearchRadius M : E → ℝ) :=
  (continuous_randSearchRadius M).measurable

/-- Measurability of the segment weight `(u, v) ↦ minNormSegmentWeight u v`. -/
theorem measurable_minNormSegmentWeight [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ minNormSegmentWeight p.1 p.2) := by
  classical
  have hdef : (fun p : E × E ↦ minNormSegmentWeight p.1 p.2) =
      fun p : E × E ↦
        if p.2 - p.1 = 0 then (0 : ℝ)
        else max 0 (min 1 (⟪p.1, -(p.2 - p.1)⟫ / ‖p.2 - p.1‖ ^ 2)) := by
    ext ⟨u, v⟩
    by_cases hd : v - u = 0
    · simp only [hd, ↓reduceIte]; exact minNormSegmentWeight_eq_zero hd
    · simp only [hd, ↓reduceIte]; exact minNormSegmentWeight_of_ne hd
  rw [hdef]
  have hd_meas : Measurable (fun p : E × E ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
  have hα_meas : Measurable (fun p : E × E ↦
      max (0 : ℝ) (min 1 (⟪p.1, -(p.2 - p.1)⟫ / ‖p.2 - p.1‖ ^ 2))) :=
    measurable_const.max (measurable_const.min
      ((Measurable.inner measurable_fst hd_meas.neg).div (hd_meas.norm.pow_const 2)))
  exact Measurable.ite (measurableSet_eq_fun hd_meas measurable_const) measurable_const hα_meas

/-- Measurability of the minimum-norm segment projection `(u, v) ↦ minNormSegment u v`. -/
theorem measurable_minNormSegment [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] :
    Measurable (fun p : E × E ↦ minNormSegment p.1 p.2) := by
  have hdef : (fun p : E × E ↦ minNormSegment p.1 p.2) =
      fun p : E × E ↦
        (1 - minNormSegmentWeight p.1 p.2) • p.1 + minNormSegmentWeight p.1 p.2 • p.2 := by
    ext ⟨u, v⟩; exact minNormSegment_eq_weight u v
  rw [hdef]
  exact ((measurable_const.sub measurable_minNormSegmentWeight).smul measurable_fst).add
    (measurable_minNormSegmentWeight.smul measurable_snd)

/-- Measurability of the output direction `(randSearchEpochGo h Gh radius z δ ε c t p.1 p.2).dir`
when `h` is continuous, `Gh` is measurable, and `radius` is measurable. -/
theorem measurable_randSearchEpochGo_dir [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {h : E → ℝ} (hh_cont : Continuous h) {Gh : E → E} (hGh : Measurable Gh)
    {radius : E → ℝ} (hradius : Measurable radius) (z : E) (δ ε c : ℝ) :
    ∀ t : ℕ, Measurable (fun p : E × (Fin t → E × ℝ) ↦
      (randSearchEpochGo h Gh radius z δ ε c t p.1 p.2).dir)
  | 0 => by
    have hfun : (fun p : E × (Fin 0 → E × ℝ) ↦
        (randSearchEpochGo h Gh radius z δ ε c 0 p.1 p.2).dir) = fun p ↦ Gh p.1 := by
      ext p; simp [randSearchEpochGo_zero]
    rw [hfun]
    exact hGh.comp measurable_fst
  | t + 1 => by
    have hprev_raw : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦
        (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir) := by
      have hinit : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦ (p.1, Fin.init p.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      exact (measurable_randSearchEpochGo_dir hh_cont hGh hradius z δ ε c t).comp hinit
    have hst : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦ p.2 (Fin.last t)) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    have hnorm_le : MeasurableSet {p : E × (Fin (t + 1) → E × ℝ) |
        ‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖ ≤ ε} :=
      measurableSet_le hprev_raw.norm measurable_const
    have hdrop_expr : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦
        h z - h (z - δ • ((‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖)⁻¹ •
          (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir))) := by
      refine measurable_const.sub (hh_cont.measurable.comp (measurable_const.sub
        (measurable_const.smul ((hprev_raw.norm.inv).smul hprev_raw))))
    have hdrop_le : MeasurableSet {p : E × (Fin (t + 1) → E × ℝ) |
        c * δ * ‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖ ≤
          h z - h (z - δ •
            ((‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖)⁻¹ •
              (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir))} :=
      measurableSet_le (measurable_const.mul hprev_raw.norm) hdrop_expr
    have hs_meas : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦
        raySample z (NormedSpace.normalize
          ((randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir +
            radius (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir •
              (p.2 (Fin.last t)).1)) δ (p.2 (Fin.last t)).2) := by
      have hdiru : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦
          NormedSpace.normalize
            ((randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir +
              radius (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir •
                (p.2 (Fin.last t)).1)) :=
        measurable_normalize.comp (hprev_raw.add
          ((hradius.comp hprev_raw).smul (measurable_fst.comp hst)))
      simp_rw [raySample_apply]
      exact measurable_const.sub
        (((measurable_snd.comp hst).mul measurable_const).smul hdiru)
    have hupd : Measurable (fun p : E × (Fin (t + 1) → E × ℝ) ↦
        minNormSegment (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir
          (Gh (raySample z (NormedSpace.normalize
            ((randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir +
              radius (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir •
                (p.2 (Fin.last t)).1)) δ (p.2 (Fin.last t)).2))) :=
      measurable_minNormSegment.comp (hprev_raw.prodMk (hGh.comp hs_meas))
    have hfun : (fun p : E × (Fin (t + 1) → E × ℝ) ↦
        (randSearchEpochGo h Gh radius z δ ε c (t + 1) p.1 p.2).dir) =
        fun p ↦
          if ‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖ ≤ ε then
            (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir
          else if c * δ * ‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖ ≤
              h z - h (z - δ •
                ((‖(randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir‖)⁻¹ •
                  (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir)) then
            (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir
          else
            minNormSegment (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir
              (Gh (raySample z (NormedSpace.normalize
                ((randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir +
                  radius (randSearchEpochGo h Gh radius z δ ε c t p.1 (Fin.init p.2)).dir •
                    (p.2 (Fin.last t)).1)) δ (p.2 (Fin.last t)).2)) := by
      ext p; rw [randSearchEpochGo_succ]; dsimp only; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite hnorm_le hprev_raw (Measurable.ite hdrop_le hprev_raw hupd)

/-- Measurability of the stopping condition
`‖f a‖ ≤ ε ∨ c * δ * ‖f a‖ ≤ h z - h (z - δ • ((‖f a‖)⁻¹ • f a))` when `h` is continuous and `f`
is measurable. -/
theorem measurableSet_randSearchStopped [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {h : E → ℝ} (hh_cont : Continuous h) (z : E) (δ ε c : ℝ) {α : Type*}
    [MeasurableSpace α] {f : α → E} (hf : Measurable f) :
    MeasurableSet {a : α | ‖f a‖ ≤ ε ∨ c * δ * ‖f a‖ ≤ h z - h (z - δ • ((‖f a‖)⁻¹ • f a))} := by
  have h1 : MeasurableSet {a : α | ‖f a‖ ≤ ε} := measurableSet_le hf.norm measurable_const
  have h2 : MeasurableSet {a : α |
      c * δ * ‖f a‖ ≤ h z - h (z - δ • ((‖f a‖)⁻¹ • f a))} := by
    refine measurableSet_le (measurable_const.mul hf.norm) ?_
    exact measurable_const.sub (hh_cont.measurable.comp (measurable_const.sub
      (measurable_const.smul (hf.norm.inv.smul hf))))
  exact h1.union h2

/-- Pointwise invariants along every step of `randSearchEpochGo` given closed-ball containment
of `y₀` (`0 ≤ δ`) and `Icc 0 1` ray parameters. -/
theorem randSearchEpochGo_invariants_pointwise
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E} (radius : E → ℝ)
    {z : E} {δ ε c M : ℝ} (hδ : 0 ≤ δ)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) :
    ∀ (t : ℕ) (y₀ : E) (steps : Fin t → E × ℝ),
      y₀ ∈ closedBall z δ →
      (∀ i : Fin t, (steps i).2 ∈ Icc (0 : ℝ) 1) →
      let res := randSearchEpochGo h Gh radius z δ ε c t y₀ steps
      (∀ i, res.pts i ∈ closedBall z δ) ∧
        (∀ i, 0 ≤ res.weights i) ∧
        (∑ i, res.weights i = 1) ∧
        (∀ i, res.subgrads i = Gh (res.pts i)) ∧
        (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
        res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        ‖res.dir‖ ≤ M ∧
        res.evals ≤ t + 1
  | 0, y₀, _steps, hy₀, _ => by
    rw [randSearchEpochGo_zero]
    have hpts : ∀ i : Fin 1, (fun _ : Fin 1 ↦ y₀) i ∈ closedBall z δ := fun _ ↦ hy₀
    have hw0 : ∀ i : Fin 1, (0 : ℝ) ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
    have hw1 : ∑ i : Fin 1, (fun _ : Fin 1 ↦ (1 : ℝ)) i = 1 := by simp
    have hsum : ∑ i : Fin 1, (1 : ℝ) • Gh y₀ = Gh y₀ := by simp
    refine ⟨hpts, hw0, hw1, fun _ ↦ rfl, hsum,
      mem_genGoldsteinSubdiff_of_mem hy₀ (hGh_mem y₀ hy₀), hGh_bd y₀ hy₀, le_rfl⟩
  | t + 1, y₀, steps, hy₀, hsteps => by
    have ih := randSearchEpochGo_invariants_pointwise (subdiff := subdiff) (radius := radius)
      (ε := ε) (c := c) hδ hGh_mem hGh_bd t y₀ (Fin.init steps) hy₀ (fun i ↦ hsteps i.castSucc)
    dsimp only
    set prev := randSearchEpochGo h Gh radius z δ ε c t y₀ (Fin.init steps)
    by_cases hstop1 : ‖prev.dir‖ ≤ ε
    · have heq : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = prev := by
        rw [randSearchEpochGo_succ]; dsimp only; exact ite_eq_left hstop1
      rw [heq]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
        ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.trans (Nat.le_succ _)⟩
    · by_cases hstop2 : c * δ * ‖prev.dir‖ ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
      · have heq : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = prev := by
          rw [randSearchEpochGo_succ]; dsimp only
          rw [ite_eq_right hstop1, ite_eq_left hstop2]
        rw [heq]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
          ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.trans (Nat.le_succ _)⟩
      · set st := steps (Fin.last t)
        set r := radius prev.dir
        set diru := NormedSpace.normalize (prev.dir + r • st.1)
        set s := raySample z diru δ st.2
        set g := Gh s
        set α := minNormSegmentWeight prev.dir g
        let next : RandSearchResult E :=
          { dir := minNormSegment prev.dir g
            evals := prev.evals + 1
            numPts := prev.numPts + 1
            pts := Fin.snoc prev.pts s
            weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
            subgrads := Fin.snoc prev.subgrads g }
        have heq : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = next := by
          rw [randSearchEpochGo_succ]; dsimp only
          rw [ite_eq_right hstop1, ite_eq_right hstop2]
        have hst2 : st.2 ∈ Icc (0 : ℝ) 1 := hsteps (Fin.last t)
        have hdiru_norm : ‖diru‖ ≤ 1 := by
          by_cases hzero : prev.dir + r • st.1 = 0 <;>
            simp [diru, NormedSpace.norm_normalize, hzero]
        have hs_mem : s ∈ closedBall z δ :=
          raySample_mem_closedBall hst2.1 hst2.2 hδ hdiru_norm
        have hα0 : 0 ≤ α := minNormSegmentWeight_nonneg prev.dir g
        have hα1 : α ≤ 1 := minNormSegmentWeight_le_one prev.dir g
        have hpts' : ∀ i : Fin next.numPts, next.pts i ∈ closedBall z δ :=
          Fin.lastCases (by dsimp only [next]; simp [hs_mem])
            (fun i ↦ by dsimp only [next]; simp [ih.1 i])
        have hw0' : ∀ i : Fin next.numPts, 0 ≤ next.weights i :=
          Fin.lastCases (by dsimp only [next]; simp [hα0])
            (fun j ↦ by dsimp only [next]; simp [mul_nonneg (sub_nonneg.2 hα1) (ih.2.1 j)])
        have hw1' : ∑ i : Fin next.numPts, next.weights i = 1 := by
          dsimp only [next]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, ih.2.2.1]
          ring
        have hsub' : ∀ i : Fin next.numPts, next.subgrads i = Gh (next.pts i) :=
          Fin.lastCases (by simp [next, g]) (fun i ↦ by simp [next, ih.2.2.2.1 i])
        have hmin_eq : minNormSegment prev.dir g = (1 - α) • prev.dir + α • g :=
          minNormSegment_eq_weight prev.dir g
        have hsum' : ∑ i : Fin next.numPts, next.weights i • Gh (next.pts i) = next.dir := by
          dsimp only [next]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_smul, ← Finset.smul_sum, ih.2.2.2.2.1]
          exact hmin_eq.symm
        have hmem' : next.dir ∈ genGoldsteinSubdiff subdiff h δ z := by
          rw [← hsum']
          exact sum_smul_mem_genGoldsteinSubdiff Finset.univ (fun i _ ↦ hw0' i) hw1'
            (fun i _ ↦ hpts' i) (fun i _ ↦ hGh_mem _ (hpts' i))
        have hnorm' : ‖next.dir‖ ≤ M :=
          (norm_minNormSegment_le (left_mem_segment ℝ prev.dir g)).trans ih.2.2.2.2.2.2.1
        have hevals' : next.evals ≤ t + 1 + 1 :=
          Nat.add_le_add_right ih.2.2.2.2.2.2.2 1
        rw [heq]
        exact ⟨hpts', hw0', hw1', hsub', hsum', hmem', hnorm', hevals'⟩

end RandSearchAnalysis

/-! ### 3. Measure-Preserving Projections and Almost-Sure Gradient Equivalence -/

section RandSearchMeasureAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Splitting the `(t + 1)`-step epoch measure into the `t`-step epoch measure paired with the
final step measure `(u_t, s_t)`. -/
theorem randSearchEpoch_measure_preimage_init {z : E} {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    MeasurePreserving (fun p : E × (Fin (t + 1) → E × ℝ) ↦ ((p.1, Fin.init p.2), p.2 (Fin.last t)))
      (randSearchEpochMeasure z δ (t + 1))
      ((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))) := by
  have hprob_ball := isProbabilityMeasure_uniformBallMeasure (c := z) hδ
  have hprob_step := isProbabilityMeasure_randSearchStepMeasure (E := E)
  have hprob_epoch := isProbabilityMeasure_randSearchEpochMeasure (z := z) hδ t
  let e1 : (E × (Fin (t + 1) → E × ℝ)) ≃ᵐ (E × ((E × ℝ) × (Fin t → E × ℝ))) :=
    (MeasurableEquiv.refl E).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ E × ℝ) (Fin.last t))
  let e2 : (E × ((E × ℝ) × (Fin t → E × ℝ))) ≃ᵐ ((E × (E × ℝ)) × (Fin t → E × ℝ)) :=
    MeasurableEquiv.prodAssoc.symm
  let e3 : ((E × (E × ℝ)) × (Fin t → E × ℝ)) ≃ᵐ (((E × ℝ) × E) × (Fin t → E × ℝ)) :=
    (MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl (Fin t → E × ℝ))
  let e4 : (((E × ℝ) × E) × (Fin t → E × ℝ)) ≃ᵐ ((E × ℝ) × (E × (Fin t → E × ℝ))) :=
    MeasurableEquiv.prodAssoc
  let e5 : ((E × ℝ) × (E × (Fin t → E × ℝ))) ≃ᵐ ((E × (Fin t → E × ℝ)) × (E × ℝ)) :=
    MeasurableEquiv.prodComm
  have mp1 : MeasurePreserving e1 (randSearchEpochMeasure z δ (t + 1))
      ((uniformBallMeasure z δ).prod ((randSearchStepMeasure (E := E)).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ))))) := by
    rw [randSearchEpochMeasure_def]
    exact (MeasurePreserving.id _).prod (measurePreserving_piFinSuccAbove
      (fun _ : Fin (t + 1) ↦ (randSearchStepMeasure : Measure (E × ℝ))) (Fin.last t))
  have mp2 : MeasurePreserving e2
      ((uniformBallMeasure z δ).prod ((randSearchStepMeasure (E := E)).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ)))))
      (((uniformBallMeasure z δ).prod (randSearchStepMeasure (E := E))).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ)))) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have mp3 : MeasurePreserving e3
      (((uniformBallMeasure z δ).prod (randSearchStepMeasure (E := E))).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ))))
      (((randSearchStepMeasure (E := E)).prod (uniformBallMeasure z δ)).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ)))) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id _)
  have mp4 : MeasurePreserving e4
      (((randSearchStepMeasure (E := E)).prod (uniformBallMeasure z δ)).prod
        (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure : Measure (E × ℝ))))
      ((randSearchStepMeasure (E := E)).prod (randSearchEpochMeasure z δ t)) := by
    rw [randSearchEpochMeasure_def]
    exact measurePreserving_prodAssoc _ _ _
  have mp5 : MeasurePreserving e5
      ((randSearchStepMeasure (E := E)).prod (randSearchEpochMeasure z δ t))
      ((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))) :=
    Measure.measurePreserving_swap
  have hcomp := mp5.comp (mp4.comp (mp3.comp (mp2.comp mp1)))
  have hfun : ((e5 : _ → _) ∘ (e4 : _ → _) ∘ (e3 : _ → _) ∘ (e2 : _ → _) ∘ (e1 : _ → _)) =
      fun p : E × (Fin (t + 1) → E × ℝ) ↦ ((p.1, Fin.init p.2), p.2 (Fin.last t)) := by
    ext p
    · rfl
    · change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ E × ℝ)
        (Fin.last t) p.2).2 _).1 = (Fin.init p.2 _).1
      simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
    · change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ E × ℝ)
        (Fin.last t) p.2).2 _).2 = (Fin.init p.2 _).2
      simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
    · rfl
    · rfl
  rwa [← hfun]

/-- Prefix projection `(ω.1, Fin.init ω.2)` preserves `randSearchEpochMeasure` from `t + 1` to
`t`. -/
theorem randSearchEpoch_measure_preimage_prefix {z : E} {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    MeasurePreserving (fun ω : E × (Fin (t + 1) → E × ℝ) ↦ (ω.1, fun i : Fin t ↦ ω.2 i.castSucc))
      (randSearchEpochMeasure z δ (t + 1)) (randSearchEpochMeasure z δ t) := by
  have := isProbabilityMeasure_randSearchEpochMeasure (z := z) hδ t
  have := isProbabilityMeasure_randSearchStepMeasure (E := E)
  exact measurePreserving_fst.comp (randSearchEpoch_measure_preimage_init hδ t)

/-- Almost surely under `randSearchEpochMeasure z δ t` (`0 ≤ δ`), `ω.1 ∈ closedBall z δ` and
every ray parameter lies in `Icc 0 1`. -/
theorem ae_closedBall_and_steps_randSearchEpochMeasure (z : E) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    ∀ᵐ p : E × (Fin t → E × ℝ) ∂randSearchEpochMeasure z δ t,
      p.1 ∈ closedBall z δ ∧ ∀ i : Fin t, (p.2 i).2 ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_uniformBallMeasure (c := z) hδ
  have := isProbabilityMeasure_randSearchStepMeasure (E := E)
  rw [randSearchEpochMeasure_def]
  have h1 : ∀ᵐ p : E × (Fin t → E × ℝ) ∂((uniformBallMeasure z δ).prod
      (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E)))),
      p.1 ∈ closedBall z δ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_closedBall_uniformBallMeasure z δ)
  have h2_pi : ∀ᵐ f : Fin t → E × ℝ
      ∂(Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E))),
      ∀ i : Fin t, (f i).2 ∈ Icc (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun i : Fin t ↦ ?_
    have hstep : ∀ᵐ s : E × ℝ ∂randSearchStepMeasure (E := E), s.2 ∈ Icc (0 : ℝ) 1 := by
      rw [randSearchStepMeasure_def]
      exact Measure.quasiMeasurePreserving_snd.ae
        (ae_mem_Ioc_uniformMeasure.mono fun _ hs ↦ ⟨hs.1.le, hs.2⟩)
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin t ↦ (randSearchStepMeasure (E := E))) i).ae hstep
  have h2 : ∀ᵐ p : E × (Fin t → E × ℝ) ∂((uniformBallMeasure z δ).prod
      (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E)))),
      ∀ i : Fin t, (p.2 i).2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h2_pi
  exact h1.and h2

/-- Almost surely under `randSearchEpochMeasure z δ t` (`δ > 0`), `ω.1 ∈ ball z δ` and every
ray parameter lies in `Ioc 0 1`. -/
theorem ae_ball_and_steps_randSearchEpochMeasure (z : E) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    ∀ᵐ p : E × (Fin t → E × ℝ) ∂randSearchEpochMeasure z δ t,
      p.1 ∈ ball z δ ∧ ∀ i : Fin t, (p.2 i).2 ∈ Ioc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_uniformBallMeasure (c := z) hδ.le
  have := isProbabilityMeasure_randSearchStepMeasure (E := E)
  rw [randSearchEpochMeasure_def]
  have h1 : ∀ᵐ p : E × (Fin t → E × ℝ) ∂((uniformBallMeasure z δ).prod
      (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E)))), p.1 ∈ ball z δ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_ball_uniformBallMeasure hδ)
  have h2_pi : ∀ᵐ f : Fin t → E × ℝ
      ∂(Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E))),
      ∀ i : Fin t, (f i).2 ∈ Ioc (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun i : Fin t ↦ ?_
    have hstep : ∀ᵐ s : E × ℝ ∂randSearchStepMeasure (E := E), s.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [randSearchStepMeasure_def]
      exact Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioc_uniformMeasure
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin t ↦ (randSearchStepMeasure (E := E))) i).ae hstep
  have h2 : ∀ᵐ p : E × (Fin t → E × ℝ) ∂((uniformBallMeasure z δ).prod
      (Measure.pi fun _ : Fin t ↦ (randSearchStepMeasure (E := E)))),
      ∀ i : Fin t, (p.2 i).2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h2_pi
  exact h1.and h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the canonical finite-dimensional Lipschitz extension of `h` from
`closedBall z δ`. -/
theorem continuousOn_extend_closedBall {h : E → ℝ} {z : E} {δ M : ℝ} (hM : 0 ≤ M)
    (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ)) :
    Continuous (LipschitzOnWith.extend_finite_dimension hlip).choose :=
  (LipschitzOnWith.extend_finite_dimension hlip).choose_spec.1.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Agreement of `randSearchEpochGo` when `h` and `h'` agree on `closedBall z δ` and all
trajectory points remain in `closedBall z δ`. -/
theorem randSearchEpochGo_eq_extend
    {h h' : E → ℝ} (Gh : E → E) (radius : E → ℝ) {z : E} {δ ε c : ℝ} (hδ : 0 ≤ δ)
    (heq : EqOn h h' (closedBall z δ)) :
    ∀ (t : ℕ) (y₀ : E) (steps : Fin t → E × ℝ),
      (∀ i, (randSearchEpochGo h Gh radius z δ ε c t y₀ steps).pts i ∈ closedBall z δ) →
      randSearchEpochGo h Gh radius z δ ε c t y₀ steps =
        randSearchEpochGo h' Gh radius z δ ε c t y₀ steps
  | 0, _, _, _ => rfl
  | t + 1, y₀, steps, hpts => by
    set prev0 := randSearchEpochGo h Gh radius z δ ε c t y₀ (Fin.init steps)
    have hpts_prev : ∀ i, prev0.pts i ∈ closedBall z δ := by
      by_cases hc1 : ‖prev0.dir‖ ≤ ε
      · have heq1 : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = prev0 := by
          rw [randSearchEpochGo_succ]; dsimp only; exact ite_eq_left hc1
        rwa [heq1] at hpts
      · by_cases hc2 : c * δ * ‖prev0.dir‖ ≤ h z - h (z - δ • ((‖prev0.dir‖)⁻¹ • prev0.dir))
        · have heq1 : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = prev0 := by
            rw [randSearchEpochGo_succ]; dsimp only; rw [ite_eq_right hc1, ite_eq_left hc2]
          rwa [heq1] at hpts
        · set s0 := raySample z (NormedSpace.normalize
            (prev0.dir + radius prev0.dir • (steps (Fin.last t)).1)) δ
              (steps (Fin.last t)).2
          set g0 := Gh s0
          let α0 : ℝ := minNormSegmentWeight prev0.dir g0
          let next0 : RandSearchResult E :=
            { dir := minNormSegment prev0.dir g0
              evals := prev0.evals + 1
              numPts := prev0.numPts + 1
              pts := Fin.snoc prev0.pts s0
              weights := Fin.snoc (fun i ↦ (1 - α0) * prev0.weights i) α0
              subgrads := Fin.snoc prev0.subgrads g0 }
          have heq1 : randSearchEpochGo h Gh radius z δ ε c (t + 1) y₀ steps = next0 := by
            rw [randSearchEpochGo_succ]; dsimp only; rw [ite_eq_right hc1, ite_eq_right hc2]
          rw [heq1] at hpts
          intro i
          simpa only [next0, Fin.snoc_castSucc] using hpts i.castSucc
    have ih_eq := randSearchEpochGo_eq_extend Gh radius hδ heq t y₀ (Fin.init steps) hpts_prev
    rw [randSearchEpochGo_succ, randSearchEpochGo_succ]; dsimp only; rw [ih_eq]
    set prev := randSearchEpochGo h' Gh radius z δ ε c t y₀ (Fin.init steps)
    have hhz : h z = h' z := heq (mem_closedBall_self hδ)
    have hhstep : ∀ v : E, v ≠ 0 → h (z - δ • ((‖v‖)⁻¹ • v)) = h' (z - δ • ((‖v‖)⁻¹ • v)) := by
      intro v hv
      apply heq
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg hδ, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_pos_iff.2 hv).ne', mul_one]
    have hdrop_eq : (c * δ * ‖prev.dir‖ ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))) ↔
        (c * δ * ‖prev.dir‖ ≤ h' z - h' (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))) := by
      by_cases hp0 : prev.dir = 0
      · simp [hp0, hhz]
      · rw [hhz, hhstep prev.dir hp0]
    simp_rw [hdrop_eq]

/-- Almost surely under `randSearchEpochMeasure z δ t`, `randSearchEpochGo h Gh radius` agrees with
`randSearchEpochGo h (gradient h) radius`, visits only open-ball differentiability points of `h`,
and maintains `‖res.dir‖ ≤ M`, for any measurable radius map satisfying `0 < radius ζ < ‖ζ‖` on
`0 < ‖ζ‖ ≤ M` and any descent constant `c : ℝ`. -/
theorem ae_randSearchEpochGo_eq_gradient [Nontrivial E]
    {h : E → ℝ} {Gh : E → E} (radius : E → ℝ) {z : E} {δ ε c M : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hlip : LipschitzOnWith ⟨M, hM⟩ h (closedBall z δ))
    (hradius_meas : Measurable radius)
    (hradius_bd : ∀ ζ : E, 0 < ‖ζ‖ → ‖ζ‖ ≤ M → 0 < radius ζ ∧ radius ζ < ‖ζ‖)
    (hGrad : ∀ᵐ w : E ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w) :
    ∀ t : ℕ, ∀ᵐ p : E × (Fin t → E × ℝ) ∂randSearchEpochMeasure z δ t,
      randSearchEpochGo h Gh radius z δ ε c t p.1 p.2 =
        randSearchEpochGo h (gradient h) radius z δ ε c t p.1 p.2 ∧
      (∀ i, (randSearchEpochGo h (gradient h) radius z δ ε c t p.1 p.2).pts i ∈ ball z δ ∧
        HasGradientAt h
          ((gradient h) ((randSearchEpochGo h (gradient h) radius z δ ε c t p.1 p.2).pts i))
          ((randSearchEpochGo h (gradient h) radius z δ ε c t p.1 p.2).pts i)) ∧
      ‖(randSearchEpochGo h (gradient h) radius z δ ε c t p.1 p.2).dir‖ ≤ M := by
  have hgrad_null : volume {w ∈ ball z δ | ¬ DifferentiableAt ℝ h w} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hGrad] with w hw ⟨hwb, hnd⟩
    exact hnd (hw hwb).differentiableAt
  have hgrad_diff : volume {w ∈ ball z δ | Gh w ≠ gradient h w} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hGrad] with w hw ⟨hwb, hne⟩
    exact hne (hw hwb).gradient.symm
  let bad : Set E := {w ∈ ball z δ | ¬ DifferentiableAt ℝ h w ∨ Gh w ≠ gradient h w}
  have hbad_null : volume bad = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (measure_union_null hgrad_null hgrad_diff)
    rcases hw.2 with hnd | hne
    · exact Or.inl ⟨hw.1, hnd⟩
    · exact Or.inr ⟨hw.1, hne⟩
  obtain ⟨bad', hbad_sub, hbad'_meas, hbad'_null⟩ := exists_measurable_superset_of_null hbad_null
  let hExt := (LipschitzOnWith.extend_finite_dimension hlip).choose
  have hhExt_cont : Continuous hExt := continuousOn_extend_closedBall hM hlip
  have hhExt_eq : EqOn h hExt (closedBall z δ) :=
    (LipschitzOnWith.extend_finite_dimension hlip).choose_spec.2
  have hgrad_meas : Measurable (gradient h) := measurable_gradient h
  intro t
  induction t with
  | zero =>
    have hy₀_not : ∀ᵐ y₀ : E ∂uniformBallMeasure z δ, y₀ ∈ ball z δ ∧ y₀ ∉ bad' := by
      have hae_not : ∀ᵐ y₀ : E ∂uniformBallMeasure z δ, y₀ ∉ bad' :=
        (uniformBallMeasure_absolutelyContinuous hδ.ne').ae_le
          (measure_eq_zero_iff_ae_notMem.1 hbad'_null)
      exact (ae_mem_ball_uniformBallMeasure hδ).and hae_not
    have := isProbabilityMeasure_uniformBallMeasure (c := z) hδ.le
    have := isProbabilityMeasure_randSearchStepMeasure (E := E)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hy₀_not] with p hp
    have hp1 : p.1 ∈ ball z δ := hp.1
    have hnbad : p.1 ∉ bad := fun hb ↦ hp.2 (hbad_sub hb)
    have hdiff : DifferentiableAt ℝ h p.1 := not_not.1 fun hnd ↦ hnbad ⟨hp1, Or.inl hnd⟩
    have hEq : Gh p.1 = gradient h p.1 := not_not.1 fun hne ↦ hnbad ⟨hp1, Or.inr hne⟩
    have hGrad_p1 : HasGradientAt h (gradient h p.1) p.1 := hdiff.hasGradientAt
    have hbd : ‖gradient h p.1‖ ≤ M := norm_gradient_le_of_lipschitzOnWith hM
      (mem_nhds_iff.2 ⟨ball z δ, ball_subset_closedBall, isOpen_ball, hp1⟩) hlip hGrad_p1
    have hdir_eq : randSearchEpochGo h Gh radius z δ ε c 0 p.1 p.2 =
        randSearchEpochGo h (gradient h) radius z δ ε c 0 p.1 p.2 := by
      rw [randSearchEpochGo_zero, randSearchEpochGo_zero, hEq]
    refine ⟨hdir_eq, fun _ ↦ ⟨hp1, hGrad_p1⟩, hbd⟩
  | succ t ih =>
    have := isProbabilityMeasure_uniformBallMeasure (c := z) hδ.le
    have := isProbabilityMeasure_randSearchStepMeasure (E := E)
    have mp := randSearchEpoch_measure_preimage_init (E := E) (z := z) hδ.le t
    have hae_prev := mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae ih)
    have hae_dom := ae_ball_and_steps_randSearchEpochMeasure (E := E) z hδ (t + 1)
    have hstep_ae_notbad : ∀ᵐ p : E × (Fin (t + 1) → E × ℝ) ∂randSearchEpochMeasure z δ (t + 1),
        let prev := randSearchEpochGo hExt (gradient h) radius z δ ε c t p.1 (Fin.init p.2)
        let st := p.2 (Fin.last t)
        0 < ‖prev.dir‖ → ‖prev.dir‖ ≤ M →
        raySample z (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2 ∉ bad' := by
      have hprev_meas : Measurable (fun p1 : E × (Fin t → E × ℝ) ↦
          (randSearchEpochGo hExt (gradient h) radius z δ ε c t p1.1 p1.2).dir) :=
        measurable_randSearchEpochGo_dir hhExt_cont hgrad_meas hradius_meas z δ ε c t
      have hae_cond : ∀ᵐ q : (E × (Fin t → E × ℝ)) × (E × ℝ)
          ∂((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))),
          let prev := randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2
          let st := q.2
          0 < ‖prev.dir‖ → ‖prev.dir‖ ≤ M →
          raySample z (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2 ∉
            bad' := by
        rw [Measure.ae_prod_iff_ae_ae ?_]
        · refine Eventually.of_forall fun p1 ↦ ?_
          dsimp only
          by_cases hpos :
              0 < ‖(randSearchEpochGo hExt (gradient h) radius z δ ε c t p1.1 p1.2).dir‖
          · by_cases hbd :
                ‖(randSearchEpochGo hExt (gradient h) radius z δ ε c t p1.1 p1.2).dir‖ ≤ M
            · set pv := (randSearchEpochGo hExt (gradient h) radius z δ ε c t p1.1 p1.2).dir
              obtain ⟨hr_pos, hrζ⟩ := hradius_bd pv hpos hbd
              have hstep_ae := ae_raySample_normalize_prod_not_mem_of_volume_null hr_pos hδ hrζ z
                hbad'_null
              filter_upwards [hstep_ae] with st hst _ _
              exact hst
            · exact Eventually.of_forall fun _ _ hbad ↦ (hbd hbad).elim
          · exact Eventually.of_forall fun _ hbad _ ↦ (hpos hbad).elim
        · have hp_meas : Measurable (fun q : (E × (Fin t → E × ℝ)) × (E × ℝ) ↦
                (randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir) :=
              hprev_meas.comp measurable_fst
          have hs_meas : Measurable (fun q : (E × (Fin t → E × ℝ)) × (E × ℝ) ↦
              raySample z (NormedSpace.normalize
                ((randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir +
                  radius
                    (randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir •
                    q.2.1)) δ q.2.2) := by
            simp_rw [raySample_apply]
            exact measurable_const.sub (((measurable_snd.comp measurable_snd).mul
              measurable_const).smul (measurable_normalize.comp
                (hp_meas.add ((hradius_meas.comp hp_meas).smul
                  (measurable_fst.comp measurable_snd)))))
          have hS_meas : MeasurableSet {q : (E × (Fin t → E × ℝ)) × (E × ℝ) |
              0 < ‖(randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir‖ ∧
                ‖(randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir‖ ≤ M ∧
                raySample z (NormedSpace.normalize
                  ((randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir +
                    radius
                      (randSearchEpochGo hExt (gradient h) radius z δ ε c t q.1.1 q.1.2).dir •
                      q.2.1)) δ q.2.2 ∈ bad'} :=
            (measurableSet_lt measurable_const hp_meas.norm).inter
              ((measurableSet_le hp_meas.norm measurable_const).inter
                (hs_meas hbad'_meas))
          convert hS_meas.compl using 1
          ext q; simp only [mem_compl_iff, Set.mem_ofPred_eq]; tauto
      exact mp.quasiMeasurePreserving.ae hae_cond
    have hstep_ae_lt1 : ∀ᵐ p : E × (Fin (t + 1) → E × ℝ) ∂randSearchEpochMeasure z δ (t + 1),
        (p.2 (Fin.last t)).2 < 1 := by
      have hstep_lt1 : ∀ᵐ st : E × ℝ ∂randSearchStepMeasure (E := E), st.2 < 1 := by
        rw [randSearchStepMeasure_def]
        have hle : uniformMeasure (0 : ℝ) 1 ≤ volume := by
          rw [uniformMeasure_eq_smul]
          simpa using (Measure.restrict_le_self : volume.restrict (Set.Ioc (0 : ℝ) 1) ≤ volume)
        have hne1 : ∀ᵐ s : ℝ ∂uniformMeasure (0 : ℝ) 1, s ≠ 1 := by
          rw [ae_iff, ← nonpos_iff_eq_zero]
          simpa using (hle {1}).trans_eq Real.volume_singleton
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioc_uniformMeasure.and hne1)]
          with st ⟨hst, hne⟩
        exact lt_of_le_of_ne hst.2 hne
      exact mp.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae hstep_lt1)
    filter_upwards [hae_prev, hae_dom, hstep_ae_notbad, hstep_ae_lt1] with
      p ⟨hprev_eq, hprev_pts, hprev_bd⟩ ⟨_hp1_ball, hsteps_ioc⟩ hnotbad hst_lt1
    have hprev_eq_ext :
        randSearchEpochGo h (gradient h) radius z δ ε c t p.1 (Fin.init p.2) =
          randSearchEpochGo hExt (gradient h) radius z δ ε c t p.1 (Fin.init p.2) :=
      randSearchEpochGo_eq_extend (gradient h) radius hδ.le hhExt_eq t p.1 (Fin.init p.2)
        (fun i ↦ ball_subset_closedBall (hprev_pts i).1)
    set prev := randSearchEpochGo h (gradient h) radius z δ ε c t p.1 (Fin.init p.2)
    by_cases hstop1 : ‖prev.dir‖ ≤ ε
    · have heqL : randSearchEpochGo h Gh radius z δ ε c (t + 1) p.1 p.2 = prev := by
        rw [randSearchEpochGo_succ]; dsimp only; rw [hprev_eq]; exact ite_eq_left hstop1
      have heqR : randSearchEpochGo h (gradient h) radius z δ ε c (t + 1) p.1 p.2 = prev := by
        rw [randSearchEpochGo_succ]; dsimp only; exact ite_eq_left hstop1
      rw [heqL, heqR]
      exact ⟨rfl, hprev_pts, hprev_bd⟩
    · by_cases hstop2 : c * δ * ‖prev.dir‖ ≤ h z - h (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
      · have heqL : randSearchEpochGo h Gh radius z δ ε c (t + 1) p.1 p.2 = prev := by
          rw [randSearchEpochGo_succ]; dsimp only; rw [hprev_eq]
          rw [ite_eq_right hstop1, ite_eq_left hstop2]
        have heqR : randSearchEpochGo h (gradient h) radius z δ ε c (t + 1) p.1 p.2 = prev := by
          rw [randSearchEpochGo_succ]; dsimp only
          rw [ite_eq_right hstop1, ite_eq_left hstop2]
        rw [heqL, heqR]
        exact ⟨rfl, hprev_pts, hprev_bd⟩
      · set st := p.2 (Fin.last t)
        have hpos_prev : 0 < ‖prev.dir‖ := by
          by_contra hle
          have h0 : ‖prev.dir‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
          have hnorm0 : prev.dir = 0 := norm_eq_zero.1 h0
          simp [hnorm0, sub_self] at hstop2
        have hs_mem_ball : raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2 ∈
            ball z δ := by
          refine raySample_mem_ball (hsteps_ioc (Fin.last t)).1.le hst_lt1 hδ ?_
          by_cases hz0 : prev.dir + radius prev.dir • st.1 = 0 <;>
            simp [NormedSpace.norm_normalize, hz0]
        have hs_nbad : raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2 ∉
            bad := by
          intro hb
          apply hnotbad
          · rwa [← hprev_eq_ext]
          · rwa [← hprev_eq_ext]
          · exact hprev_eq_ext ▸ hbad_sub hb
        have hs_diff : DifferentiableAt ℝ h (raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2) :=
          not_not.1 fun hnd ↦ hs_nbad ⟨hs_mem_ball, Or.inl hnd⟩
        have hs_Eq : Gh (raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2) =
            gradient h (raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2) :=
          not_not.1 fun hne ↦ hs_nbad ⟨hs_mem_ball, Or.inr hne⟩
        have hs_Grad : HasGradientAt h (gradient h (raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2))
            (raySample z
            (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2) :=
          hs_diff.hasGradientAt
        set pt := raySample z
          (NormedSpace.normalize (prev.dir + radius prev.dir • st.1)) δ st.2
        set g := gradient h pt
        set α := minNormSegmentWeight prev.dir g
        let next : RandSearchResult E :=
          { dir := minNormSegment prev.dir g
            evals := prev.evals + 1
            numPts := prev.numPts + 1
            pts := Fin.snoc prev.pts pt
            weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
            subgrads := Fin.snoc prev.subgrads g }
        have heqL : randSearchEpochGo h Gh radius z δ ε c (t + 1) p.1 p.2 = next := by
          rw [randSearchEpochGo_succ]; dsimp only
          rw [hprev_eq, hs_Eq, ite_eq_right hstop1, ite_eq_right hstop2]
        have heqR : randSearchEpochGo h (gradient h) radius z δ ε c (t + 1) p.1 p.2 = next := by
          rw [randSearchEpochGo_succ]; dsimp only
          rw [ite_eq_right hstop1, ite_eq_right hstop2]
        have hpts_next : ∀ i : Fin next.numPts,
            next.pts i ∈ ball z δ ∧ HasGradientAt h (gradient h (next.pts i)) (next.pts i) :=
          Fin.lastCases
            (by dsimp only [next]; simp only [Fin.snoc_last]; exact ⟨hs_mem_ball, hs_Grad⟩)
            (fun i ↦ by dsimp only [next]; simp only [Fin.snoc_castSucc]; exact hprev_pts i)
        rw [heqL, heqR]
        exact ⟨rfl, hpts_next,
          (norm_minNormSegment_le (left_mem_segment ℝ prev.dir g)).trans hprev_bd⟩

/-- Specialization of `ae_randSearchEpochGo_eq_gradient` to `randSearchRadius M` and descent
constant `c = 1 / 4` (`randSearchEpochGoStd`). -/
theorem ae_randSearchEpochGoStd_eq_gradient [Nontrivial E]
    {h : E → ℝ} {Gh : E → E} {z : E} {δ ε M : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hGrad : ∀ᵐ w : E ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w) :
    ∀ t : ℕ, ∀ᵐ p : E × (Fin t → E × ℝ) ∂randSearchEpochMeasure z δ t,
      randSearchEpochGoStd h Gh z δ ε M t p.1 p.2 =
        randSearchEpochGoStd h (gradient h) z δ ε M t p.1 p.2 ∧
      (∀ i, (randSearchEpochGoStd h (gradient h) z δ ε M t p.1 p.2).pts i ∈ ball z δ ∧
        HasGradientAt h
          ((gradient h) ((randSearchEpochGoStd h (gradient h) z δ ε M t p.1 p.2).pts i))
          ((randSearchEpochGoStd h (gradient h) z δ ε M t p.1 p.2).pts i)) ∧
      ‖(randSearchEpochGoStd h (gradient h) z δ ε M t p.1 p.2).dir‖ ≤ M := by
  simp_rw [randSearchEpochGoStd_def]
  exact ae_randSearchEpochGo_eq_gradient (randSearchRadius M) hδ hM.le hlip
    (measurable_randSearchRadius M) (fun _ hζ hζM ↦ randSearchRadius_lt_norm hM hζ hζM) hGrad

/-- Almost surely under `randSearchEpochMeasure z δ t` (for any `0 ≤ δ` and `t : ℕ`), a single
epoch `randSearchEpoch h Gh radius z δ ε c t ω` satisfies `evals ≤ t + 1`, closed-ball containment
of all sample points, convex-combination weights summing to `1`, exact convex combination `dir`,
`‖res.dir‖ ≤ M`, and membership in `genGoldsteinSubdiff subdiff h δ z`. -/
theorem randSearchEpoch_invariants_ae
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E} (radius : E → ℝ)
    {z : E} {δ ε c M : ℝ} (hδ : 0 ≤ δ)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) (t : ℕ) :
    ∀ᵐ ω ∂randSearchEpochMeasure z δ t,
      let res := randSearchEpoch h Gh radius z δ ε c t ω
      res.evals ≤ t + 1 ∧
        res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        (∀ i, res.pts i ∈ closedBall z δ) ∧
        (∀ i, 0 ≤ res.weights i) ∧
        (∑ i, res.weights i = 1) ∧
        (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
        ‖res.dir‖ ≤ M := by
  filter_upwards [ae_closedBall_and_steps_randSearchEpochMeasure (E := E) z hδ t] with ω hdom
  have hinv := randSearchEpochGo_invariants_pointwise (subdiff := subdiff) radius
    (ε := ε) (c := c) hδ hGh_mem hGh_bd t ω.1 ω.2 hdom.1 hdom.2
  dsimp only at hinv
  rw [randSearchEpoch_def]
  exact ⟨hinv.2.2.2.2.2.2.2, hinv.2.2.2.2.2.1, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1⟩

/-- Specialization of `randSearchEpoch_invariants_ae` to `randSearchRadius M` and `c = 1 / 4`
(`randSearchEpochStd`). -/
theorem randSearchEpochStd_invariants_ae
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M : ℝ} (hδ : 0 ≤ δ)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) (t : ℕ) :
    ∀ᵐ ω ∂randSearchEpochMeasure z δ t,
      let res := randSearchEpochStd h Gh z δ ε M t ω
      res.evals ≤ t + 1 ∧
        res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        (∀ i, res.pts i ∈ closedBall z δ) ∧
        (∀ i, 0 ≤ res.weights i) ∧
        (∑ i, res.weights i = 1) ∧
        (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
        ‖res.dir‖ ≤ M := by
  simp_rw [randSearchEpochStd_def]
  exact randSearchEpoch_invariants_ae (randSearchRadius M) hδ hGh_mem hGh_bd t

end RandSearchMeasureAnalysis

end PaperLib.Optimization.NonsmoothOptimization
