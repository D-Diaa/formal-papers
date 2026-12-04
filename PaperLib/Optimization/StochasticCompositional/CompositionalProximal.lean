/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.StochasticCompositional.ProblemRegularity
public import PaperLib.Optimization.StochasticCompositional.StepRecurrence
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic

/-!
# Accelerated Constrained Stochastic Compositional Proximal Gradient (ACSCPG) Iteration

Stochastic iteration definition, block σ-algebra measurability, independence and martingale
orthogonality, and pathwise / expected squared iterate displacement bounds for
`Optimization.CompositionalProblem`:

1. **ACSCPG iteration state and updates**:
   - `Optimization.AcscpgState`, `Optimization.acscpgStep`, `Optimization.acscpgStateSeq`,
     `Optimization.acscpgX`, `Optimization.acscpgW`, `Optimization.acscpgY`,
     `Optimization.acscpgZ`, `Optimization.acscpgErgodic`, initial values (`acscpgX_one`,
     `acscpgW_one`, `acscpgY_one`, `acscpgZ_one`), step relations (`acscpgStateSeq_succ`,
     `acscpgX_succ`, `acscpgW_succ`, `acscpgY_succ`, `acscpgZ_succ`, `acscpgX_eq_convex_comb`),
     and feasibility preservation (`acscpgX_mem`, `acscpgErgodic_mem`).
2. **Block σ-algebra measurability and martingale orthogonality**:
   - `Optimization.measurable_acscpgStateSeq_blockSigma`,
     `Optimization.measurable_acscpg_components`, `Optimization.indepFun_acscpgX_xi`,
     `Optimization.indepFun_acscpgStep_next_xi`, `Optimization.integral_indepFun_real_eq`,
     `Optimization.integral_indepFun_inner_sub_eq_zero`.
3. **Successive iterate displacement bounds**:
   - `Optimization.acscpg_step_norm_le` (`‖x_{t+1} - x_t‖ ≤ C_lin * (α_t + δ_t)`) and
     `Optimization.acscpg_step_norm_sq_le`
     (`𝔼[‖x_{t+1} - x_t‖ ^ 2] ≤ C_step * (α_t ^ 2 + δ_t ^ 2)`).

## Main declarations

- `Optimization.AcscpgState`, `Optimization.acscpgStep`, `Optimization.acscpgStateSeq`,
  `Optimization.acscpgX`, `Optimization.acscpgW`, `Optimization.acscpgY`, `Optimization.acscpgZ`,
  `Optimization.acscpgErgodic`, `Optimization.acscpgX_one`, `Optimization.acscpgW_one`,
  `Optimization.acscpgY_one`, `Optimization.acscpgZ_one`, `Optimization.acscpgStateSeq_succ`,
  `Optimization.acscpgX_succ`, `Optimization.acscpgW_succ`, `Optimization.acscpgY_succ`,
  `Optimization.acscpgZ_succ`, `Optimization.acscpgX_eq_convex_comb`, `Optimization.acscpgX_mem`,
  `Optimization.acscpgErgodic_mem`.
- `Optimization.measurable_acscpgStateSeq_blockSigma`, `Optimization.measurable_acscpg_components`,
  `Optimization.indepFun_acscpgX_xi`, `Optimization.indepFun_acscpgStep_next_xi`,
  `Optimization.integral_indepFun_real_eq`, `Optimization.integral_indepFun_inner_sub_eq_zero`.
- `Optimization.acscpg_step_norm_le`, `Optimization.acscpg_step_norm_sq_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Optimization

/-! ### ACSCPG state, iteration, and feasibility -/

section Iteration

/-- Product state `(x, w, y, z)` of the ACSCPG iteration. -/
abbrev AcscpgState (n m d : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)

/-- Single stochastic update of Algorithm ACSCPG given current and next noise realizations
`s₁, s₂ : Ξ` and current state `(x, w, y, z)`. -/
noncomputable def acscpgStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ) (s₁ s₂ : Ξ)
    (st : AcscpgState n m d) : AcscpgState n m d :=
  let x := st.1
  let y := st.2.2.1
  let z := st.2.2.2
  let gx := (fderiv ℝ (fun u ↦ prob.g u s₁) x).adjoint (euclidGrad prob.f y)
  let hx := (fderiv ℝ (fun u ↦ prob.h u s₁) x).adjoint
    (euclidGrad (huberCompositePenalty prob) z)
  let x' := euclidProx prob.R prob.X (α t) (x - α t • gx - δ t • hx)
  let w' := (1 - 1 / β t) • x + (1 / β t) • x'
  let y' := (1 - β t) • y + β t • prob.g w' s₂
  let z' := (1 - β t) • z + β t • prob.h w' s₂
  (x', w', y', z')

/-- Sample-path state trajectory `t ↦ (x_t ω, w_t ω, y_t ω, z_t ω)` initialized at `(x₁, x₁, 0, 0)`
for `t ≤ 1`. -/
noncomputable def acscpgStateSeq {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) : ℕ → Ω → AcscpgState n m d
  | 0, _ => (x₁, x₁, 0, 0)
  | 1, _ => (x₁, x₁, 0, 0)
  | t + 2, ω =>
      acscpgStep prob α β δ (t + 1) (ξ (t + 1) ω) (ξ (t + 2) ω)
        (acscpgStateSeq prob α β δ ξ x₁ (t + 1) ω)

/-- Primary iterate `x_t ω`. -/
noncomputable def acscpgX {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (acscpgStateSeq prob α β δ ξ x₁ t ω).1

/-- Extrapolated iterate `w_t ω`. -/
noncomputable def acscpgW {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (acscpgStateSeq prob α β δ ξ x₁ t ω).2.1

/-- Inner objective expectation tracker `y_t ω`. -/
noncomputable def acscpgY {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  (acscpgStateSeq prob α β δ ξ x₁ t ω).2.2.1

/-- Inner constraint expectation tracker `z_t ω`. -/
noncomputable def acscpgZ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (acscpgStateSeq prob α β δ ξ x₁ t ω).2.2.2

/-- Ergodic tail average `(1 / #(Icc (T / 2) T)) • ∑ t ∈ Icc (T / 2) T, x_{t+1} ω`. -/
noncomputable def acscpgErgodic {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (T : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (((Finset.Icc (T / 2) T).card : ℝ)⁻¹) •
    ∑ t ∈ Finset.Icc (T / 2) T, acscpgX prob α β δ ξ x₁ (t + 1) ω

/-- Initial primary iterate `acscpgX ... 1 ω = x₁`. -/
@[simp]
theorem acscpgX_one {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    acscpgX prob α β δ ξ x₁ 1 ω = x₁ := rfl

/-- Initial extrapolated iterate `acscpgW ... 1 ω = x₁`. -/
@[simp]
theorem acscpgW_one {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    acscpgW prob α β δ ξ x₁ 1 ω = x₁ := rfl

/-- Initial inner objective tracker `acscpgY ... 1 ω = 0`. -/
@[simp]
theorem acscpgY_one {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    acscpgY prob α β δ ξ x₁ 1 ω = 0 := rfl

/-- Initial inner constraint tracker `acscpgZ ... 1 ω = 0`. -/
@[simp]
theorem acscpgZ_one {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    acscpgZ prob α β δ ξ x₁ 1 ω = 0 := rfl

/-- Step relation for `acscpgStateSeq` at every `t ≥ 1`. -/
theorem acscpgStateSeq_succ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgStateSeq prob α β δ ξ x₁ (t + 1) ω =
      acscpgStep prob α β δ t (ξ t ω) (ξ (t + 1) ω)
        (acscpgStateSeq prob α β δ ξ x₁ t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Primary proximal gradient step identity for `t ≥ 1`. -/
theorem acscpgX_succ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgX prob α β δ ξ x₁ (t + 1) ω =
      euclidProx prob.R prob.X (α t)
        (acscpgX prob α β δ ξ x₁ t ω -
          α t • ((fderiv ℝ (fun u ↦ prob.g u (ξ t ω)) (acscpgX prob α β δ ξ x₁ t ω)).adjoint
            (euclidGrad prob.f (acscpgY prob α β δ ξ x₁ t ω))) -
          δ t • ((fderiv ℝ (fun u ↦ prob.h u (ξ t ω)) (acscpgX prob α β δ ξ x₁ t ω)).adjoint
            (euclidGrad (huberCompositePenalty prob) (acscpgZ prob α β δ ξ x₁ t ω)))) := by
  simp [acscpgX, acscpgY, acscpgZ, acscpgStateSeq_succ prob α β δ ξ x₁ ht ω, acscpgStep]

/-- Extrapolated iterate step identity `w_{t+1} = (1 - 1 / β_t) • x_t + (1 / β_t) • x_{t+1}` for
`t ≥ 1`. -/
theorem acscpgW_succ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgW prob α β δ ξ x₁ (t + 1) ω =
      (1 - 1 / β t) • acscpgX prob α β δ ξ x₁ t ω +
        (1 / β t) • acscpgX prob α β δ ξ x₁ (t + 1) ω := by
  simp [acscpgW, acscpgX, acscpgStateSeq_succ prob α β δ ξ x₁ ht ω, acscpgStep]

/-- Tracking update `y_{t+1} = (1 - β_t) • y_t + β_t • g(w_{t+1}, ξ_{t+1})` for `t ≥ 1`. -/
theorem acscpgY_succ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgY prob α β δ ξ x₁ (t + 1) ω =
      (1 - β t) • acscpgY prob α β δ ξ x₁ t ω +
        β t • prob.g (acscpgW prob α β δ ξ x₁ (t + 1) ω) (ξ (t + 1) ω) := by
  simp [acscpgY, acscpgW, acscpgStateSeq_succ prob α β δ ξ x₁ ht ω, acscpgStep]

/-- Tracking update `z_{t+1} = (1 - β_t) • z_t + β_t • h(w_{t+1}, ξ_{t+1})` for `t ≥ 1`. -/
theorem acscpgZ_succ {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgZ prob α β δ ξ x₁ (t + 1) ω =
      (1 - β t) • acscpgZ prob α β δ ξ x₁ t ω +
        β t • prob.h (acscpgW prob α β δ ξ x₁ (t + 1) ω) (ξ (t + 1) ω) := by
  simp [acscpgZ, acscpgW, acscpgStateSeq_succ prob α β δ ξ x₁ ht ω, acscpgStep]

/-- Convex combination relation `x_{t+1} = (1 - β_t) • x_t + β_t • w_{t+1}` and offset
`w_{t+1} - x_{t+1} = (1 / β_t - 1) • (x_{t+1} - x_t)` when `β_t ≠ 0` and `t ≥ 1`. -/
theorem acscpgX_eq_convex_comb {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) (hβ : β t ≠ 0) (ω : Ω) :
    acscpgX prob α β δ ξ x₁ (t + 1) ω =
      (1 - β t) • acscpgX prob α β δ ξ x₁ t ω + β t • acscpgW prob α β δ ξ x₁ (t + 1) ω ∧
    acscpgW prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ (t + 1) ω =
      (1 / β t - 1) • (acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω) :=
  extrapolate_convex_comb hβ _ _ _ (acscpgW_succ prob α β δ ξ x₁ ht ω)

private lemma continuousOn_R {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : ContinuousOn prob.R prob.X :=
  (prob.hR_convex.continuousOn isOpen_univ).mono (Set.subset_univ _)

/-- Domain feasibility `acscpgX prob α β δ ξ x₁ t ω ∈ prob.X` for all `t ≥ 1`. -/
theorem acscpgX_mem {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hα : ∀ t, 1 ≤ t → 0 < α t) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    acscpgX prob α β δ ξ x₁ t ω ∈ prob.X := by
  induction t, ht using Nat.le_induction with
  | base => simpa using hx₁
  | succ k hk _ih =>
    rw [acscpgX_succ prob α β δ ξ x₁ hk ω]
    exact euclidProx_mem prob.hX_ne prob.hX_compact.isClosed prob.hX_convex
      (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex) (continuousOn_R prob)
      (hα k hk) _

/-- Feasibility of the ergodic average `acscpgErgodic prob α β δ ξ x₁ T ω ∈ prob.X` for `T ≥ 2`. -/
theorem acscpgErgodic_mem {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hα : ∀ t, 1 ≤ t → 0 < α t) {T : ℕ} (_hT : 2 ≤ T) (ω : Ω) :
    acscpgErgodic prob α β δ ξ x₁ T ω ∈ prob.X := by
  rw [acscpgErgodic, Finset.smul_sum]
  have hne : (Finset.Icc (T / 2) T).Nonempty := Finset.nonempty_Icc.2 (Nat.div_le_self T 2)
  have hcard_pos : (0 : ℝ) < ((Finset.Icc (T / 2) T).card : ℝ) :=
    Nat.cast_pos.2 hne.card_pos
  refine prob.hX_convex.sum_mem (fun _ _ ↦ inv_nonneg.2 hcard_pos.le) ?_ fun t _ ↦
    acscpgX_mem prob α β δ ξ hx₁ hα (Nat.le_add_left 1 t) ω
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard_pos.ne'

end Iteration

/-! ### Measurability, independence, and martingale orthogonality -/

section MeasurabilityAndMartingale

private lemma continuous_euclidGrad_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖euclidGrad φ u - euclidGrad φ v‖ ≤ L * ‖u - v‖) :
    Continuous (euclidGrad φ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip u v).continuous

private lemma continuous_euclidGrad_f {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) : Continuous (euclidGrad prob.f) :=
  continuous_euclidGrad_of_lipschitz prob.hL_f fun y₁ y₂ ↦ by
    rw [euclidGrad_def, euclidGrad_def, ← map_sub,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.norm_map]
    exact prob.hf_grad_lip y₁ y₂

private lemma continuous_euclidGrad_huber {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) :
    Continuous (euclidGrad (huberCompositePenalty prob)) :=
  continuous_euclidGrad_of_lipschitz
    (add_nonneg (sq_nonneg _) (mul_nonneg prob.hL_q (mul_nonneg (Real.sqrt_nonneg _)
      prob.hcHuber_nonneg)))
    (norm_sub_euclidGrad_huberCompositePenalty_le prob)

private noncomputable def acscpgXStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α δ : ℕ → ℝ) (t : ℕ) (s₁ : Ξ)
    (st : AcscpgState n m d) : EuclideanSpace ℝ (Fin n) :=
  euclidProx prob.R prob.X (α t)
    (st.1 -
      α t • ((fderiv ℝ (fun u ↦ prob.g u s₁) st.1).adjoint (euclidGrad prob.f st.2.2.1)) -
      δ t • ((fderiv ℝ (fun u ↦ prob.h u s₁) st.1).adjoint
        (euclidGrad (huberCompositePenalty prob) st.2.2.2)))

private lemma acscpgXStep_def {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α δ : ℕ → ℝ) (t : ℕ) (s₁ : Ξ)
    (st : AcscpgState n m d) :
    acscpgXStep prob α δ t s₁ st =
      euclidProx prob.R prob.X (α t)
        (st.1 -
          α t • ((fderiv ℝ (fun u ↦ prob.g u s₁) st.1).adjoint (euclidGrad prob.f st.2.2.1)) -
          δ t • ((fderiv ℝ (fun u ↦ prob.h u s₁) st.1).adjoint
            (euclidGrad (huberCompositePenalty prob) st.2.2.2))) :=
  rfl

private noncomputable def acscpgWStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ) (s₁ : Ξ)
    (st : AcscpgState n m d) : EuclideanSpace ℝ (Fin n) :=
  (1 - 1 / β t) • st.1 + (1 / β t) • acscpgXStep prob α δ t s₁ st

private noncomputable def acscpgYStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ) (s₁ s₂ : Ξ)
    (st : AcscpgState n m d) : EuclideanSpace ℝ (Fin m) :=
  (1 - β t) • st.2.2.1 + β t • prob.g (acscpgWStep prob α β δ t s₁ st) s₂

private noncomputable def acscpgZStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ) (s₁ s₂ : Ξ)
    (st : AcscpgState n m d) : EuclideanSpace ℝ (Fin d) :=
  (1 - β t) • st.2.2.2 + β t • prob.h (acscpgWStep prob α β δ t s₁ st) s₂

private lemma acscpgStep_eq_steps {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (t : ℕ) (s₁ s₂ : Ξ)
    (st : AcscpgState n m d) :
    acscpgStep prob α β δ t s₁ s₂ st =
      (acscpgXStep prob α δ t s₁ st, acscpgWStep prob α β δ t s₁ st,
        acscpgYStep prob α β δ t s₁ s₂ st, acscpgZStep prob α β δ t s₁ s₂ st) :=
  rfl

private lemma measurable_acscpgX_step {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : Ξ × AcscpgState n m d ↦ acscpgXStep prob α δ t q.1 q.2) := by
  simp_rw [acscpgXStep_def]
  have hprox_cont : Continuous (euclidProx prob.R prob.X (α t)) :=
    continuous_euclidProx prob.hX_ne prob.hX_compact.isClosed prob.hX_convex
      (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex) (continuousOn_R prob) hαt
  have hfg_unc : Measurable (Function.uncurry fun x s ↦ fderiv ℝ (fun u ↦ prob.g u s) x) :=
    measurable_uncurry_fderiv_innerMap prob.hg_meas prob.hg_diff prob.hg_grad_lip
  have hfh_unc : Measurable (Function.uncurry fun x s ↦ fderiv ℝ (fun u ↦ prob.h u s) x) :=
    measurable_uncurry_fderiv_innerMap prob.hh_meas prob.hh_diff prob.hh_grad_lip
  have hs1 : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.1) := measurable_fst
  have hx : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hz : Measurable (fun q : Ξ × AcscpgState n m d ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hadj_g : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.g u q.1) q.2.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp (hfg_unc.comp (hx.prodMk hs1))
  have hadj_h : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.h u q.1) q.2.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp (hfh_unc.comp (hx.prodMk hs1))
  have hgx : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.g u q.1) q.2.1).adjoint (euclidGrad prob.f q.2.2.2.1)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (hadj_g.prodMk ((continuous_euclidGrad_f prob).measurable.comp hy))
  have hhx : Measurable (fun q : Ξ × AcscpgState n m d ↦
      (fderiv ℝ (fun u ↦ prob.h u q.1) q.2.1).adjoint
        (euclidGrad (huberCompositePenalty prob) q.2.2.2.2)) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp
      (hadj_h.prodMk ((continuous_euclidGrad_huber prob).measurable.comp hz))
  exact hprox_cont.measurable.comp ((hx.sub (hgx.const_smul (α t))).sub (hhx.const_smul (δ t)))

attribute [local irreducible] acscpgXStep

private lemma measurable_acscpgW_step {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : Ξ × AcscpgState n m d ↦ acscpgWStep prob α β δ t q.1 q.2) :=
  ((measurable_fst.comp measurable_snd).const_smul (1 - 1 / β t)).add
    ((measurable_acscpgX_step prob α δ hαt).const_smul (1 / β t))

attribute [local irreducible] acscpgWStep

private lemma measurable_acscpgY_step {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgYStep prob α β δ t q.1.1 q.1.2 q.2) := by
  have hg_unc : Measurable (Function.uncurry prob.g) :=
    measurable_uncurry_innerMap prob.hg_meas prob.hg_diff
  have hy : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hw : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgWStep prob α β δ t q.1.1 q.2) :=
    (measurable_acscpgW_step prob α β δ hαt).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hy.const_smul (1 - β t)).add
    ((hg_unc.comp (hw.prodMk (measurable_snd.comp measurable_fst))).const_smul (β t))

private lemma measurable_acscpgZ_step {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgZStep prob α β δ t q.1.1 q.1.2 q.2) := by
  have hh_unc : Measurable (Function.uncurry prob.h) :=
    measurable_uncurry_innerMap prob.hh_meas prob.hh_diff
  have hz : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hw : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgWStep prob α β δ t q.1.1 q.2) :=
    (measurable_acscpgW_step prob α β δ hαt).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hz.const_smul (1 - β t)).add
    ((hh_unc.comp (hw.prodMk (measurable_snd.comp measurable_fst))).const_smul (β t))

private lemma measurable_acscpgStep {n m d J : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) {t : ℕ} (hαt : 0 < α t) :
    Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgStep prob α β δ t q.1.1 q.1.2 q.2) := by
  simp_rw [acscpgStep_eq_steps]
  have hx : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgXStep prob α δ t q.1.1 q.2) :=
    (measurable_acscpgX_step prob α δ hαt).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hw : Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦
      acscpgWStep prob α β δ t q.1.1 q.2) :=
    (measurable_acscpgW_step prob α β δ hαt).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hx.prodMk (hw.prodMk
    ((measurable_acscpgY_step prob α β δ hαt).prodMk (measurable_acscpgZ_step prob α β δ hαt)))

/-- Block σ-algebra measurability: for every `t ≥ 1`, `acscpgStateSeq ... t` is measurable with
respect to `TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)`, and `acscpgX ... (t + 1)` is
measurable with respect to `TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)`. -/
theorem measurable_acscpgStateSeq_blockSigma {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (hα : ∀ t, 1 ≤ t → 0 < α t) :
    ∀ t : ℕ, 1 ≤ t →
      Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
        (acscpgStateSeq prob α β δ ξ x₁ t) ∧
      Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
        (acscpgX prob α β δ ξ x₁ (t + 1)) := by
  have hx_next_of_state : ∀ t : ℕ, 1 ≤ t →
      Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
        (acscpgStateSeq prob α β δ ξ x₁ t) →
      Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
        (acscpgX prob α β δ ξ x₁ (t + 1)) := by
    intro t ht hst
    have hxi_t : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)] (ξ t) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Icc.2 ⟨ht, le_rfl⟩)
    have heq : acscpgX prob α β δ ξ x₁ (t + 1) = fun ω ↦
        acscpgXStep prob α δ t (ξ t ω) (acscpgStateSeq prob α β δ ξ x₁ t ω) := by
      funext ω
      rw [acscpgX_succ prob α β δ ξ x₁ ht ω, acscpgXStep_def]
      rfl
    rw [heq]
    exact (measurable_acscpgX_step prob α δ (hα t ht)).comp (hxi_t.prodMk hst)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 1)]
        (acscpgStateSeq prob α β δ ξ x₁ 1) := measurable_const
    exact ⟨h1, hx_next_of_state 1 le_rfl h1⟩
  | succ k hk ih =>
    have hsub : Set.Icc 1 k ⊆ Set.Icc 1 (k + 1) := Set.Icc_subset_Icc_right (Nat.le_succ k)
    have hle : TauCeti.Probability.blockSigma ξ (Set.Icc 1 k) ≤
        TauCeti.Probability.blockSigma ξ (Set.Icc 1 (k + 1)) :=
      TauCeti.Probability.blockSigma_mono hsub
    have hst_k1 : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 (k + 1))]
        (acscpgStateSeq prob α β δ ξ x₁ k) := ih.1.mono hle le_rfl
    have hxi_k : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 (k + 1))] (ξ k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Icc.2 ⟨hk, Nat.le_succ k⟩)
    have hxi_k1 : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 (k + 1))] (ξ (k + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_Icc.2 ⟨Nat.le_add_left 1 k, le_rfl⟩)
    have hst_succ : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 (k + 1))]
        (acscpgStateSeq prob α β δ ξ x₁ (k + 1)) := by
      obtain ⟨stepFn, hstepFn, hstep_eq⟩ :
          ∃ stepFn : Ξ → Ξ → AcscpgState n m d → AcscpgState n m d,
            Measurable (fun q : (Ξ × Ξ) × AcscpgState n m d ↦ stepFn q.1.1 q.1.2 q.2) ∧
            stepFn = acscpgStep prob α β δ k :=
        ⟨_, measurable_acscpgStep prob α β δ (hα k hk), rfl⟩
      have heq : acscpgStateSeq prob α β δ ξ x₁ (k + 1) = fun ω ↦
          stepFn (ξ k ω) (ξ (k + 1) ω) (acscpgStateSeq prob α β δ ξ x₁ k ω) := by
        funext ω
        rw [acscpgStateSeq_succ prob α β δ ξ x₁ hk ω, ← hstep_eq]
      rw [heq]
      exact hstepFn.comp ((hxi_k.prodMk hxi_k1).prodMk hst_k1)
    exact ⟨hst_succ, hx_next_of_state (k + 1) (Nat.le_add_left 1 k) hst_succ⟩

/-- Ambient measurability of `acscpgX`, `acscpgW`, `acscpgY`, and `acscpgZ` for all `t ≥ 1`. -/
theorem measurable_acscpg_components {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ t, Measurable (ξ t)) (hα : ∀ t, 1 ≤ t → 0 < α t) :
    ∀ t : ℕ, 1 ≤ t →
      Measurable (acscpgX prob α β δ ξ x₁ t) ∧ Measurable (acscpgW prob α β δ ξ x₁ t) ∧
      Measurable (acscpgY prob α β δ ξ x₁ t) ∧ Measurable (acscpgZ prob α β δ ξ x₁ t) ∧
      Measurable (acscpgX prob α β δ ξ x₁ (t + 1)) := by
  intro t ht
  obtain ⟨hst, hx1⟩ := measurable_acscpgStateSeq_blockSigma prob α β δ ξ x₁ hα t ht
  have hle : TauCeti.Probability.blockSigma ξ (Set.Icc 1 t) ≤ ‹MeasurableSpace Ω› :=
    TauCeti.Probability.blockSigma_le (Set.Icc 1 t) fun i _ ↦ hξ i
  have hst' : Measurable (acscpgStateSeq prob α β δ ξ x₁ t) := hst.mono hle le_rfl
  exact ⟨measurable_fst.comp hst', measurable_fst.comp (measurable_snd.comp hst'),
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hst')),
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hst')), hx1.mono hle le_rfl⟩

/-- Independence between the primary iterate `x_t` and the current noise `ξ_t` for all `t ≥ 1`. -/
theorem indepFun_acscpgX_xi {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ)
    (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (x₁ : EuclideanSpace ℝ (Fin n))
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hα : ∀ t, 1 ≤ t → 0 < α t) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.IndepFun (acscpgX prob α β δ ξ x₁ t) (ξ t) P := by
  rcases eq_or_lt_of_le ht with rfl | ht1
  · have hconst : acscpgX prob α β δ ξ x₁ 1 = fun _ ↦ x₁ := rfl
    rw [hconst]
    exact ProbabilityTheory.indepFun_const_left x₁ (ξ 1)
  · have ht_prev : 1 ≤ t - 1 := by omega
    have hx_t : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 (t - 1))]
        (acscpgX prob α β δ ξ x₁ t) := by
      have hst' := (measurable_acscpgStateSeq_blockSigma prob α β δ ξ x₁ hα (t - 1) ht_prev).2
      have heq_t : t - 1 + 1 = t := Nat.sub_add_cancel ht
      rwa [heq_t] at hst'
    have hxi_t : Measurable[TauCeti.Probability.blockSigma ξ {t}] (ξ t) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton t)
    have hdisj : Disjoint (Set.Icc 1 (t - 1)) {t} := by
      rw [Set.disjoint_singleton_right, Set.mem_Icc]
      omega
    exact TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hξ_indep.precomp Subtype.val_injective)
      (fun i _ ↦ hξ i) hdisj hx_t hxi_t

/-- Independence between `(w_{t+1}, x_{t+1}, y_t, z_t)` and the next noise `ξ_{t+1}` for `t ≥ 1`.
-/
theorem indepFun_acscpgStep_next_xi {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω}
    (prob : CompositionalProblem n m d J Ξ)
    (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (x₁ : EuclideanSpace ℝ (Fin n))
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hα : ∀ t, 1 ≤ t → 0 < α t) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.IndepFun (fun ω ↦
      ((acscpgW prob α β δ ξ x₁ (t + 1) ω, acscpgX prob α β δ ξ x₁ (t + 1) ω),
        (acscpgY prob α β δ ξ x₁ t ω, acscpgZ prob α β δ ξ x₁ t ω))) (ξ (t + 1)) P := by
  obtain ⟨hst, hx1⟩ := measurable_acscpgStateSeq_blockSigma prob α β δ ξ x₁ hα t ht
  have hx_t : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
      (acscpgX prob α β δ ξ x₁ t) := measurable_fst.comp hst
  have hy_t : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
      (acscpgY prob α β δ ξ x₁ t) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hst))
  have hz_t : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
      (acscpgZ prob α β δ ξ x₁ t) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hst))
  have hw1 : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
      (acscpgW prob α β δ ξ x₁ (t + 1)) := by
    have heq : acscpgW prob α β δ ξ x₁ (t + 1) = fun ω ↦
        (1 - 1 / β t) • acscpgX prob α β δ ξ x₁ t ω +
          (1 / β t) • acscpgX prob α β δ ξ x₁ (t + 1) ω := by
      funext ω
      exact acscpgW_succ prob α β δ ξ x₁ ht ω
    rw [heq]
    exact (hx_t.const_smul (1 - 1 / β t)).add (hx1.const_smul (1 / β t))
  have hpre : Measurable[TauCeti.Probability.blockSigma ξ (Set.Icc 1 t)]
      (fun ω ↦ ((acscpgW prob α β δ ξ x₁ (t + 1) ω, acscpgX prob α β δ ξ x₁ (t + 1) ω),
        (acscpgY prob α β δ ξ x₁ t ω, acscpgZ prob α β δ ξ x₁ t ω))) :=
    (hw1.prodMk hx1).prodMk (hy_t.prodMk hz_t)
  have hxi1 : Measurable[TauCeti.Probability.blockSigma ξ {t + 1}] (ξ (t + 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t + 1))
  have hdisj : Disjoint (Set.Icc 1 t) {t + 1} := by
    rw [Set.disjoint_singleton_right, Set.mem_Icc]
    omega
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hξ_indep.precomp Subtype.val_injective)
    (fun i _ ↦ hξ i) hdisj hpre hxi1

/-- Fubini factorization of `∫ ω, Φ (U ω, V ω) ∂P` when `U` and `V` are independent and `V` has
law `μ`. -/
theorem integral_indepFun_real_eq {Ω E Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {U : Ω → E} {V : Ω → Ξ} (hU : Measurable U) (hV : Measurable V)
    (hUV : ProbabilityTheory.IndepFun U V P) (hV_law : Measure.map V P = μ)
    {Φ : E × Ξ → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable (fun ω ↦ Φ (U ω, V ω)) P) :
    ∫ ω, Φ (U ω, V ω) ∂P = ∫ ω, (∫ s, Φ (U ω, s) ∂μ) ∂P := by
  have hmap_int : Integrable Φ (Measure.map (fun ω ↦ (U ω, V ω)) P) :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable (hU.prodMk hV).aemeasurable).2 hΦ_int
  have hprod_map :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
  rw [hprod_map, hV_law] at hmap_int
  have hint_prod : Integrable (fun u ↦ ∫ s, Φ (u, s) ∂μ) (Measure.map U P) :=
    MeasureTheory.Integrable.integral_prod_left hmap_int
  rw [← integral_map (hU.prodMk hV).aemeasurable hΦ_meas.aestronglyMeasurable,
    hprod_map, hV_law,
    MeasureTheory.integral_prod Φ hmap_int,
    ← integral_map hU.aemeasurable hint_prod.aestronglyMeasurable]

/-- Martingale inner-product orthogonality: when `U` is independent of `V ~ μ`, any measurable
`U`-adapted vector field `A (U ω)` is orthogonal in expectation to the centered innovation
`G (U ω) (V ω) - ∫ s, G (U ω) s ∂μ`. -/
theorem integral_indepFun_inner_sub_eq_zero {Ω E Ξ : Type*} {k : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {U : Ω → E} {V : Ω → Ξ}
    (hU : Measurable U) (hV : Measurable V) (hUV : ProbabilityTheory.IndepFun U V P)
    (hV_law : Measure.map V P = μ)
    (A : E → EuclideanSpace ℝ (Fin k)) (hA_meas : Measurable A)
    (G : E → Ξ → EuclideanSpace ℝ (Fin k)) (hG_meas : Measurable (Function.uncurry G))
    (hG_int : ∀ u, Integrable (G u) μ)
    (hprod_int : Integrable (fun ω ↦
      ⟪A (U ω), G (U ω) (V ω) - ∫ s, G (U ω) s ∂μ⟫_ℝ) P) :
    ∫ ω, ⟪A (U ω), G (U ω) (V ω) - ∫ s, G (U ω) s ∂μ⟫_ℝ ∂P = 0 := by
  let gbar : E → EuclideanSpace ℝ (Fin k) := fun u ↦ ∫ s, G u s ∂μ
  let Φ : E × Ξ → ℝ := fun q ↦ ⟪A q.1, G q.1 q.2 - gbar q.1⟫_ℝ
  have hΦ_meas : Measurable Φ := by
    have h1 : Measurable (fun q : E × Ξ ↦ A q.1) := hA_meas.comp measurable_fst
    have h2 : Measurable (fun q : E × Ξ ↦ G q.1 q.2) := hG_meas
    have h3 : Measurable (fun q : E × Ξ ↦ gbar q.1) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        hG_meas.stronglyMeasurable).measurable.comp measurable_fst
    exact continuous_inner.measurable.comp (h1.prodMk (h2.sub h3))
  rw [integral_indepFun_real_eq hU hV hUV hV_law hΦ_meas hprod_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Φ, gbar]
  have hint_sub : Integrable (fun s ↦ G (U ω) s - ∫ s', G (U ω) s' ∂μ) μ :=
    (hG_int (U ω)).sub (integrable_const _)
  rw [integral_inner hint_sub (A (U ω)), integral_sub (hG_int (U ω)) (integrable_const _)]
  simp

end MeasurabilityAndMartingale

/-! ### Successive iterate displacement bounds -/

section IterateDisplacement

/-- Pathwise linear step-displacement bound: there exists `C_lin ≥ 0` such that
`‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ≤ C_lin * (α t + δ t)`
for every `t ≥ 1` and sample `ω`. -/
theorem acscpg_step_norm_le {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (hα : ∀ t, 1 ≤ t → 0 < α t) (hδ : ∀ t, 1 ≤ t → 0 ≤ δ t) :
    ∃ C_lin : ℝ, 0 ≤ C_lin ∧ ∀ (t : ℕ) (_ht : 1 ≤ t) (ω : Ω),
      ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ≤
        C_lin * (α t + δ t) := by
  obtain ⟨L_R, hR_lip⟩ := exists_lipschitzOnWith_of_convexOn_univ_isCompact
    prob.hX_compact prob.hX_convex prob.hR_convex
  let c₁ : ℝ := prob.boundG * prob.boundF + 2 * (L_R : ℝ)
  let c₂ : ℝ := prob.boundH * (prob.boundQ * (Real.sqrt J * prob.cHuber))
  have hc₁_nonneg : 0 ≤ c₁ :=
    add_nonneg (mul_nonneg prob.hB_g prob.hB_f) (mul_nonneg zero_le_two L_R.2)
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁_nonneg, fun t ht ω ↦ ?_⟩
  let x := acscpgX prob α β δ ξ x₁ t ω
  let y := acscpgY prob α β δ ξ x₁ t ω
  let z := acscpgZ prob α β δ ξ x₁ t ω
  let gx := (fderiv ℝ (fun u ↦ prob.g u (ξ t ω)) x).adjoint (euclidGrad prob.f y)
  let hx := (fderiv ℝ (fun u ↦ prob.h u (ξ t ω)) x).adjoint
    (euclidGrad (huberCompositePenalty prob) z)
  have hαt : 0 < α t := hα t ht
  have hδt : 0 ≤ δ t := hδ t ht
  have hx_mem : x ∈ prob.X := acscpgX_mem prob α β δ ξ hx₁ hα ht ω
  have hsplit : x - α t • gx - δ t • hx = x - α t • (gx + (δ t / α t) • hx) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hαt.ne']
    abel
  have hprox := norm_euclidProx_sub_le_of_lipschitzOn prob.hX_compact.isClosed prob.hX_convex
    (prob.hR_convex.subset (Set.subset_univ _) prob.hX_convex) hR_lip hαt hx_mem
    (gx + (δ t / α t) • hx)
  rw [← hsplit] at hprox
  have hgx_bound : ‖gx‖ ≤ prob.boundG * prob.boundF := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) prob.hB_g)
    · rw [ContinuousLinearMap.adjoint.norm_map]
      exact prob.hg_grad_bound x (ξ t ω)
    · rw [norm_euclidGrad]
      exact prob.hf_grad_bound y
  have hhx_bound : ‖hx‖ ≤ c₂ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ?_ (norm_euclidGrad_huberCompositePenalty_le prob z) (norm_nonneg _) prob.hB_h)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact prob.hh_grad_bound x (ξ t ω)
  have hv_bound : α t * (‖gx + (δ t / α t) • hx‖ + 2 * (L_R : ℝ)) ≤ c₁ * α t + c₂ * δ t := by
    have htri : ‖gx + (δ t / α t) • hx‖ ≤ ‖gx‖ + (δ t / α t) * ‖hx‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδt hαt.le)]
    have hmul : α t * (‖gx + (δ t / α t) • hx‖ + 2 * (L_R : ℝ)) ≤
        α t * (‖gx‖ + (δ t / α t) * ‖hx‖ + 2 * (L_R : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hαt.le
    have hcancel : α t * (‖gx‖ + (δ t / α t) * ‖hx‖ + 2 * (L_R : ℝ)) =
        (‖gx‖ + 2 * (L_R : ℝ)) * α t + ‖hx‖ * δ t := by
      field_simp [hαt.ne']
      ring
    rw [hcancel] at hmul
    have h1 : (‖gx‖ + 2 * (L_R : ℝ)) * α t ≤ c₁ * α t :=
      mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) hαt.le
    have h2 : ‖hx‖ * δ t ≤ c₂ * δ t := mul_le_mul_of_nonneg_right hhx_bound hδt
    linarith
  have hstep_eq : acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω =
      euclidProx prob.R prob.X (α t) (x - α t • gx - δ t • hx) - x := by
    rw [acscpgX_succ prob α β δ ξ x₁ ht ω]
  rw [hstep_eq]
  calc
    ‖euclidProx prob.R prob.X (α t) (x - α t • gx - δ t • hx) - x‖
        ≤ c₁ * α t + c₂ * δ t := hprox.trans hv_bound
    _ ≤ max c₁ c₂ * α t + max c₁ c₂ * δ t :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hαt.le)
          (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) hδt)
    _ = max c₁ c₂ * (α t + δ t) := by ring

/-- Expected squared iterate displacement bound: there exists `C_step ≥ 0` such that
`∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P ≤`
`C_step * (α t ^ 2 + δ t ^ 2)` for all `t ≥ 1`. -/
theorem acscpg_step_norm_sq_le {n m d J : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (prob : CompositionalProblem n m d J Ξ) (α β δ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ prob.X)
    (_hξ : ∀ t, Measurable (ξ t))
    (hα : ∀ t, 1 ≤ t → 0 < α t) (hδ : ∀ t, 1 ≤ t → 0 ≤ δ t) :
    ∃ C_step : ℝ, 0 ≤ C_step ∧ ∀ (t : ℕ) (_ht : 1 ≤ t),
      ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P ≤
        C_step * (α t ^ 2 + δ t ^ 2) := by
  obtain ⟨C_lin, hC_lin, hlin⟩ := acscpg_step_norm_le prob α β δ ξ hx₁ hα hδ
  refine ⟨2 * C_lin ^ 2, mul_nonneg zero_le_two (sq_nonneg C_lin), fun t ht ↦ ?_⟩
  have hpt : ∀ ω,
      ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ≤
        2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) := by
    intro ω
    have h1 := hlin t ht ω
    have h2 : ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ≤
        (C_lin * (α t + δ t)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg hC_lin (add_nonneg (hα t ht).le (hδ t ht)))]
        exact h1)
    have hsq : (C_lin * (α t + δ t)) ^ 2 ≤ 2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) := by
      have : 0 ≤ C_lin ^ 2 * (α t - δ t) ^ 2 :=
        mul_nonneg (sq_nonneg C_lin) (sq_nonneg _)
      linarith [show (C_lin * (α t + δ t)) ^ 2 + C_lin ^ 2 * (α t - δ t) ^ 2 =
        2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) by ring]
    exact h2.trans hsq
  calc
    ∫ ω, ‖acscpgX prob α β δ ξ x₁ (t + 1) ω - acscpgX prob α β δ ξ x₁ t ω‖ ^ 2 ∂P
        ≤ ∫ _ω, (2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2)) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall hpt)
    _ = 2 * C_lin ^ 2 * (α t ^ 2 + δ t ^ 2) := by simp

end IterateDisplacement

end Optimization
