module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Quadratic Transform for Fractional Programming and Block-Ascent Convergence

This module develops the scalar quadratic transform for concave-convex fractional programming
(Shen and Yu, 2018), together with monotone fractional rescaling and asymptotic convergence
properties of two-block alternating maximization:

1. **Scalar quadratic transform**: `PaperLib.Optimization.quadraticTransform`, exact quadratic
   remainder identity `PaperLib.Optimization.quadraticTransform_sub_div`, global upper bound
   `PaperLib.Optimization.quadraticTransform_le_div`, closed-form maximizer
   `PaperLib.Optimization.quadraticTransformOpt`, tightness characterization
   `PaperLib.Optimization.quadraticTransform_eq_div_iff`, and concavity
   `PaperLib.Optimization.concaveOn_quadraticTransform`.
2. **Monotone fractional rescaling**: order isomorphism of `x ↦ x / (1 + c * x)` on `[0, ∞)`
   for `c ≥ 0` (`PaperLib.Optimization.strictMonoOn_self_div_one_add_mul`,
   `PaperLib.Optimization.self_div_one_add_mul_le_iff`).
3. **Two-block alternating maximization**: `PaperLib.Optimization.IsTwoBlockAlternatingTrajectory`,
   monotonic objective ascent
   (`PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.monotone_value`), convergence of bounded
   trajectories (`PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.tendsto_value`), sequential
   compactness extraction (`PaperLib.Optimization.exists_subseq_tendsto_of_isCompact`),
   limit-point block-maximizer persistence (`PaperLib.Optimization.clusterPoint_block_maximizer`),
   and two-block cluster-point optimality along convergent subsequences
   (`PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.clusterPoint_block_maximizer`).

## Main declarations

- **Quadratic transform API**: `PaperLib.Optimization.quadraticTransform`,
  `PaperLib.Optimization.quadraticTransform_def`,
  `PaperLib.Optimization.quadraticTransform_apply`, `PaperLib.Optimization.quadraticTransformOpt`,
  `PaperLib.Optimization.quadraticTransformOpt_def`,
  `PaperLib.Optimization.quadraticTransformOpt_apply`,
  `PaperLib.Optimization.quadraticTransform_sub_div`,
  `PaperLib.Optimization.quadraticTransform_le_div`,
  `PaperLib.Optimization.quadraticTransform_opt_eq`,
  `PaperLib.Optimization.quadraticTransform_eq_div_iff`,
  `PaperLib.Optimization.quadraticTransform_concavity_gap`,
  `PaperLib.Optimization.concaveOn_quadraticTransform`.
- **Monotone fractional rescaling**: `PaperLib.Optimization.self_div_one_add_mul_eq`,
  `PaperLib.Optimization.self_div_one_add_mul_le_iff`,
  `PaperLib.Optimization.self_div_one_add_mul_lt_iff`,
  `PaperLib.Optimization.strictMonoOn_self_div_one_add_mul`.
- **Two-block alternating maximization**: `PaperLib.Optimization.IsTwoBlockAlternatingTrajectory`,
  `PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.monotone_value`,
  `PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.tendsto_value`,
  `PaperLib.Optimization.exists_subseq_tendsto_of_isCompact`,
  `PaperLib.Optimization.clusterPoint_block_maximizer`,
  `PaperLib.Optimization.IsTwoBlockAlternatingTrajectory.clusterPoint_block_maximizer`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Scalar Quadratic Transform -/

/-- The Shen–Yu quadratic transform `2 * z * √a - z ^ 2 * b` decoupling a numerator `a ≥ 0`
and denominator `b > 0` via an auxiliary variable `z ∈ ℝ`. -/
noncomputable def quadraticTransform (a b z : ℝ) : ℝ :=
  2 * z * Real.sqrt a - z ^ 2 * b

lemma quadraticTransform_def :
    quadraticTransform = fun a b z : ℝ ↦ 2 * z * Real.sqrt a - z ^ 2 * b := by rfl

@[simp]
lemma quadraticTransform_apply (a b z : ℝ) :
    quadraticTransform a b z = 2 * z * Real.sqrt a - z ^ 2 * b := by rfl

/-- The optimal auxiliary multiplier `z^* = √a / b` attaining equality in the quadratic
transform of `a / b`. -/
noncomputable def quadraticTransformOpt (a b : ℝ) : ℝ :=
  Real.sqrt a / b

lemma quadraticTransformOpt_def :
    quadraticTransformOpt = fun a b : ℝ ↦ Real.sqrt a / b := by rfl

@[simp]
lemma quadraticTransformOpt_apply (a b : ℝ) :
    quadraticTransformOpt a b = Real.sqrt a / b := by rfl

/-- Exact completing-the-square identity expressing the gap between `quadraticTransform a b z`
and `a / b` when `0 ≤ a` and `b ≠ 0`. -/
theorem quadraticTransform_sub_div {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) (z : ℝ) :
    quadraticTransform a b z - a / b = -b * (z - Real.sqrt a / b) ^ 2 := by
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  rw [quadraticTransform_apply]
  calc
    2 * z * Real.sqrt a - z ^ 2 * b - a / b
        = 2 * z * Real.sqrt a - z ^ 2 * b - Real.sqrt a ^ 2 / b := by rw [hsq]
    _ = -b * (z - Real.sqrt a / b) ^ 2 := by
        field_simp [hb]
        ring

/-- Global upper bound: for `0 ≤ a` and `0 < b`, `2 * z * √a - z ^ 2 * b ≤ a / b`
for every `z ∈ ℝ`. -/
theorem quadraticTransform_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    quadraticTransform a b z ≤ a / b := by
  have hsub := quadraticTransform_sub_div ha hb.ne' z
  have hsq : 0 ≤ b * (z - Real.sqrt a / b) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  linarith

/-- Exact attainment at `z = quadraticTransformOpt a b` when `0 ≤ a` and `b ≠ 0`. -/
theorem quadraticTransform_opt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : b ≠ 0) :
    quadraticTransform a b (quadraticTransformOpt a b) = a / b := by
  have hsub := quadraticTransform_sub_div ha hb (quadraticTransformOpt a b)
  rw [quadraticTransformOpt_apply, sub_self, sq, mul_zero, mul_zero, sub_eq_zero] at hsub
  exact hsub

/-- Characterization of equality: for `0 ≤ a` and `0 < b`, the quadratic transform equals
`a / b` if and only if `z = quadraticTransformOpt a b`. -/
theorem quadraticTransform_eq_div_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : ℝ) :
    quadraticTransform a b z = a / b ↔ z = quadraticTransformOpt a b := by
  constructor
  · intro heq
    have hsub := quadraticTransform_sub_div ha hb.ne' z
    rw [heq, sub_self] at hsub
    have hmul : b * (z - Real.sqrt a / b) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hb0 | hsq0
    · exact absurd hb0 hb.ne'
    · rw [quadraticTransformOpt_apply]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl
    exact quadraticTransform_opt_eq ha hb.ne'

/-- Exact quadratic Jensen remainder identity for `z ↦ quadraticTransform a b z`. -/
theorem quadraticTransform_concavity_gap (a b z₁ z₂ t : ℝ) :
    (1 - t) * quadraticTransform a b z₁ + t * quadraticTransform a b z₂ +
      t * (1 - t) * b * (z₁ - z₂) ^ 2 =
      quadraticTransform a b ((1 - t) * z₁ + t * z₂) := by
  simp only [quadraticTransform_apply]
  ring

/-- Concavity of `z ↦ quadraticTransform a b z` on `ℝ` whenever `0 ≤ b`. -/
theorem concaveOn_quadraticTransform (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ Set.univ (fun z ↦ quadraticTransform a b z) := by
  refine ⟨convex_univ, ?_⟩
  intro z₁ _ z₂ _ w₁ w₂ hw₁ hw₂ hsum
  have hw₁_eq : w₁ = 1 - w₂ := by linarith
  subst hw₁_eq
  have hgap := quadraticTransform_concavity_gap a b z₁ z₂ w₂
  have hnonneg : 0 ≤ w₂ * (1 - w₂) * b * (z₁ - z₂) ^ 2 := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hw₂ hw₁) hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

/-! ### 2. Monotone Fractional Rescaling -/

/-- Algebraic rescaling identity `(r / p) / (1 + c * (r / p)) = r / (p + c * r)` for `p ≠ 0`. -/
theorem self_div_one_add_mul_eq {r p : ℝ} (c : ℝ) (hp : p ≠ 0) :
    (r / p) / (1 + c * (r / p)) = r / (p + c * r) := by
  have hden : 1 + c * (r / p) = (p + c * r) / p := by
    field_simp [hp]
  rw [hden, div_div_div_cancel_right₀ hp]

/-- Non-strict order equivalence for `x ↦ x / (1 + c * x)` on `[0, ∞)` when `0 ≤ c`. -/
theorem self_div_one_add_mul_le_iff {c x₁ x₂ : ℝ} (hc : 0 ≤ c) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    x₁ / (1 + c * x₁) ≤ x₂ / (1 + c * x₂) ↔ x₁ ≤ x₂ := by
  have hd₁ : 0 < 1 + c * x₁ := by nlinarith
  have hd₂ : 0 < 1 + c * x₂ := by nlinarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Strict order equivalence for `x ↦ x / (1 + c * x)` on `[0, ∞)` when `0 ≤ c`. -/
theorem self_div_one_add_mul_lt_iff {c x₁ x₂ : ℝ} (hc : 0 ≤ c) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    x₁ / (1 + c * x₁) < x₂ / (1 + c * x₂) ↔ x₁ < x₂ := by
  have hd₁ : 0 < 1 + c * x₁ := by nlinarith
  have hd₂ : 0 < 1 + c * x₂ := by nlinarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- `x ↦ x / (1 + c * x)` is strictly monotone on `[0, ∞)` whenever `0 ≤ c`. -/
theorem strictMonoOn_self_div_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (fun x ↦ x / (1 + c * x)) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  exact (self_div_one_add_mul_lt_iff hc hx₁ hx₂).mpr hlt

/-! ### 3. Two-Block Alternating Maximization Convergence -/

/-- A two-block alternating maximization trajectory `(x n, y n)` for an objective `f : α → β → ℝ`
over feasible sets `S : Set α` and `T : Set β`, where each step updates `x (n + 1)` to maximize
`f · (y n)` on `S` and then updates `y (n + 1)` to maximize `f (x (n + 1)) ·` on `T`. -/
structure IsTwoBlockAlternatingTrajectory {α β : Type*}
    (f : α → β → ℝ) (S : Set α) (T : Set β) (x : ℕ → α) (y : ℕ → β) : Prop where
  mem_left : ∀ n, x n ∈ S
  mem_right : ∀ n, y n ∈ T
  opt_left : ∀ n, ∀ x' ∈ S, f x' (y n) ≤ f (x (n + 1)) (y n)
  opt_right : ∀ n, ∀ y' ∈ T, f (x (n + 1)) y' ≤ f (x (n + 1)) (y (n + 1))

/-- Every two-block alternating maximization trajectory produces a monotonically non-decreasing
sequence of objective values `n ↦ f (x n) (y n)`. -/
theorem IsTwoBlockAlternatingTrajectory.monotone_value {α β : Type*}
    {f : α → β → ℝ} {S : Set α} {T : Set β} {x : ℕ → α} {y : ℕ → β}
    (htraj : IsTwoBlockAlternatingTrajectory f S T x y) :
    Monotone (fun n ↦ f (x n) (y n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h1 : f (x n) (y n) ≤ f (x (n + 1)) (y n) :=
    htraj.opt_left n (x n) (htraj.mem_left n)
  have h2 : f (x (n + 1)) (y n) ≤ f (x (n + 1)) (y (n + 1)) :=
    htraj.opt_right n (y n) (htraj.mem_right n)
  exact le_trans h1 h2

/-- If a two-block alternating maximization trajectory has objective values bounded above by `U`,
then the objective sequence converges to its finite supremum. -/
theorem IsTwoBlockAlternatingTrajectory.tendsto_value {α β : Type*}
    {f : α → β → ℝ} {S : Set α} {T : Set β} {x : ℕ → α} {y : ℕ → β}
    (htraj : IsTwoBlockAlternatingTrajectory f S T x y)
    {U : ℝ} (hbdd : ∀ n, f (x n) (y n) ≤ U) :
    Filter.Tendsto (fun n ↦ f (x n) (y n)) Filter.atTop
      (nhds (⨆ n, f (x n) (y n))) :=
  tendsto_atTop_ciSup htraj.monotone_value ⟨U, Set.forall_mem_range.mpr hbdd⟩

/-- Any sequence lying in a compact subset `K` of a first-countable topological space admits a
strictly monotone subsequence converging to a cluster point in `K`. -/
theorem exists_subseq_tendsto_of_isCompact {γ : Type*} [TopologicalSpace γ]
    [FirstCountableTopology γ] {K : Set γ} (hK : IsCompact K) {u : ℕ → γ}
    (hu : ∀ n, u n ∈ K) :
    ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
  hK.tendsto_subseq hu

/-- If a sequence `(x n, y n)` converges to `(x*, y*)` and `x (n + 1)` maximizes `f · (y n)` on
`S` at each step while `f` is continuous, then `x*` maximizes `f · y*` on `S`. -/
theorem clusterPoint_block_maximizer {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β → ℝ} (hf : Continuous (Function.uncurry f)) {S : Set α}
    {x : ℕ → α} {y : ℕ → β} {xStar : α} {yStar : β}
    (hx : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hy : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hopt : ∀ n, ∀ x' ∈ S, f x' (y n) ≤ f (x (n + 1)) (y n)) :
    ∀ x' ∈ S, f x' yStar ≤ f xStar yStar := by
  intro x' hx'
  have hlhs : Filter.Tendsto (fun n ↦ f x' (y n)) Filter.atTop (nhds (f x' yStar)) := by
    have hcont : Continuous fun b ↦ f x' b := hf.comp (continuous_const.prodMk continuous_id)
    exact (hcont.tendsto yStar).comp hy
  have hx_shift : Filter.Tendsto (fun n ↦ x (n + 1)) Filter.atTop (nhds xStar) :=
    hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs : Filter.Tendsto (fun n ↦ f (x (n + 1)) (y n)) Filter.atTop (nhds (f xStar yStar)) :=
    (hf.tendsto (xStar, yStar)).comp (hx_shift.prodMk_nhds hy)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦ hopt n x' hx')

/-- If a two-block alternating maximization trajectory `(x, y)` for a continuous objective `f`
has a convergent subsequence `(x (φ n), y (φ n)) → (xStar, yStar)` with `StrictMono φ`, then
`(xStar, yStar)` is a coordinatewise block maximizer on `S × T`. -/
theorem IsTwoBlockAlternatingTrajectory.clusterPoint_block_maximizer {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β → ℝ}
    (hf : Continuous (Function.uncurry f)) {S : Set α} {T : Set β}
    {x : ℕ → α} {y : ℕ → β} (htraj : IsTwoBlockAlternatingTrajectory f S T x y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : α} {yStar : β}
    (hx : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar))
    (hy : Filter.Tendsto (y ∘ φ) Filter.atTop (nhds yStar)) :
    (∀ x' ∈ S, f x' yStar ≤ f xStar yStar) ∧ (∀ y' ∈ T, f xStar y' ≤ f xStar yStar) := by
  have hx_shift : Filter.Tendsto (fun n ↦ x (φ (n + 1))) Filter.atTop (nhds xStar) :=
    hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hy_shift : Filter.Tendsto (fun n ↦ y (φ (n + 1))) Filter.atTop (nhds yStar) :=
    hy.comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs :
      Filter.Tendsto (fun n ↦ f (x (φ (n + 1))) (y (φ (n + 1)))) Filter.atTop
        (nhds (f xStar yStar)) :=
    (hf.tendsto (xStar, yStar)).comp (hx_shift.prodMk_nhds hy_shift)
  constructor
  · intro x' hx'
    have hlhs : Filter.Tendsto (fun n ↦ f x' (y (φ n))) Filter.atTop (nhds (f x' yStar)) := by
      have hcont : Continuous fun b ↦ f x' b := hf.comp (continuous_const.prodMk continuous_id)
      exact (hcont.tendsto yStar).comp hy
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦ ?_)
    have h1 : f x' (y (φ n)) ≤ f (x (φ n + 1)) (y (φ n)) :=
      htraj.opt_left (φ n) x' hx'
    have h2 : f (x (φ n + 1)) (y (φ n)) ≤ f (x (φ n + 1)) (y (φ n + 1)) :=
      htraj.opt_right (φ n) (y (φ n)) (htraj.mem_right (φ n))
    have h3 : f (x (φ n + 1)) (y (φ n + 1)) ≤ f (x (φ (n + 1))) (y (φ (n + 1))) :=
      htraj.monotone_value (Nat.succ_le_of_lt (hφ (Nat.lt_succ_self n)))
    exact le_trans (le_trans h1 h2) h3
  · intro y' hy'
    have hlhs :
        Filter.Tendsto (fun n ↦ f (x (φ (n + 1))) y') Filter.atTop (nhds (f xStar y')) := by
      have hcont : Continuous fun a ↦ f a y' := hf.comp (continuous_id.prodMk continuous_const)
      exact (hcont.tendsto xStar).comp hx_shift
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : 0 < φ (n + 1) :=
      lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos n))
    have h1 : 1 ≤ φ (n + 1) := Nat.succ_le_of_lt hpos
    have hk : φ (n + 1) - 1 + 1 = φ (n + 1) := Nat.sub_add_cancel h1
    have hopt := htraj.opt_right (φ (n + 1) - 1) y' hy'
    rwa [hk] at hopt

end PaperLib.Optimization
