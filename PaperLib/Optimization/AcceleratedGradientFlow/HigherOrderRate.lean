/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AcceleratedGradientFlow.PhaseTransitionRate

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Higher-Order `O(μ^{-(α - 2) / 2} t^{-α})` Convergence for Strongly Convex Objectives

For `μ`-strongly convex objectives (`0 < μ`) and high-friction damping `r ≥ 3`, the continuous-time
damped equation `X''(t) + (r / t) • X'(t) + ∇f(X(t)) = 0` achieves polynomial decay of order
`t^{-α}` for every `2 ≤ α ≤ 2 * r / 3` (reaching `O(t^{-2 r / 3})` at the endpoint `α = 2 * r / 3`,
and in particular `O(t^{-3})` as soon as `r ≥ 9 / 2`):

1. **Higher-order energy `higherDampedEnergy` and shifted functional `shiftedHigherEnergy`**:
   for `α > 2`,
   `higherDampedEnergy r α f xStar X X' t =
   t^α * (f(X(t)) - f(xStar)) + (2 * r - α)^2 * t^(α - 2) / 8 *
   ‖X(t) + (2 * t / (2 * r - α)) • X'(t) - xStar‖^2`
   and `shiftedHigherEnergy` subtracts `(α - 2) * (2 * r - α) * t^(α - 2) / 8 * ‖X(t) - xStar‖^2`,
   decreasing monotonically on `[t_α, ∞)` where `t_α = √((α - 2) * (2 * r - α) / (2 * μ))`.
2. **Threshold energy estimate at `t_α`**: decomposing `higherDampedAnchor` into `dampedAnchor` and
   `X(t) - xStar` bounds `higherDampedEnergy r α f xStar X X' t_α ≤
   2 * (r - 1)^2 * t_α^(α - 2) * ‖x₀ - xStar‖^2`.
3. **Bootstrap step and global `O(μ^{-(α - 2) / 2} t^{-α})` theorem**: an inductive bootstrap along
   the uniform partition of `[2, α]` upgrades `α = 2` to any `2 ≤ α ≤ 2 * r / 3` with explicit
   `(r, α)`-only constant `higherOrderRateConst r α`.

## Main declarations

- `Optimization.higherDampedAnchor`, `Optimization.higherDampedEnergy`,
  `Optimization.shiftedHigherEnergy`, `Optimization.higherTransitionTime`.
- `Optimization.higherOrderRateConst`, `Optimization.higherOrderRateConst_pos`,
  `Optimization.sub_min_le_higherOrder_of_strongConvexOn`,
  `Optimization.sub_min_singularDampedFlow_higherOrder_le`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

section HigherOrderDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Higher-order anchor vector `X(t) + (2 * t / (2 * r - α)) • X'(t) - xStar`. -/
def higherDampedAnchor (r α : ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) : H :=
  X t + (2 * t / (2 * r - α)) • X' t - xStar

/-- Defining formula for `Optimization.higherDampedAnchor`. -/
theorem higherDampedAnchor_def (r α : ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) :
    higherDampedAnchor r α xStar X X' t = X t + (2 * t / (2 * r - α)) • X' t - xStar := rfl

/-- Initial value `higherDampedAnchor r α xStar X X' 0 = X 0 - xStar`. -/
@[simp]
theorem higherDampedAnchor_zero (r α : ℝ) (xStar : H) (X X' : ℝ → H) :
    higherDampedAnchor r α xStar X X' 0 = X 0 - xStar := by
  simp [higherDampedAnchor]

/-- Higher-order Lyapunov energy
`E(t; α) = t^α * (f(X(t)) - f(xStar)) + (2 * r - α)^2 * t^(α - 2) / 8 * ‖higherDampedAnchor‖^2`. -/
def higherDampedEnergy (r α : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) : ℝ :=
  t ^ α * (f (X t) - f xStar) +
    (2 * r - α) ^ 2 * t ^ (α - 2) / 8 * ‖higherDampedAnchor r α xStar X X' t‖ ^ 2

/-- Defining formula for `Optimization.higherDampedEnergy`. -/
theorem higherDampedEnergy_def (r α : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) :
    higherDampedEnergy r α f xStar X X' t =
      t ^ α * (f (X t) - f xStar) +
        (2 * r - α) ^ 2 * t ^ (α - 2) / 8 * ‖higherDampedAnchor r α xStar X X' t‖ ^ 2 := rfl

/-- Shifted higher-order Lyapunov energy
`E_tilde(t; α) = E(t; α) - (α - 2) * (2 * r - α) * t^(α - 2) / 8 * ‖X(t) - xStar‖^2`. -/
def shiftedHigherEnergy (r α : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) : ℝ :=
  higherDampedEnergy r α f xStar X X' t -
    (α - 2) * (2 * r - α) * t ^ (α - 2) / 8 * ‖X t - xStar‖ ^ 2

/-- Defining formula for `Optimization.shiftedHigherEnergy`. -/
theorem shiftedHigherEnergy_def (r α : ℝ) (f : H → ℝ) (xStar : H) (X X' : ℝ → H) (t : ℝ) :
    shiftedHigherEnergy r α f xStar X X' t =
      higherDampedEnergy r α f xStar X X' t -
        (α - 2) * (2 * r - α) * t ^ (α - 2) / 8 * ‖X t - xStar‖ ^ 2 := rfl

/-- Pointwise derivative of `higherDampedAnchor` (`t > 0`, `2 * r - α ≠ 0`):
`A'(t) = ((2 - α) / (2 * r - α)) • X'(t) - (2 * t / (2 * r - α)) • g(X(t))`. -/
theorem hasDerivAt_higherDampedAnchor {r α t : ℝ} (hc : 2 * r - α ≠ 0) (ht : 0 < t)
    {g : H → H} {xStar : H} {X X' : ℝ → H} (hX : HasDerivAt X (X' t) t)
    (hX' : HasDerivAt X' (-(r / t) • X' t - g (X t)) t) :
    HasDerivAt (higherDampedAnchor r α xStar X X')
      (((2 - α) / (2 * r - α)) • X' t - (2 * t / (2 * r - α)) • g (X t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s / (2 * r - α)) (2 / (2 * r - α)) t := by
    simpa [mul_one] using ((hasDerivAt_id' t).const_mul 2).div_const (2 * r - α)
  refine ((hX.add (hlin.smul hX')).sub_const xStar).congr_deriv ?_
  have hc1 : (2 * t / (2 * r - α)) * -(r / t) = -(2 * r / (2 * r - α)) := by
    field_simp [hc, ht.ne']
  have hc2 : (1 : ℝ) + 2 / (2 * r - α) - 2 * r / (2 * r - α) = (2 - α) / (2 * r - α) := by
    field_simp [hc]; ring
  have hvec : X' t + (-((2 * r / (2 * r - α)) • X' t) + (2 / (2 * r - α)) • X' t) =
      ((2 - α) / (2 * r - α)) • X' t := by
    rw [← hc2, sub_smul, add_smul, one_smul]
    abel
  rw [smul_sub, smul_smul, hc1, neg_smul]
  calc X' t + ((-((2 * r / (2 * r - α)) • X' t) - (2 * t / (2 * r - α)) • g (X t)) +
        (2 / (2 * r - α)) • X' t)
      = X' t + (-((2 * r / (2 * r - α)) • X' t) + (2 / (2 * r - α)) • X' t) -
          (2 * t / (2 * r - α)) • g (X t) := by abel
    _ = ((2 - α) / (2 * r - α)) • X' t - (2 * t / (2 * r - α)) • g (X t) := by rw [hvec]

end HigherOrderDefs

section ScalarConstants

/-- Transition time `higherTransitionTime r α μ = √((α - 2) * (2 * r - α) / (2 * μ))` above which
`shiftedHigherEnergy` is nonincreasing. -/
def higherTransitionTime (r α μ : ℝ) : ℝ :=
  Real.sqrt ((α - 2) * (2 * r - α) / (2 * μ))

/-- Defining formula for `Optimization.higherTransitionTime`. -/
theorem higherTransitionTime_def (r α μ : ℝ) :
    higherTransitionTime r α μ = Real.sqrt ((α - 2) * (2 * r - α) / (2 * μ)) := rfl

/-- At `α = 2`, `higherTransitionTime r 2 μ = 0`. -/
@[simp]
theorem higherTransitionTime_two (r μ : ℝ) : higherTransitionTime r 2 μ = 0 := by
  simp [higherTransitionTime]

/-- Single-step bootstrap multiplier upgrading an `α₀`-order constant `C₀` to `α ∈ (α₀, α₀ + 1]`. -/
def higherStepConst (r α₀ α C₀ : ℝ) : ℝ :=
  let κ := (α - 2) * (2 * r - α) / 2
  2 * (r - 1) ^ 2 * κ ^ ((α - 2) / 2) + C₀ / 2 * κ ^ ((α - α₀) / 2)

/-- Defining formula for `Optimization.higherStepConst`. -/
theorem higherStepConst_def (r α₀ α C₀ : ℝ) :
    higherStepConst r α₀ α C₀ =
      2 * (r - 1) ^ 2 * ((α - 2) * (2 * r - α) / 2) ^ ((α - 2) / 2) +
        C₀ / 2 * ((α - 2) * (2 * r - α) / 2) ^ ((α - α₀) / 2) := rfl

/-- Iterated bootstrap constant along `k` steps of step size `δ` starting from `2` with base
constant `(r - 1)^2 / 2`. -/
def higherBootstrapSeq (r δ : ℝ) : ℕ → ℝ
  | 0 => (r - 1) ^ 2 / 2
  | k + 1 => higherStepConst r (2 + (k : ℝ) * δ) (2 + ((k + 1 : ℕ) : ℝ) * δ)
      (higherBootstrapSeq r δ k)

/-- Defining formula for `Optimization.higherBootstrapSeq`. -/
theorem higherBootstrapSeq_def (r δ : ℝ) (k : ℕ) :
    higherBootstrapSeq r δ k =
      Nat.casesOn k ((r - 1) ^ 2 / 2) (fun m ↦
        higherStepConst r (2 + (m : ℝ) * δ) (2 + ((m + 1 : ℕ) : ℝ) * δ)
          (higherBootstrapSeq r δ m)) := by
  cases k <;> rfl

/-- Explicit `(r, α)`-only constant in the strongly convex higher-order convergence theorem:
`(r - 1)^2 / 2` when `⌈α - 2⌉₊ = 0`, and `higherBootstrapSeq r ((α - 2) / N) N` for
`N = ⌈α - 2⌉₊ ≥ 1`. -/
def higherOrderRateConst (r α : ℝ) : ℝ :=
  let N := Nat.ceil (α - 2)
  if N = 0 then (r - 1) ^ 2 / 2
  else higherBootstrapSeq r ((α - 2) / (N : ℝ)) N

/-- Defining formula for `Optimization.higherOrderRateConst`. -/
theorem higherOrderRateConst_def (r α : ℝ) :
    higherOrderRateConst r α =
      if Nat.ceil (α - 2) = 0 then (r - 1) ^ 2 / 2
      else higherBootstrapSeq r ((α - 2) / (Nat.ceil (α - 2) : ℝ)) (Nat.ceil (α - 2)) := rfl

/-- At `α = 2`, `higherOrderRateConst r 2 = (r - 1)^2 / 2`. -/
@[simp]
theorem higherOrderRateConst_two (r : ℝ) : higherOrderRateConst r 2 = (r - 1) ^ 2 / 2 := by
  simp [higherOrderRateConst]

/-- Strict positivity of `higherOrderRateConst r α` for `r ≥ 3` and `α ≤ 2 * r / 3`. -/
theorem higherOrderRateConst_pos {r α : ℝ} (hr : 3 ≤ r) (hαr : α ≤ 2 * r / 3) :
    0 < higherOrderRateConst r α := by
  rw [higherOrderRateConst_def]
  set N := Nat.ceil (α - 2)
  by_cases hN : N = 0
  · simp only [hN, ↓reduceIte]
    exact div_pos (pow_pos (by linarith) 2) zero_lt_two
  · simp only [hN, ↓reduceIte]
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hα_gt : 2 < α := by
      by_contra hle
      exact hN (Nat.ceil_eq_zero.2 (by linarith))
    set δ := (α - 2) / (N : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hα_gt) hN_pos
    suffices ∀ k ≤ N, 0 < higherBootstrapSeq r δ k from this N le_rfl
    intro k hk
    induction k with
    | zero =>
      change 0 < (r - 1) ^ 2 / 2
      exact div_pos (pow_pos (by linarith) 2) zero_lt_two
    | succ m ih =>
      have hm_lt : (m + 1 : ℕ) ≤ N := hk
      have ih_pos := ih (Nat.le_of_succ_le hm_lt)
      change 0 < higherStepConst r (2 + (m : ℝ) * δ) (2 + ((m + 1 : ℕ) : ℝ) * δ)
        (higherBootstrapSeq r δ m)
      rw [higherStepConst_def]
      set αm := 2 + ((m + 1 : ℕ) : ℝ) * δ
      have hαm_gt : 2 < αm := by
        dsimp [αm]
        have : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
        linarith [mul_pos this hδ_pos]
      have hαm_le : αm ≤ α := by
        dsimp [αm, δ]
        have hle_cast : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hm_lt
        have hmul := mul_le_mul_of_nonneg_right hle_cast (div_nonneg (sub_pos.2 hα_gt).le hN_pos.le)
        rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
        linarith
      have hκ_pos : 0 < (αm - 2) * (2 * r - αm) / 2 :=
        div_pos (mul_pos (sub_pos.2 hαm_gt) (by linarith)) zero_lt_two
      exact add_pos (mul_pos (mul_pos zero_lt_two (pow_pos (by linarith) 2))
        (Real.rpow_pos_of_pos hκ_pos _))
        (mul_pos (half_pos ih_pos) (Real.rpow_pos_of_pos hκ_pos _))

end ScalarConstants

section HigherOrderProofs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact time-derivative identity for `higherDampedEnergy` (`t > 0`, `2 * r - α ≠ 0`). -/
theorem hasDerivAt_higherDampedEnergy {r α t : ℝ} (hc : 2 * r - α ≠ 0) (ht : 0 < t)
    {f : H → ℝ} {g : H → H} {xStar : H} {X X' : ℝ → H}
    (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : HasDerivAt X (X' t) t)
    (hX' : HasDerivAt X' (-(r / t) • X' t - g (X t)) t) :
    HasDerivAt (higherDampedEnergy r α f xStar X X')
      (α * t ^ (α - 1) * (f (X t) - f xStar) -
        (2 * r - α) / 2 * t ^ (α - 1) * ⟪X t - xStar, g (X t)⟫ +
        (α - 2) * (2 * r - α) ^ 2 / 8 * t ^ (α - 3) * ‖X t - xStar‖ ^ 2 +
        (α - 2) * (2 * r - α) / 4 * t ^ (α - 2) * ⟪X' t, X t - xStar⟫) t := by
  let c := 2 * r - α
  have hrp1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hfX : HasDerivAt (fun s : ℝ ↦ f (X s) - f xStar) ⟪g (X t), X' t⟫ t := by
    simpa [Function.comp_def] using (hf.comp_hasDerivAt t hX).sub_const (f xStar)
  have hterm1 := hrp1.mul hfX
  have hrp2 : HasDerivAt (fun s : ℝ ↦ c ^ 2 * s ^ (α - 2) / 8)
      (c ^ 2 * ((α - 2) * t ^ (α - 3)) / 8) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (α - 2)) ((α - 2) * t ^ (α - 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    exact ((hp.const_mul (c ^ 2)).div_const 8).congr_deriv (by
      rw [show α - 2 - 1 = α - 3 by ring])
  have hanch_sq := (hasDerivAt_higherDampedAnchor (xStar := xStar) hc ht hX hX').norm_sq
  have hterm2 := hrp2.mul hanch_sq
  refine (hterm1.add hterm2).congr_deriv ?_
  have ht_a2 : t ^ (α - 2) = t ^ (α - 3) * t := by
    rw [show α - 2 = (α - 3) + 1 by ring, Real.rpow_add_one ht.ne']
  have ht_a1 : t ^ (α - 1) = t ^ (α - 3) * t ^ (2 : ℕ) := by
    rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add_one ht.ne', ht_a2, mul_assoc, sq]
  have ht_a : t ^ α = t ^ (α - 3) * t ^ (3 : ℕ) := by
    rw [show α = (α - 1) + 1 by ring, Real.rpow_add_one ht.ne', ht_a1, mul_assoc]
    congr 1; ring_nf
  have hnorm_expand : ‖higherDampedAnchor r α xStar X X' t‖ ^ 2 =
      ‖X t - xStar‖ ^ 2 + (4 * t / c) * ⟪X t - xStar, X' t⟫ +
        (4 * t ^ 2 / c ^ 2) * ‖X' t‖ ^ 2 := by
    rw [higherDampedAnchor_def,
      show X t + (2 * t / c) • X' t - xStar = (X t - xStar) + (2 * t / c) • X' t by abel,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      div_pow]
    ring
  have hinner_expand : ⟪higherDampedAnchor r α xStar X X' t,
      ((2 - α) / c) • X' t - (2 * t / c) • g (X t)⟫ =
      ((2 - α) / c) * ⟪X t - xStar, X' t⟫ + (2 * t * (2 - α) / c ^ 2) * ‖X' t‖ ^ 2 -
        (2 * t / c) * ⟪X t - xStar, g (X t)⟫ - (4 * t ^ 2 / c ^ 2) * ⟪X' t, g (X t)⟫ := by
    rw [higherDampedAnchor_def,
      show X t + (2 * t / c) • X' t - xStar = (X t - xStar) + (2 * t / c) • X' t by abel,
      inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← mul_assoc ((2 - α) / c), ← mul_assoc (2 * t / c), div_mul_div_comm, div_mul_div_comm]
    ring
  dsimp only [c] at hnorm_expand hinner_expand ⊢
  rw [hnorm_expand, hinner_expand, real_inner_comm (X' t) (X t - xStar),
    real_inner_comm (X' t) (g (X t)), ht_a, ht_a1, ht_a2]
  field_simp [hc]
  ring

/-- Pointwise derivative of `shiftedHigherEnergy` (`t > 0`, `2 * r - α ≠ 0`). -/
theorem hasDerivAt_shiftedHigherEnergy {r α t : ℝ} (hc : 2 * r - α ≠ 0) (ht : 0 < t)
    {f : H → ℝ} {g : H → H} {xStar : H} {X X' : ℝ → H}
    (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : HasDerivAt X (X' t) t)
    (hX' : HasDerivAt X' (-(r / t) • X' t - g (X t)) t) :
    HasDerivAt (shiftedHigherEnergy r α f xStar X X')
      (α * t ^ (α - 1) * (f (X t) - f xStar) -
        (2 * r - α) / 2 * t ^ (α - 1) * ⟪X t - xStar, g (X t)⟫ +
        (α - 2) * (2 * r - α) * (2 * r - 2 * α + 2) / 8 * t ^ (α - 3) * ‖X t - xStar‖ ^ 2) t := by
  have hdE := hasDerivAt_higherDampedEnergy (xStar := xStar) hc ht hf hX hX'
  have hrp : HasDerivAt (fun s : ℝ ↦ (α - 2) * (2 * r - α) * s ^ (α - 2) / 8)
      ((α - 2) * (2 * r - α) * ((α - 2) * t ^ (α - 3)) / 8) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (α - 2)) ((α - 2) * t ^ (α - 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    exact ((hp.const_mul ((α - 2) * (2 * r - α))).div_const 8).congr_deriv (by
      rw [show α - 2 - 1 = α - 3 by ring])
  have hnsq := (hX.sub_const xStar).norm_sq
  refine (hdE.sub (hrp.mul hnsq)).congr_deriv ?_
  rw [real_inner_comm (X' t) (X t - xStar)]
  ring

/-- `shiftedHigherEnergy r α f xStar X X'` is nonincreasing (`AntitoneOn`) on
`[higherTransitionTime r α μ, ∞)` for `r ≥ 3`, `2 < α ≤ 2 * r / 3`, and `μ`-strongly convex `f`
(`μ > 0`). -/
theorem antitoneOn_shiftedHigherEnergy {r α μ : ℝ} (hr : 3 ≤ r) (hα2 : 2 < α)
    (hαr : α ≤ 2 * r / 3) (hμ : 0 < μ) {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f)
    {g : H → H} (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') :
    AntitoneOn (shiftedHigherEnergy r α f xStar X X') (Ici (higherTransitionTime r α μ)) := by
  let tα := higherTransitionTime r α μ
  have hc_pos : 0 < 2 * r - α := by linarith
  have htα_pos : 0 < tα := Real.sqrt_pos.2 (div_pos (mul_pos (sub_pos.2 hα2) hc_pos) (by linarith))
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_diff x).continuousAt
  have hsub_Ici : Ici tα ⊆ Ici 0 := Ici_subset_Ici.2 htα_pos.le
  have hrp_a : ContinuousOn (fun s : ℝ ↦ s ^ α) (Ici tα) :=
    continuousOn_id.rpow_const fun s (hs : tα ≤ s) ↦ Or.inl (htα_pos.trans_le hs).ne'
  have hrp_a2 : ContinuousOn (fun s : ℝ ↦ s ^ (α - 2)) (Ici tα) :=
    continuousOn_id.rpow_const fun s (hs : tα ≤ s) ↦ Or.inl (htα_pos.trans_le hs).ne'
  have hX_c : ContinuousOn X (Ici tα) := hsol.continuousOn_pos.mono hsub_Ici
  have hV_c : ContinuousOn X' (Ici tα) := hsol.continuousOn_vel.mono hsub_Ici
  have hanch_c : ContinuousOn (higherDampedAnchor r α xStar X X') (Ici tα) :=
    (hX_c.add (((continuousOn_const.mul continuousOn_id).div_const (2 * r - α)).smul hV_c)).sub
      continuousOn_const
  have hcont : ContinuousOn (shiftedHigherEnergy r α f xStar X X') (Ici tα) :=
    ((hrp_a.mul ((hf_cont.comp_continuousOn hX_c).sub continuousOn_const)).add
      (((continuousOn_const.mul hrp_a2).div_const 8).mul (hanch_c.norm.pow 2))).sub
      (((continuousOn_const.mul hrp_a2).div_const 8).mul
        ((hX_c.sub continuousOn_const).norm.pow 2))
  have hderiv : ∀ t > tα, HasDerivAt (shiftedHigherEnergy r α f xStar X X')
      (α * t ^ (α - 1) * (f (X t) - f xStar) -
        (2 * r - α) / 2 * t ^ (α - 1) * ⟪X t - xStar, g (X t)⟫ +
        (α - 2) * (2 * r - α) * (2 * r - 2 * α + 2) / 8 * t ^ (α - 3) * ‖X t - xStar‖ ^ 2) t :=
    fun t ht ↦ hasDerivAt_shiftedHigherEnergy hc_pos.ne' (htα_pos.trans ht) (hf_diff (X t))
      (hsol.hasDerivAt_pos (htα_pos.trans ht)) (hsol.hasDerivAt_vel (htα_pos.trans ht))
  refine antitoneOn_of_deriv_nonpos (convex_Ici tα) hcont ?_ ?_
  · rw [interior_Ici]
    exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    have ht_pos : 0 < t := htα_pos.trans ht
    rw [(hderiv t ht).deriv]
    have hsc_ineq := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_diff (X t)) xStar
    have hcomm : ⟪g (X t), xStar - X t⟫ = -⟪X t - xStar, g (X t)⟫ := by
      rw [real_inner_comm, show xStar - X t = -(X t - xStar) by abel, inner_neg_left]
    rw [norm_sub_rev] at hsc_ineq
    have hin : f (X t) - f xStar + μ / 2 * ‖X t - xStar‖ ^ 2 ≤ ⟪X t - xStar, g (X t)⟫ := by
      linarith
    have hgap : 0 ≤ f (X t) - f xStar := sub_nonneg.2 (hmin (mem_univ (X t)))
    have hmul_in := mul_le_mul_of_nonneg_left hin
      (mul_nonneg (div_nonneg hc_pos.le zero_le_two) (Real.rpow_nonneg ht_pos.le (α - 1)))
    have hcoef_f : α - (2 * r - α) / 2 ≤ 0 := by linarith
    have hf_term : (α - (2 * r - α) / 2) * t ^ (α - 1) * (f (X t) - f xStar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hcoef_f (Real.rpow_nonneg ht_pos.le _)) hgap
    have ht_a1 : t ^ (α - 1) = t ^ (α - 3) * t ^ 2 := by
      have h1 : t ^ (α - 2) = t ^ (α - 3) * t := by
        rw [show α - 2 = (α - 3) + 1 by ring, Real.rpow_add_one ht_pos.ne']
      rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add_one ht_pos.ne', h1]; ring
    have htα_sq : (α - 2) * (2 * r - α) ≤ 2 * μ * t ^ 2 := by
      have hsq : tα ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htα_pos.le ht.le 2
      have htα2 : tα ^ 2 = (α - 2) * (2 * r - α) / (2 * μ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hc_pos.le) (by linarith))
      rw [htα2, div_le_iff₀ (by linarith : 0 < 2 * μ)] at hsq
      linarith
    have hcoef_norm : (α - 2) * (2 * r - α) * (2 * r - 2 * α + 2) / 8 -
        (2 * r - α) / 4 * (μ * t ^ 2) ≤ 0 := by
      have h1 : (α - 2) * (2 * r - α) * (2 * r - 2 * α + 2) ≤ (α - 2) * (2 * r - α) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hα2.le) hc_pos.le]
      have h2 : (α - 2) * (2 * r - α) ^ 2 ≤ (2 * r - α) * (2 * μ * t ^ 2) := by nlinarith
      linarith
    have hnorm_term : ((α - 2) * (2 * r - α) * (2 * r - 2 * α + 2) / 8 -
        (2 * r - α) / 4 * (μ * t ^ 2)) * (t ^ (α - 3) * ‖X t - xStar‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_norm
        (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sq_nonneg _))
    rw [ht_a1] at hmul_in hf_term ⊢
    linarith

/-- Threshold energy bound at `t_α = higherTransitionTime r α μ` (`r ≥ 3`, `2 < α ≤ 2 * r / 3`):
`higherDampedEnergy r α f xStar X X' t_α ≤ 2 * (r - 1)^2 * t_α^(α - 2) * ‖x₀ - xStar‖^2`. -/
theorem higherDampedEnergy_transition_le {r α μ : ℝ} (hr : 3 ≤ r) (hα2 : 2 < α)
    (hαr : α ≤ 2 * r / 3) (hμ : 0 < μ) {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f)
    {g : H → H} (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') :
    higherDampedEnergy r α f xStar X X' (higherTransitionTime r α μ) ≤
      2 * (r - 1) ^ 2 * (higherTransitionTime r α μ) ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hf_conv : ConvexOn ℝ univ f := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := g) fun x y ↦ ?_
    have hsc := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_diff x) y
    linarith [mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg ‖y - x‖)]
  let tα := higherTransitionTime r α μ
  let c := 2 * r - α
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have htα_pos : 0 < tα := Real.sqrt_pos.2 (div_pos (mul_pos (sub_pos.2 hα2) hc_pos) (by linarith))
  have htα2 : μ * tα ^ 2 = (α - 2) * c / 2 := by
    dsimp [tα, higherTransitionTime]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hc_pos.le) (by linarith))]
    field_simp [hμ.ne']
  have hobj := sub_min_le_of_three_le hr hf_conv hf_diff hmin hsol htα_pos
  have hanch2 := norm_dampedAnchor_sq_le_of_three_le hr hf_conv hf_diff hmin hsol htα_pos.le
  have hquad := hf_sc.half_mul_norm_sub_sq_le_of_isMin hmin (X tα)
  have hy_sq : ‖X tα - xStar‖ ^ 2 ≤ 2 * (r - 1) ^ 2 / ((α - 2) * c) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 : μ * ‖X tα - xStar‖ ^ 2 ≤ (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / tα ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hquad zero_le_two
      have h3 := mul_le_mul_of_nonneg_left hobj zero_le_two
      have hrhs : 2 * ((r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * tα ^ 2)) =
          (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / tα ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg tα)
    have hlhs : tα ^ 2 * (μ * ‖X tα - xStar‖ ^ 2) =
        ((α - 2) * c / 2) * ‖X tα - xStar‖ ^ 2 := by
      calc tα ^ 2 * (μ * ‖X tα - xStar‖ ^ 2) = (μ * tα ^ 2) * ‖X tα - xStar‖ ^ 2 := by ring
        _ = ((α - 2) * c / 2) * ‖X tα - xStar‖ ^ 2 := by rw [htα2]
    have hrhs : tα ^ 2 * ((r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / tα ^ 2) =
        (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by field_simp [htα_pos.ne']
    rw [hlhs, hrhs] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sub_pos.2 hα2) hc_pos)]
    linarith
  have hdecomp : higherDampedAnchor r α xStar X X' tα =
      (2 * (r - 1) / c) • dampedAnchor r xStar X X' tα -
        ((α - 2) / c) • (X tα - xStar) := by
    rw [higherDampedAnchor_def, dampedAnchor_def]
    have hr1 : r - 1 ≠ 0 := by linarith
    have hc1 : (2 * (r - 1) / c) - (α - 2) / c = 1 := by
      rw [← sub_div, div_eq_one_iff_eq hc_pos.ne']; dsimp [c]; ring
    have hc2 : (2 * (r - 1) / c) * (tα / (r - 1)) = 2 * tα / c := by
      field_simp [hc_pos.ne', hr1]
    have hrew : X tα + (tα / (r - 1)) • X' tα - xStar =
        (X tα - xStar) + (tα / (r - 1)) • X' tα := by abel
    rw [hrew, smul_add, smul_smul, hc2]
    have hdiff_smul : (2 * (r - 1) / c) • (X tα - xStar) - ((α - 2) / c) • (X tα - xStar) =
        X tα - xStar := by rw [← sub_smul, hc1, one_smul]
    calc X tα + (2 * tα / c) • X' tα - xStar
        = (X tα - xStar) + (2 * tα / c) • X' tα := by abel
      _ = ((2 * (r - 1) / c) • (X tα - xStar) - ((α - 2) / c) • (X tα - xStar)) +
            (2 * tα / c) • X' tα := by rw [hdiff_smul]
      _ = (2 * (r - 1) / c) • (X tα - xStar) + (2 * tα / c) • X' tα -
            ((α - 2) / c) • (X tα - xStar) := by abel
  have hanch_bound : c ^ 2 / 8 * ‖higherDampedAnchor r α xStar X X' tα‖ ^ 2 ≤
      (3 / 2 : ℝ) * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    rw [hdecomp]
    set u := (2 * (r - 1) / c) • dampedAnchor r xStar X X' tα
    set v := ((α - 2) / c) • (X tα - xStar)
    have htri : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
    have hu_sq : c ^ 2 / 8 * (2 * ‖u‖ ^ 2) ≤ (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hc_pos.le), mul_pow]
      have hcoef : c ^ 2 / 8 * (2 * (2 * (r - 1) / c) ^ 2) = (r - 1) ^ 2 := by
        field_simp [hc_pos.ne']; ring
      calc c ^ 2 / 8 * (2 * ((2 * (r - 1) / c) ^ 2 * ‖dampedAnchor r xStar X X' tα‖ ^ 2))
          = (c ^ 2 / 8 * (2 * (2 * (r - 1) / c) ^ 2)) * ‖dampedAnchor r xStar X X' tα‖ ^ 2 := by
            ring
        _ = (r - 1) ^ 2 * ‖dampedAnchor r xStar X X' tα‖ ^ 2 := by rw [hcoef]
        _ ≤ (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hanch2 (sq_nonneg _)
    have hv_sq : c ^ 2 / 8 * (2 * ‖v‖ ^ 2) ≤ (1 / 2 : ℝ) * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hc_pos.le), mul_pow]
      have hcoef : c ^ 2 / 8 * (2 * ((α - 2) / c) ^ 2) = (α - 2) ^ 2 / 4 := by
        field_simp [hc_pos.ne']; ring
      have hstep : (α - 2) ^ 2 / 4 * (2 * (r - 1) ^ 2 / ((α - 2) * c)) =
          ((α - 2) / (2 * c)) * (r - 1) ^ 2 := by
        field_simp [(sub_pos.2 hα2).ne', hc_pos.ne']; ring
      have hratio : (α - 2) / (2 * c) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        dsimp [c]; linarith
      calc c ^ 2 / 8 * (2 * (((α - 2) / c) ^ 2 * ‖X tα - xStar‖ ^ 2))
          = (c ^ 2 / 8 * (2 * ((α - 2) / c) ^ 2)) * ‖X tα - xStar‖ ^ 2 := by ring
        _ = (α - 2) ^ 2 / 4 * ‖X tα - xStar‖ ^ 2 := by rw [hcoef]
        _ ≤ (α - 2) ^ 2 / 4 * (2 * (r - 1) ^ 2 / ((α - 2) * c) * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy_sq (by positivity)
        _ = ((α - 2) / (2 * c)) * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
            rw [← mul_assoc, hstep]
        _ ≤ (1 / 2 : ℝ) * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) (sq_nonneg _)
    have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ c ^ 2 / 8)
    linarith
  have hterm1 : tα ^ α * (f (X tα) - f xStar) ≤
      (1 / 2 : ℝ) * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hobj (Real.rpow_nonneg htα_pos.le α)
    have hpow : tα ^ α / (2 * tα ^ 2) = (1 / 2 : ℝ) * tα ^ (α - 2) := by
      have ha : tα ^ α = tα ^ (α - 2) * tα ^ 2 := by
        rw [← Real.rpow_natCast tα 2, ← Real.rpow_add htα_pos]
        congr 1; push_cast; ring
      rw [ha]; field_simp [htα_pos.ne']
    calc tα ^ α * (f (X tα) - f xStar)
        ≤ tα ^ α * ((r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * tα ^ 2)) := h1
      _ = (r - 1) ^ 2 * (tα ^ α / (2 * tα ^ 2)) * ‖x₀ - xStar‖ ^ 2 := by ring
      _ = (1 / 2 : ℝ) * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 := by rw [hpow]; ring
  have hterm2 : c ^ 2 * tα ^ (α - 2) / 8 * ‖higherDampedAnchor r α xStar X X' tα‖ ^ 2 ≤
      (3 / 2 : ℝ) * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hanch_bound (Real.rpow_nonneg htα_pos.le (α - 2))
    linarith [show tα ^ (α - 2) * (c ^ 2 / 8 * ‖higherDampedAnchor r α xStar X X' tα‖ ^ 2) =
      c ^ 2 * tα ^ (α - 2) / 8 * ‖higherDampedAnchor r α xStar X X' tα‖ ^ 2 by ring,
      show tα ^ (α - 2) * ((3 / 2 : ℝ) * (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2) =
      (3 / 2 : ℝ) * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 by ring]
  rw [higherDampedEnergy_def]
  change tα ^ α * (f (X tα) - f xStar) +
      c ^ 2 * tα ^ (α - 2) / 8 * ‖higherDampedAnchor r α xStar X X' tα‖ ^ 2 ≤
    2 * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2
  linarith

private lemma bootstrap_higher_rate_step_lt {r α₀ α C₀ μ : ℝ} (hr : 3 ≤ r) (hα2 : 2 < α)
    (hαr : α ≤ 2 * r / 3) (hC₀ : 0 ≤ C₀) (hμ : 0 < μ)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t)
    (httα : t < higherTransitionTime r α μ) :
    f (X t) - f xStar ≤
      higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α - 2) / 2) * t ^ α) := by
  have hf_conv : ConvexOn ℝ univ f := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := g) fun x y ↦ ?_
    have hsc := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_diff x) y
    linarith [mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg ‖y - x‖)]
  let c := 2 * r - α
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let κ := (α - 2) * c / 2
  have hκ_pos : 0 < κ := div_pos (mul_pos (sub_pos.2 hα2) hc_pos) zero_lt_two
  let tα := higherTransitionTime r α μ
  have htα_eq : tα = Real.sqrt (κ / μ) := by
    dsimp [tα, higherTransitionTime, κ, c]; rw [div_div]
  have htα_rpow : tα ^ (α - 2) = κ ^ ((α - 2) / 2) * μ ^ (-(α - 2) / 2) := by
    rw [htα_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hκ_pos.le hμ.le),
      div_eq_mul_inv, Real.mul_rpow hκ_pos.le (inv_nonneg.2 hμ.le),
      Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le,
      show 1 / 2 * (α - 2) = (α - 2) / 2 by ring, neg_div]
  have hbase := sub_min_le_of_three_le hr hf_conv hf_diff hmin hsol ht
  have hpow_le : t ^ (α - 2) ≤ tα ^ (α - 2) :=
    Real.rpow_le_rpow ht.le httα.le (sub_pos.2 hα2).le
  have ht_split : t ^ α = t ^ 2 * t ^ (α - 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1; push_cast; ring
  have hdiv_le : 1 / t ^ 2 ≤ tα ^ (α - 2) / t ^ α := by
    rw [div_le_div_iff₀ (pow_pos ht 2) (Real.rpow_pos_of_pos ht α), one_mul, ht_split, mul_comm]
    exact mul_le_mul_of_nonneg_right hpow_le (pow_nonneg ht.le 2)
  have hsmall_c : (r - 1) ^ 2 / 2 * κ ^ ((α - 2) / 2) ≤ higherStepConst r α₀ α C₀ := by
    rw [higherStepConst_def]
    change (r - 1) ^ 2 / 2 * κ ^ ((α - 2) / 2) ≤
      2 * (r - 1) ^ 2 * κ ^ ((α - 2) / 2) + C₀ / 2 * κ ^ ((α - α₀) / 2)
    have h1 : 0 ≤ (r - 1) ^ 2 * κ ^ ((α - 2) / 2) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hκ_pos.le _)
    have h2 : 0 ≤ C₀ / 2 * κ ^ ((α - α₀) / 2) :=
      mul_nonneg (div_nonneg hC₀ zero_le_two) (Real.rpow_nonneg hκ_pos.le _)
    linarith
  have hrewrite : tα ^ (α - 2) / t ^ α =
      κ ^ ((α - 2) / 2) / (μ ^ ((α - 2) / 2) * t ^ α) := by
    rw [htα_rpow, show -(α - 2) / 2 = -((α - 2) / 2) by ring, Real.rpow_neg hμ.le]
    ring
  calc f (X t) - f xStar
      ≤ ((r - 1) ^ 2 / 2 * ‖x₀ - xStar‖ ^ 2) * (1 / t ^ 2) := by
          linarith [show (r - 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (2 * t ^ 2) =
            ((r - 1) ^ 2 / 2 * ‖x₀ - xStar‖ ^ 2) * (1 / t ^ 2) by ring]
    _ ≤ ((r - 1) ^ 2 / 2 * ‖x₀ - xStar‖ ^ 2) * (tα ^ (α - 2) / t ^ α) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = ((r - 1) ^ 2 / 2 * κ ^ ((α - 2) / 2)) * ‖x₀ - xStar‖ ^ 2 /
          (μ ^ ((α - 2) / 2) * t ^ α) := by rw [hrewrite]; ring
    _ ≤ higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α - 2) / 2) * t ^ α) := by
          gcongr

private lemma bootstrap_higher_rate_step {r α₀ α C₀ μ : ℝ} (hr : 3 ≤ r) (hα₀2 : 2 ≤ α₀)
    (hlt : α₀ < α) (hle1 : α ≤ α₀ + 1) (hαr : α ≤ 2 * r / 3) (hC₀ : 0 ≤ C₀) (hμ : 0 < μ)
    {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f) {g : H → H}
    (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X')
    (hprev : ∀ s : ℝ, 0 < s →
      f (X s) - f xStar ≤ C₀ * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α₀ - 2) / 2) * s ^ α₀))
    {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤
      higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α - 2) / 2) * t ^ α) := by
  have hα2 : 2 < α := hα₀2.trans_lt hlt
  let c := 2 * r - α
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let κ := (α - 2) * c / 2
  have hκ_pos : 0 < κ := div_pos (mul_pos (sub_pos.2 hα2) hc_pos) zero_lt_two
  let tα := higherTransitionTime r α μ
  have htα_eq : tα = Real.sqrt (κ / μ) := by
    dsimp [tα, higherTransitionTime, κ, c]; rw [div_div]
  have htα_pos : 0 < tα := by rw [htα_eq]; exact Real.sqrt_pos.2 (div_pos hκ_pos hμ)
  have htα_rpow : ∀ β : ℝ, tα ^ β = κ ^ (β / 2) * μ ^ (-β / 2) := fun β ↦ by
    rw [htα_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hκ_pos.le hμ.le),
      div_eq_mul_inv, Real.mul_rpow hκ_pos.le (inv_nonneg.2 hμ.le),
      Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le,
      show 1 / 2 * β = β / 2 by ring, neg_div]
  rcases lt_or_ge t tα with httα | htαt
  · exact bootstrap_higher_rate_step_lt hr hα2 hαr hC₀ hμ hf_sc hf_diff hmin hsol ht httα
  · -- Large-time regime `t ≥ t_α`:
    have hant := antitoneOn_shiftedHigherEnergy hr hα2 hαr hμ hf_sc hf_diff hmin hsol
      (le_rfl : tα ∈ Ici tα) htαt htαt
    rw [shiftedHigherEnergy_def, shiftedHigherEnergy_def] at hant
    have hEn_tα := higherDampedEnergy_transition_le hr hα2 hαr hμ hf_sc hf_diff hmin hsol
    have hdrop_tα : 0 ≤ (α - 2) * c * tα ^ (α - 2) / 8 * ‖X tα - xStar‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hc_pos.le)
        (Real.rpow_nonneg htα_pos.le _)) (by norm_num)) (sq_nonneg _)
    have hquad_t := hf_sc.half_mul_norm_sub_sq_le_of_isMin hmin (X t)
    have hshift_term : (α - 2) * c * t ^ (α - 2) / 8 * ‖X t - xStar‖ ^ 2 ≤
        (κ / (2 * μ)) * t ^ (α - 2) * (f (X t) - f xStar) := by
      have h1 : ‖X t - xStar‖ ^ 2 ≤ 2 / μ * (f (X t) - f xStar) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1
        (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hc_pos.le)
          (Real.rpow_nonneg ht.le _)) (by norm_num) : 0 ≤ (α - 2) * c * t ^ (α - 2) / 8)
      refine h2.trans_eq ?_
      dsimp [κ]; field_simp [hμ.ne']; ring
    have hprev_t := hprev t ht
    let β := α₀ + 2 - α
    have hβ_pos : 0 ≤ β := by dsimp [β]; linarith
    have ht_pow_ratio : t ^ (α - 2) / t ^ α₀ ≤ tα ^ (-β) := by
      have heq_t : t ^ (α - 2) / t ^ α₀ = t ^ (-β) := by
        rw [← Real.rpow_sub ht]; congr 1; dsimp [β]; ring
      rw [heq_t, Real.rpow_neg ht.le, Real.rpow_neg htα_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos htα_pos β) (Real.rpow_le_rpow htα_pos.le htαt hβ_pos)
    have htail_bound : (κ / (2 * μ)) * t ^ (α - 2) * (f (X t) - f xStar) ≤
        (C₀ / 2 * κ ^ ((α - α₀) / 2)) * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hprev_t
        (mul_nonneg (div_nonneg hκ_pos.le (mul_nonneg zero_le_two hμ.le))
          (Real.rpow_nonneg ht.le (α - 2)))
      have hrew1 : (κ / (2 * μ)) * t ^ (α - 2) *
          (C₀ * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α₀ - 2) / 2) * t ^ α₀)) =
          (C₀ / 2 * ‖x₀ - xStar‖ ^ 2 * (κ / (μ * μ ^ ((α₀ - 2) / 2)))) *
            (t ^ (α - 2) / t ^ α₀) := by ring
      have h2 : (C₀ / 2 * ‖x₀ - xStar‖ ^ 2 * (κ / (μ * μ ^ ((α₀ - 2) / 2)))) *
          (t ^ (α - 2) / t ^ α₀) ≤
          (C₀ / 2 * ‖x₀ - xStar‖ ^ 2 * (κ / (μ * μ ^ ((α₀ - 2) / 2)))) * tα ^ (-β) :=
        mul_le_mul_of_nonneg_left ht_pow_ratio (by positivity)
      have halg_pow : (κ / (μ * μ ^ ((α₀ - 2) / 2))) * tα ^ (-β) =
          κ ^ ((α - α₀) / 2) / μ ^ ((α - 2) / 2) := by
        rw [htα_rpow (-β)]
        have hκ_combine : κ * κ ^ (-β / 2) = κ ^ ((α - α₀) / 2) := by
          calc κ * κ ^ (-β / 2) = κ ^ (1 : ℝ) * κ ^ (-β / 2) := by rw [Real.rpow_one]
            _ = κ ^ (1 + -β / 2) := (Real.rpow_add hκ_pos _ _).symm
            _ = κ ^ ((α - α₀) / 2) := by congr 1; dsimp [β]; ring
        have hμ_combine : μ ^ (-(-β) / 2) / (μ * μ ^ ((α₀ - 2) / 2)) = 1 / μ ^ ((α - 2) / 2) := by
          have hm1 : μ * μ ^ ((α₀ - 2) / 2) = μ ^ (1 + (α₀ - 2) / 2) := by
            calc μ * μ ^ ((α₀ - 2) / 2) = μ ^ (1 : ℝ) * μ ^ ((α₀ - 2) / 2) := by rw [Real.rpow_one]
              _ = μ ^ (1 + (α₀ - 2) / 2) := (Real.rpow_add hμ _ _).symm
          rw [hm1, ← Real.rpow_sub hμ, one_div, ← Real.rpow_neg hμ.le]
          congr 1; dsimp [β]; ring
        calc (κ / (μ * μ ^ ((α₀ - 2) / 2))) * (κ ^ (-β / 2) * μ ^ (-(-β) / 2))
            = (κ * κ ^ (-β / 2)) * (μ ^ (-(-β) / 2) / (μ * μ ^ ((α₀ - 2) / 2))) := by ring
          _ = κ ^ ((α - α₀) / 2) / μ ^ ((α - 2) / 2) := by rw [hκ_combine, hμ_combine]; ring
      exact h1.trans (by rw [hrew1]; exact h2.trans_eq (by
        calc (C₀ / 2 * ‖x₀ - xStar‖ ^ 2 * (κ / (μ * μ ^ ((α₀ - 2) / 2)))) * tα ^ (-β)
            = C₀ / 2 * ‖x₀ - xStar‖ ^ 2 * ((κ / (μ * μ ^ ((α₀ - 2) / 2))) * tα ^ (-β)) := by ring
          _ = (C₀ / 2 * κ ^ ((α - α₀) / 2)) * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) := by
              rw [halg_pow]; ring))
    have hhead_eq : 2 * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 =
        (2 * (r - 1) ^ 2 * κ ^ ((α - 2) / 2)) * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) := by
      rw [htα_rpow (α - 2), show -(α - 2) / 2 = -((α - 2) / 2) by ring, Real.rpow_neg hμ.le]
      ring
    have hE_tot : higherDampedEnergy r α f xStar X X' t ≤
        higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) := by
      have h1 : higherDampedEnergy r α f xStar X X' t ≤
          higherDampedEnergy r α f xStar X X' tα +
            (α - 2) * c * t ^ (α - 2) / 8 * ‖X t - xStar‖ ^ 2 := by
        dsimp [c, tα] at hant hdrop_tα ⊢; linarith
      have h2 : higherDampedEnergy r α f xStar X X' t ≤
          2 * (r - 1) ^ 2 * tα ^ (α - 2) * ‖x₀ - xStar‖ ^ 2 +
            (κ / (2 * μ)) * t ^ (α - 2) * (f (X t) - f xStar) :=
        h1.trans (add_le_add hEn_tα hshift_term)
      rw [hhead_eq] at h2
      refine h2.trans (le_trans (add_le_add le_rfl htail_bound) ?_)
      rw [higherStepConst_def]
      change (2 * (r - 1) ^ 2 * κ ^ ((α - 2) / 2)) * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) +
          (C₀ / 2 * κ ^ ((α - α₀) / 2)) * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) ≤
        (2 * (r - 1) ^ 2 * κ ^ ((α - 2) / 2) + C₀ / 2 * κ ^ ((α - α₀) / 2)) *
          ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2)
      ring_nf; exact le_rfl
    have hanch_nn : 0 ≤ (2 * r - α) ^ 2 * t ^ (α - 2) / 8 *
        ‖higherDampedAnchor r α xStar X X' t‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _)) (by norm_num))
        (sq_nonneg _)
    have hta_le : t ^ α * (f (X t) - f xStar) ≤
        higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2) := by
      rw [higherDampedEnergy_def] at hE_tot; linarith
    have htα_pos' : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    have hμ_pos' : 0 < μ ^ ((α - 2) / 2) := Real.rpow_pos_of_pos hμ _
    rw [le_div_iff₀ (mul_pos hμ_pos' htα_pos')]
    have hm := mul_le_mul_of_nonneg_left hta_le hμ_pos'.le
    have hrhs : μ ^ ((α - 2) / 2) *
        (higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 / μ ^ ((α - 2) / 2)) =
        higherStepConst r α₀ α C₀ * ‖x₀ - xStar‖ ^ 2 := mul_div_cancel₀ _ hμ_pos'.ne'
    rw [hrhs] at hm
    linarith [show μ ^ ((α - 2) / 2) * (t ^ α * (f (X t) - f xStar)) =
      (f (X t) - f xStar) * (μ ^ ((α - 2) / 2) * t ^ α) by ring]

/-- Higher-order polynomial convergence rate for `μ`-strongly convex objectives (`μ > 0`):
for any `r ≥ 3` and `2 ≤ α ≤ 2 * r / 3`, along any solution `(X, X')` of
`X''(t) + (r / t) • X'(t) + ∇f(X(t)) = 0`, for every `t > 0`,
`f(X(t)) - f(xStar) ≤ higherOrderRateConst r α * ‖x₀ - xStar‖^2 / (μ^((α - 2) / 2) * t^α)`. -/
theorem sub_min_le_higherOrder_of_strongConvexOn {r α μ : ℝ} (hr : 3 ≤ r) (hα2 : 2 ≤ α)
    (hαr : α ≤ 2 * r / 3) (hμ : 0 < μ) {f : H → ℝ} (hf_sc : StrongConvexOn univ μ f)
    {g : H → H} (hf_diff : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {X X' : ℝ → H}
    (hsol : IsSingularDampedGradSol r g x₀ X X') {t : ℝ} (ht : 0 < t) :
    f (X t) - f xStar ≤
      higherOrderRateConst r α * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α - 2) / 2) * t ^ α) := by
  have hf_conv : ConvexOn ℝ univ f := by
    refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := g) fun x y ↦ ?_
    have hsc := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_diff x) y
    linarith [mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg ‖y - x‖)]
  rw [higherOrderRateConst_def]
  set N := Nat.ceil (α - 2)
  by_cases hN : N = 0
  · simp only [hN, ↓reduceIte]
    have hα_eq : α = 2 := le_antisymm (by linarith [Nat.ceil_eq_zero.1 hN]) hα2
    subst hα_eq
    refine (sub_min_le_of_three_le hr hf_conv hf_diff hmin hsol ht).trans_eq ?_
    simp only [sub_self, zero_div, Real.rpow_zero, one_mul, Real.rpow_ofNat]
    ring
  · simp only [hN, ↓reduceIte]
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have hα_gt : 2 < α := by
      by_contra hle
      exact hN (Nat.ceil_eq_zero.2 (by linarith))
    set δ := (α - 2) / (N : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hα_gt) hN_pos
    have hδ_le1 : δ ≤ 1 := (div_le_one hN_pos).2 (Nat.le_ceil (α - 2))
    have hind : ∀ k ≤ N,
        (0 ≤ higherBootstrapSeq r δ k) ∧
        ∀ s : ℝ, 0 < s →
          f (X s) - f xStar ≤
            higherBootstrapSeq r δ k * ‖x₀ - xStar‖ ^ 2 /
              (μ ^ (((2 + (k : ℝ) * δ) - 2) / 2) * s ^ (2 + (k : ℝ) * δ)) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨by change 0 ≤ (r - 1) ^ 2 / 2; positivity, fun s hs ↦ ?_⟩
        refine (sub_min_le_of_three_le hr hf_conv hf_diff hmin hsol hs).trans_eq ?_
        simp only [higherBootstrapSeq, Nat.cast_zero, zero_mul, add_zero, sub_self, zero_div,
          Real.rpow_zero, one_mul, Real.rpow_ofNat]
        ring
      | succ m ih =>
        obtain ⟨hCm_nn, hprev_m⟩ := ih (Nat.le_of_succ_le hk)
        set α₀ := 2 + (m : ℝ) * δ
        set α₁ := 2 + ((m + 1 : ℕ) : ℝ) * δ
        have hα₀2 : 2 ≤ α₀ := by
          dsimp [α₀]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hδ_pos.le]
        have hlt : α₀ < α₁ := by dsimp [α₀, α₁]; push_cast; linarith
        have hle1 : α₁ ≤ α₀ + 1 := by dsimp [α₀, α₁]; push_cast; linarith
        have hα₁_le : α₁ ≤ 2 * r / 3 := by
          have hle_N : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hk
          have hmul := mul_le_mul_of_nonneg_right hle_N hδ_pos.le
          have hNδ : (N : ℝ) * δ = α - 2 := mul_div_cancel₀ _ hN_pos.ne'
          dsimp [α₁]
          linarith
        have hC₁_nn : 0 ≤ higherBootstrapSeq r δ (m + 1) := by
          change 0 ≤ higherStepConst r α₀ α₁ (higherBootstrapSeq r δ m)
          rw [higherStepConst_def]
          have hκ : 0 ≤ (α₁ - 2) * (2 * r - α₁) / 2 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two
          exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hκ _))
            (mul_nonneg (div_nonneg hCm_nn zero_le_two) (Real.rpow_nonneg hκ _))
        refine ⟨hC₁_nn, fun s hs ↦ ?_⟩
        exact bootstrap_higher_rate_step hr hα₀2 hlt hle1 hα₁_le hCm_nn hμ hf_sc hf_diff
          hmin hsol hprev_m hs
    have hfinal := (hind N le_rfl).2 t ht
    have hN_eq : 2 + (N : ℝ) * δ = α := by
      dsimp [δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
    rwa [hN_eq] at hfinal

/-- Canonical flow `singularDampedFlow r g x₀` satisfies the `O(μ^{-(α - 2) / 2} t^{-α})` bound for
any `f ∈ S_{μ, L}(H)` (`0 < μ`, `0 ≤ L`), `r ≥ 3`, and `2 ≤ α ≤ 2 * r / 3`. -/
theorem sub_min_singularDampedFlow_higherOrder_le [CompleteSpace H] {r α μ L : ℝ} (hr : 3 ≤ r)
    (hα2 : 2 ≤ α) (hαr : α ≤ 2 * r / 3) (hμ : 0 < μ) {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) {g : H → H} (hsm : TauCeti.HasLipschitzGrad L f g)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) {t : ℝ} (ht : 0 < t) :
    f (singularDampedFlow r g x₀ t) - f xStar ≤
      higherOrderRateConst r α * ‖x₀ - xStar‖ ^ 2 / (μ ^ ((α - 2) / 2) * t ^ α) :=
  sub_min_le_higherOrder_of_strongConvexOn hr hα2 hαr hμ hf_sc hsm.hasFDerivAt hmin
    (isSingularDampedGradSol_singularDampedFlow (by linarith) hsm.nonneg hsm.lipschitz x₀) ht

/-- Concrete non-vacuity witness on any nontrivial complete real Hilbert space `H`: for `r = 9 / 2`
and `α = 3`, `f(x) = ‖x‖^2 / 2` (`μ = L = 1`) achieves cubic decay
`f(X(t)) - f(0) ≤ higherOrderRateConst (9 / 2) 3 * ‖x₀‖^2 / t^3`. -/
theorem exists_nontrivial_higherOrderRate_witness [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (x₀ : H),
      x₀ ≠ 0 ∧ StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
        ∀ t : ℝ, 0 < t →
          f (singularDampedFlow (9 / 2) g x₀ t) - f 0 ≤
            higherOrderRateConst (9 / 2) 3 * ‖x₀‖ ^ 2 / t ^ 3 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g : H → H := id
  have hsm : TauCeti.HasLipschitzGrad 1 f g := TauCeti.hasLipschitzGrad_half_norm_sq
  have hsc : StrongConvexOn univ 1 f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    have hpar : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      have ha2 : a ^ 2 + a * b = a * (a + b) := by ring
      have hb2 : b ^ 2 + a * b = b * (a + b) := by ring
      calc (a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫)) + (b * ‖y‖) ^ 2 +
            a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2)
          = (a ^ 2 + a * b) * ‖x‖ ^ 2 + (b ^ 2 + a * b) * ‖y‖ ^ 2 := by ring
        _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by rw [ha2, hb2, hab, mul_one, mul_one]
    linarith
  have hmin : IsMinOn f univ 0 := fun x _ ↦ by
    change ‖(0 : H)‖ ^ 2 / 2 ≤ ‖x‖ ^ 2 / 2
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]
    positivity
  refine ⟨f, g, x₀, hx₀, hsc, hsm, hmin, fun t ht ↦ ?_⟩
  have h := sub_min_singularDampedFlow_higherOrder_le (r := 9 / 2) (α := 3) (μ := 1) (L := 1)
    (x₀ := x₀) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hsc hsm hmin ht
  refine h.trans_eq ?_
  rw [sub_zero, Real.one_rpow, one_mul, Real.rpow_ofNat]

end HigherOrderProofs

end Optimization

end
