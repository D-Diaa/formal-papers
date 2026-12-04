/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# One-Sided Huber Penalty and Composite Constraint Smoothing

Foundational theory of the scalar one-sided Huber penalty `Optimization.oneSidedHuber` and its
separable Euclidean composite extension `Optimization.sumOneSidedHuber` on
`EuclideanSpace ℝ (Fin J)`:

1. **Scalar one-sided Huber penalty (`Optimization.oneSidedHuber`)**:
   - Piecewise quadratic–linear penalty `ℓ_C(x)` equal to `0` for `x ≤ 0`, `x ^ 2 / 2` for
     `0 < x ≤ C`, and `C * x - C ^ 2 / 2` for `x > C`, with definitional unfolding, branch
     evaluations, nonnegativity, exact zero characterization for `0 < C`, monotonicity in both `x`
     and `C`, and positive-part quadratic bounds.
2. **Differentiability, `1`-smoothness, and convexity**:
   - Global differentiability with clamped derivative `min (max x 0) C`, `1`-Lipschitz derivative,
     supporting tangent lower bound, `1`-smooth quadratic descent upper bound, and global convexity.
3. **Composite penalty on `EuclideanSpace ℝ (Fin J)` (`Optimization.sumOneSidedHuber`)**:
   - Separable sum `L_C(w) = ∑ j : Fin J, oneSidedHuber C (w j)` and gradient field
     `Optimization.gradSumOneSidedHuber`, with Fréchet differentiability, `1`-Lipschitz gradient,
     norm bound `‖∇ L_C(w)‖ ^ 2 ≤ J * C ^ 2`, global convexity, `1`-smooth descent, and the
     Cauchy–Schwarz aggregate constraint-violation bound.
4. **Positive and negative sharpness witnesses**:
   - Active three-regime evaluation witness, composite `EuclideanSpace ℝ (Fin 2)` penalty witness,
     and non-convexity counterexample for negative threshold `C = -1`.

## Main declarations

- `Optimization.oneSidedHuber`, `Optimization.oneSidedHuber_def`,
  `Optimization.oneSidedHuber_of_nonpos`, `Optimization.oneSidedHuber_of_mem_Icc`,
  `Optimization.oneSidedHuber_of_nonneg_of_le`, `Optimization.oneSidedHuber_of_gt`,
  `Optimization.oneSidedHuber_of_pos_of_gt`, `Optimization.oneSidedHuber_zero`,
  `Optimization.oneSidedHuber_zero_left`, `Optimization.oneSidedHuber_self`,
  `Optimization.oneSidedHuber_nonneg`, `Optimization.oneSidedHuber_eq_zero_iff`,
  `Optimization.oneSidedHuber_mono`, `Optimization.oneSidedHuber_mono_const`,
  `Optimization.oneSidedHuber_eq_half_posPart_sq`,
  `Optimization.half_posPart_sq_le_oneSidedHuber`,
  `Optimization.oneSidedHuber_le_half_posPart_sq`, `Optimization.oneSidedHuber_le_sq_div_two`.
- `Optimization.hasDerivAt_oneSidedHuber`, `Optimization.differentiable_oneSidedHuber`,
  `Optimization.deriv_oneSidedHuber`, `Optimization.deriv_oneSidedHuber_nonneg`,
  `Optimization.deriv_oneSidedHuber_le`, `Optimization.abs_deriv_oneSidedHuber_le`,
  `Optimization.deriv_oneSidedHuber_mono`, `Optimization.lipschitzWith_deriv_oneSidedHuber`,
  `Optimization.continuous_oneSidedHuber`, `Optimization.continuous_deriv_oneSidedHuber`,
  `Optimization.oneSidedHuber_tangent_le`, `Optimization.oneSidedHuber_sub_le`,
  `Optimization.convexOn_oneSidedHuber`.
- `Optimization.sumOneSidedHuber`, `Optimization.sumOneSidedHuber_def`,
  `Optimization.sumOneSidedHuber_apply`, `Optimization.sumOneSidedHuber_zero`,
  `Optimization.sumOneSidedHuber_zero_left`, `Optimization.sumOneSidedHuber_nonneg`,
  `Optimization.sumOneSidedHuber_eq_zero_iff`, `Optimization.sumOneSidedHuber_mono`,
  `Optimization.gradSumOneSidedHuber`, `Optimization.gradSumOneSidedHuber_def`,
  `Optimization.gradSumOneSidedHuber_apply`, `Optimization.norm_gradSumOneSidedHuber_sq_le`,
  `Optimization.hasFDerivAt_sumOneSidedHuber`, `Optimization.differentiable_sumOneSidedHuber`,
  `Optimization.lipschitzWith_gradSumOneSidedHuber`,
  `Optimization.continuous_sumOneSidedHuber`, `Optimization.sumOneSidedHuber_tangent_le`,
  `Optimization.convexOn_sumOneSidedHuber`, `Optimization.sumOneSidedHuber_sub_le`,
  `Optimization.sq_sum_posPart_le_two_mul_sumOneSidedHuber`.
- `Optimization.oneSidedHuber_witness_pos`, `Optimization.sumOneSidedHuber_witness_pos`,
  `Optimization.not_convexOn_oneSidedHuber_of_neg`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Scalar one-sided Huber penalty -/

section ScalarHuber

/-- One-sided Huber penalty `ℓ_C(x)` with threshold parameter `C : ℝ`: equal to `0` for `x ≤ 0`,
`x ^ 2 / 2` for `0 < x ≤ C`, and `C * x - C ^ 2 / 2` for `x > C`. -/
noncomputable def oneSidedHuber (C x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ C then x ^ 2 / 2 else C * x - C ^ 2 / 2

/-- Definitional unfolding of `Optimization.oneSidedHuber`. -/
theorem oneSidedHuber_def (C x : ℝ) :
    oneSidedHuber C x =
      if x ≤ 0 then 0 else if x ≤ C then x ^ 2 / 2 else C * x - C ^ 2 / 2 :=
  rfl

/-- Vanishing of `Optimization.oneSidedHuber C x` on the nonpositive half-line `x ≤ 0`. -/
@[simp, grind =]
theorem oneSidedHuber_of_nonpos {C x : ℝ} (hx : x ≤ 0) : oneSidedHuber C x = 0 := by
  rw [oneSidedHuber_def]
  split_ifs
  rfl

/-- Quadratic-regime evaluation of `Optimization.oneSidedHuber C x` on `Set.Icc 0 C`. -/
theorem oneSidedHuber_of_mem_Icc {C x : ℝ} (hx : x ∈ Set.Icc 0 C) :
    oneSidedHuber C x = x ^ 2 / 2 := by
  rw [oneSidedHuber_def]
  split_ifs with h0 hC
  · obtain rfl : x = 0 := le_antisymm h0 hx.1
    norm_num
  · rfl
  · exact absurd hx.2 hC

/-- Quadratic-regime evaluation of `Optimization.oneSidedHuber C x` for `0 ≤ x` and `x ≤ C`. -/
theorem oneSidedHuber_of_nonneg_of_le {C x : ℝ} (hx0 : 0 ≤ x) (hxC : x ≤ C) :
    oneSidedHuber C x = x ^ 2 / 2 :=
  oneSidedHuber_of_mem_Icc ⟨hx0, hxC⟩

/-- Linear-regime evaluation of `Optimization.oneSidedHuber C x` when `0 < x` and `C < x`. -/
theorem oneSidedHuber_of_pos_of_gt {C x : ℝ} (hx0 : 0 < x) (hxC : C < x) :
    oneSidedHuber C x = C * x - C ^ 2 / 2 := by
  rw [oneSidedHuber_def]
  split_ifs <;> linarith

/-- Linear-regime evaluation of `Optimization.oneSidedHuber C x` for `0 ≤ C` and `C < x`. -/
theorem oneSidedHuber_of_gt {C x : ℝ} (hC : 0 ≤ C) (hx : C < x) :
    oneSidedHuber C x = C * x - C ^ 2 / 2 :=
  oneSidedHuber_of_pos_of_gt (hC.trans_lt hx) hx

/-- Evaluation of `Optimization.oneSidedHuber` at `x = 0`. -/
theorem oneSidedHuber_zero (C : ℝ) : oneSidedHuber C 0 = 0 :=
  oneSidedHuber_of_nonpos le_rfl

/-- Evaluation of `Optimization.oneSidedHuber` at threshold `C = 0`. -/
@[simp, grind =]
theorem oneSidedHuber_zero_left (x : ℝ) : oneSidedHuber 0 x = 0 := by
  rcases le_or_gt x 0 with hx | hx
  · exact oneSidedHuber_of_nonpos hx
  · rw [oneSidedHuber_of_gt le_rfl hx]
    ring

/-- Evaluation of `Optimization.oneSidedHuber` at the threshold `x = C` for `0 ≤ C`. -/
theorem oneSidedHuber_self {C : ℝ} (hC : 0 ≤ C) : oneSidedHuber C C = C ^ 2 / 2 :=
  oneSidedHuber_of_mem_Icc ⟨hC, le_rfl⟩

/-- Nonnegativity of `Optimization.oneSidedHuber C x` for `0 ≤ C`. -/
theorem oneSidedHuber_nonneg {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : 0 ≤ oneSidedHuber C x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0]
  · rcases le_or_gt x C with hxC | hxC
    · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC]
      positivity
    · rw [oneSidedHuber_of_gt hC hxC]
      have hmul : C * C ≤ C * x := mul_le_mul_of_nonneg_left hxC.le hC
      nlinarith [sq_nonneg C]

/-- Exact vanishing characterization `oneSidedHuber C x = 0 ↔ x ≤ 0` when `0 < C`. -/
theorem oneSidedHuber_eq_zero_iff {C : ℝ} (hC : 0 < C) (x : ℝ) :
    oneSidedHuber C x = 0 ↔ x ≤ 0 := by
  refine ⟨fun hzero ↦ ?_, oneSidedHuber_of_nonpos⟩
  by_contra hx
  have hx0 : 0 < x := lt_of_not_ge hx
  rcases le_or_gt x C with hxC | hxC
  · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC] at hzero
    have hpos : 0 < x ^ 2 / 2 := by positivity
    linarith
  · rw [oneSidedHuber_of_gt hC.le hxC] at hzero
    have hmul : C * C < C * x := mul_lt_mul_of_pos_left hxC hC
    nlinarith [sq_pos_of_pos hC]

/-- Monotonicity of `Optimization.oneSidedHuber C` on `ℝ` when `0 ≤ C`. -/
theorem oneSidedHuber_mono {C : ℝ} (hC : 0 ≤ C) : Monotone (oneSidedHuber C) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0]
    exact oneSidedHuber_nonneg hC y
  · rcases le_or_gt x C with hxC | hxC
    · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC]
      rcases le_or_gt y C with hyC | hyC
      · rw [oneSidedHuber_of_nonneg_of_le (hx0.le.trans hxy) hyC]
        nlinarith
      · rw [oneSidedHuber_of_gt hC hyC]
        nlinarith
    · rw [oneSidedHuber_of_gt hC hxC, oneSidedHuber_of_gt hC (hxC.trans_le hxy)]
      nlinarith

/-- Monotonicity of `Optimization.oneSidedHuber C x` in the threshold parameter `0 ≤ C₁ ≤ C₂`. -/
theorem oneSidedHuber_mono_const {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (x : ℝ) :
    oneSidedHuber C₁ x ≤ oneSidedHuber C₂ x := by
  have hC₂ : 0 ≤ C₂ := hC₁.trans hC
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0, oneSidedHuber_of_nonpos hx0]
  · rcases le_or_gt x C₁ with hxC₁ | hxC₁
    · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC₁,
        oneSidedHuber_of_nonneg_of_le hx0.le (hxC₁.trans hC)]
    · rw [oneSidedHuber_of_gt hC₁ hxC₁]
      rcases le_or_gt x C₂ with hxC₂ | hxC₂
      · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC₂]
        nlinarith
      · rw [oneSidedHuber_of_gt hC₂ hxC₂]
        nlinarith

/-- Exact positive-part quadratic formula `oneSidedHuber C x = (max x 0) ^ 2 / 2` whenever
`x ≤ C`. -/
theorem oneSidedHuber_eq_half_posPart_sq {C x : ℝ} (hx : x ≤ C) :
    oneSidedHuber C x = (max x 0) ^ 2 / 2 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0, max_eq_right hx0]
    norm_num
  · rw [oneSidedHuber_of_nonneg_of_le hx0.le hx, max_eq_left hx0.le]

/-- Positive-part quadratic lower bound `(max x 0) ^ 2 / 2 ≤ oneSidedHuber C x` whenever `x ≤ C`. -/
theorem half_posPart_sq_le_oneSidedHuber {C x : ℝ} (hx : x ≤ C) :
    (max x 0) ^ 2 / 2 ≤ oneSidedHuber C x :=
  (oneSidedHuber_eq_half_posPart_sq hx).ge

/-- Global positive-part quadratic upper bound `oneSidedHuber C x ≤ (max x 0) ^ 2 / 2` for all
`x : ℝ` when `0 ≤ C`. -/
theorem oneSidedHuber_le_half_posPart_sq {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    oneSidedHuber C x ≤ (max x 0) ^ 2 / 2 := by
  rcases le_or_gt x C with hxC | hxC
  · exact (oneSidedHuber_eq_half_posPart_sq hxC).le
  · rw [oneSidedHuber_of_gt hC hxC, max_eq_left (hC.trans hxC.le)]
    nlinarith

/-- Global quadratic upper bound `oneSidedHuber C x ≤ x ^ 2 / 2` for all `x : ℝ` when `0 ≤ C`. -/
theorem oneSidedHuber_le_sq_div_two {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    oneSidedHuber C x ≤ x ^ 2 / 2 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0]
    positivity
  · refine (oneSidedHuber_le_half_posPart_sq hC x).trans_eq ?_
    rw [max_eq_left hx0.le]

end ScalarHuber

/-! ### Differentiability, `1`-smoothness, and convexity of `oneSidedHuber` -/

section ScalarSmoothness

private lemma hasDerivAt_half_sq (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
  have hsq := ((hasDerivAt_id' x).pow 2).div_const 2
  have hderiv : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / 2 = x := by norm_num
  rwa [hderiv] at hsq

private lemma hasDerivAt_linear_branch (C x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ C * s - C ^ 2 / 2) C x := by
  have hlin := ((hasDerivAt_id' x).const_mul C).sub_const (C ^ 2 / 2)
  simpa only [id_eq, mul_one] using hlin

/-- Global differentiability of `Optimization.oneSidedHuber C` (`0 ≤ C`) with explicit clamped
derivative `min (max x 0) C`. -/
theorem hasDerivAt_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    HasDerivAt (oneSidedHuber C) (min (max x 0) C) x := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · rw [min_eq_right (le_max_right x 0)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall oneSidedHuber_zero_left)
  · rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hd : min (max x 0) C = 0 := by
        rw [max_eq_right hx0.le, min_eq_left hC_pos.le]
      rw [hd]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx0] with s hs
      exact oneSidedHuber_of_nonpos (mem_Iio.1 hs).le
    · have hd : min (max (0 : ℝ) 0) C = 0 := by simp [hC_pos.le]
      rw [hd, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      have hleft : HasDerivWithinAt (oneSidedHuber C) 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
          (fun s hs ↦ oneSidedHuber_of_nonpos (mem_Iic.1 hs)) (oneSidedHuber_zero C)
      have hright : HasDerivWithinAt (oneSidedHuber C) 0 (Ici 0) 0 := by
        have hev : oneSidedHuber C =ᶠ[𝓝[Ici 0] 0] fun s : ℝ ↦ s ^ 2 / 2 := by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds hC_pos)] with s hs0 hsC
          exact oneSidedHuber_of_nonneg_of_le (mem_Ici.1 hs0) (mem_Iio.1 hsC).le
        exact (hasDerivAt_half_sq 0).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by rw [oneSidedHuber_zero C]; norm_num)
      exact hleft.union hright
    · rcases lt_trichotomy x C with hxC | rfl | hxC
      · have hd : min (max x 0) C = x := by
          rw [max_eq_left hx0.le, min_eq_left hxC.le]
        rw [hd]
        refine (hasDerivAt_half_sq x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx0 hxC] with s hs
        exact oneSidedHuber_of_nonneg_of_le hs.1.le hs.2.le
      · have hd : min (max x 0) x = x := by
          rw [max_eq_left hC_pos.le, min_self]
        rw [hd, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
        have hleft : HasDerivWithinAt (oneSidedHuber x) x (Iic x) x := by
          have hev : oneSidedHuber x =ᶠ[𝓝[Iic x] x] fun s : ℝ ↦ s ^ 2 / 2 := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hC_pos),
              self_mem_nhdsWithin] with s hs0 hsx
            exact oneSidedHuber_of_nonneg_of_le (mem_Ioi.1 hs0).le (mem_Iic.1 hsx)
          exact (hasDerivAt_half_sq x).hasDerivWithinAt.congr_of_eventuallyEq hev
            (oneSidedHuber_self hC_pos.le)
        have hright : HasDerivWithinAt (oneSidedHuber x) x (Ici x) x := by
          refine (hasDerivAt_linear_branch x x).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
          · rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hgt
            · rw [oneSidedHuber_self hC_pos.le]
              ring
            · exact oneSidedHuber_of_gt hC_pos.le hgt
          · rw [oneSidedHuber_self hC_pos.le]
            ring
        exact hleft.union hright
      · have hd : min (max x 0) C = C := by
          rw [max_eq_left hx0.le, min_eq_right hxC.le]
        rw [hd]
        refine (hasDerivAt_linear_branch C x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hxC] with s hs
        exact oneSidedHuber_of_gt hC_pos.le (mem_Ioi.1 hs)

/-- Everywhere differentiability of `Optimization.oneSidedHuber C` on `ℝ` when `0 ≤ C`. -/
theorem differentiable_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) :
    Differentiable ℝ (oneSidedHuber C) :=
  fun x ↦ (hasDerivAt_oneSidedHuber hC x).differentiableAt

/-- Closed-form derivative `deriv (oneSidedHuber C) x = min (max x 0) C` for `0 ≤ C`. -/
theorem deriv_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    deriv (oneSidedHuber C) x = min (max x 0) C :=
  (hasDerivAt_oneSidedHuber hC x).deriv

/-- Nonnegativity `0 ≤ deriv (oneSidedHuber C) x` for `0 ≤ C`. -/
theorem deriv_oneSidedHuber_nonneg {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    0 ≤ deriv (oneSidedHuber C) x := by
  rw [deriv_oneSidedHuber hC x]
  exact le_min (le_max_right x 0) hC

/-- Upper bound `deriv (oneSidedHuber C) x ≤ C` for `0 ≤ C`. -/
theorem deriv_oneSidedHuber_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    deriv (oneSidedHuber C) x ≤ C := by
  rw [deriv_oneSidedHuber hC x]
  exact min_le_right _ _

/-- Absolute derivative bound `|deriv (oneSidedHuber C) x| ≤ C` for `0 ≤ C`. -/
theorem abs_deriv_oneSidedHuber_le {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    |deriv (oneSidedHuber C) x| ≤ C := by
  rw [abs_of_nonneg (deriv_oneSidedHuber_nonneg hC x)]
  exact deriv_oneSidedHuber_le hC x

/-- Monotonicity of `deriv (oneSidedHuber C)` on `ℝ` when `0 ≤ C`. -/
theorem deriv_oneSidedHuber_mono {C : ℝ} (hC : 0 ≤ C) :
    Monotone (deriv (oneSidedHuber C)) := by
  intro x y hxy
  rw [deriv_oneSidedHuber hC x, deriv_oneSidedHuber hC y]
  exact min_le_min_right C (max_le_max_right 0 hxy)

/-- Global `1`-Lipschitz continuity of `deriv (oneSidedHuber C)` on `ℝ` when `0 ≤ C`. -/
theorem lipschitzWith_deriv_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) :
    LipschitzWith 1 (deriv (oneSidedHuber C)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    deriv_oneSidedHuber hC x, deriv_oneSidedHuber hC y]
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 (min_le_min_right C (max_le_max_right 0 hxy))),
    abs_of_nonneg (sub_nonneg.2 hxy)]
  rcases le_total (max y 0) C with hyC | hyC
  · rw [min_eq_left hyC]
    rcases le_total x 0 with hx0 | hx0
    · have hy0 : y ≤ 0 := hxy.trans hx0
      rw [max_eq_right hx0, max_eq_right hy0, min_eq_left hC, sub_self]
      linarith
    · rw [max_eq_left hx0]
      have h1 : min x C ≤ x := min_le_left x C
      have h2 : y ≤ max y 0 := le_max_left y 0
      linarith
  · rw [min_eq_right hyC, min_eq_right (hyC.trans (max_le_max_right 0 hxy)), sub_self]
    linarith

/-- Global continuity of `Optimization.oneSidedHuber C` when `0 ≤ C`. -/
theorem continuous_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) :
    Continuous (oneSidedHuber C) :=
  (differentiable_oneSidedHuber hC).continuous

/-- Global continuity of `deriv (oneSidedHuber C)` when `0 ≤ C`. -/
theorem continuous_deriv_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) :
    Continuous (deriv (oneSidedHuber C)) :=
  (lipschitzWith_deriv_oneSidedHuber hC).continuous

/-- First-order supporting tangent inequality for `Optimization.oneSidedHuber C` (`0 ≤ C`):
`oneSidedHuber C x + deriv (oneSidedHuber C) x * (y - x) ≤ oneSidedHuber C y`. -/
theorem oneSidedHuber_tangent_le {C : ℝ} (hC : 0 ≤ C) (x y : ℝ) :
    oneSidedHuber C x + deriv (oneSidedHuber C) x * (y - x) ≤ oneSidedHuber C y := by
  rw [deriv_oneSidedHuber hC x]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0, max_eq_right hx0, min_eq_left hC, zero_mul, add_zero]
    exact oneSidedHuber_nonneg hC y
  · rcases le_or_gt x C with hxC | hxC
    · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC, max_eq_left hx0.le, min_eq_left hxC]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [oneSidedHuber_of_nonpos hy0]
        nlinarith
      · rcases le_or_gt y C with hyC | hyC
        · rw [oneSidedHuber_of_nonneg_of_le hy0.le hyC]
          nlinarith [sq_nonneg (y - x)]
        · rw [oneSidedHuber_of_gt hC hyC]
          have h1 : 0 ≤ C - x := sub_nonneg.2 hxC
          have h2 : 0 ≤ 2 * y - (C + x) := by linarith
          nlinarith [mul_nonneg h1 h2]
    · rw [oneSidedHuber_of_gt hC hxC, max_eq_left hx0.le, min_eq_right hxC.le]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [oneSidedHuber_of_nonpos hy0]
        nlinarith [mul_nonneg hC (neg_nonneg.2 hy0), sq_nonneg C]
      · rcases le_or_gt y C with hyC | hyC
        · rw [oneSidedHuber_of_nonneg_of_le hy0.le hyC]
          nlinarith [sq_nonneg (y - C)]
        · rw [oneSidedHuber_of_gt hC hyC]
          nlinarith

/-- Global `1`-smooth quadratic descent upper bound for `Optimization.oneSidedHuber C` (`0 ≤ C`):
`oneSidedHuber C y ≤ oneSidedHuber C x + deriv (oneSidedHuber C) x * (y - x) + (y - x) ^ 2 / 2`. -/
theorem oneSidedHuber_sub_le {C : ℝ} (hC : 0 ≤ C) (x y : ℝ) :
    oneSidedHuber C y ≤
      oneSidedHuber C x + deriv (oneSidedHuber C) x * (y - x) + (y - x) ^ 2 / 2 := by
  rw [deriv_oneSidedHuber hC x]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [oneSidedHuber_of_nonpos hx0, max_eq_right hx0, min_eq_left hC, zero_mul, zero_add]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [oneSidedHuber_of_nonpos hy0]
      positivity
    · rcases le_or_gt y C with hyC | hyC
      · rw [oneSidedHuber_of_nonneg_of_le hy0.le hyC]
        nlinarith
      · rw [oneSidedHuber_of_gt hC hyC]
        nlinarith
  · rcases le_or_gt x C with hxC | hxC
    · rw [oneSidedHuber_of_nonneg_of_le hx0.le hxC, max_eq_left hx0.le, min_eq_left hxC]
      have hid : x ^ 2 / 2 + x * (y - x) + (y - x) ^ 2 / 2 = y ^ 2 / 2 := by ring
      rw [hid]
      exact oneSidedHuber_le_sq_div_two hC y
    · rw [oneSidedHuber_of_gt hC hxC, max_eq_left hx0.le, min_eq_right hxC.le]
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [oneSidedHuber_of_nonpos hy0]
        nlinarith
      · rcases le_or_gt y C with hyC | hyC
        · rw [oneSidedHuber_of_nonneg_of_le hy0.le hyC]
          nlinarith
        · rw [oneSidedHuber_of_gt hC hyC]
          nlinarith

/-- Global convexity of `Optimization.oneSidedHuber C` on `Set.univ` for `0 ≤ C`. -/
theorem convexOn_oneSidedHuber {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ Set.univ (oneSidedHuber C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : ℝ := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (oneSidedHuber_tangent_le hC z x) ha
  have hy := mul_le_mul_of_nonneg_left (oneSidedHuber_tangent_le hC z y) hb
  have hcomb : a * (oneSidedHuber C z + deriv (oneSidedHuber C) z * (x - z)) +
      b * (oneSidedHuber C z + deriv (oneSidedHuber C) z * (y - z)) =
      oneSidedHuber C z := by
    simp only [z, smul_eq_mul]
    linear_combination (oneSidedHuber C z - deriv (oneSidedHuber C) z * z) * hab
  simp only [smul_eq_mul]
  linarith

end ScalarSmoothness

/-! ### Composite one-sided Huber penalty on `EuclideanSpace ℝ (Fin J)` -/

section CompositeHuber

/-- Composite one-sided Huber penalty `L_C(w) = ∑ j : Fin J, oneSidedHuber C (w j)` on
`EuclideanSpace ℝ (Fin J)`. -/
noncomputable def sumOneSidedHuber {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ∑ j : Fin J, oneSidedHuber C (w j)

/-- Definitional unfolding of `Optimization.sumOneSidedHuber`. -/
theorem sumOneSidedHuber_def {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) :
    sumOneSidedHuber C w = ∑ j : Fin J, oneSidedHuber C (w j) :=
  rfl

/-- Pointwise evaluation formula for `Optimization.sumOneSidedHuber`. -/
@[simp, grind =]
theorem sumOneSidedHuber_apply {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) :
    sumOneSidedHuber C w = ∑ j : Fin J, oneSidedHuber C (w j) :=
  rfl

/-- Vanishing of `Optimization.sumOneSidedHuber C` at the origin `0 : EuclideanSpace ℝ (Fin J)`. -/
theorem sumOneSidedHuber_zero {J : ℕ} (C : ℝ) :
    sumOneSidedHuber C (0 : EuclideanSpace ℝ (Fin J)) = 0 := by
  simp [sumOneSidedHuber_apply]

/-- Vanishing of `Optimization.sumOneSidedHuber 0 w` at threshold `C = 0`. -/
theorem sumOneSidedHuber_zero_left {J : ℕ} (w : EuclideanSpace ℝ (Fin J)) :
    sumOneSidedHuber 0 w = 0 := by
  simp [sumOneSidedHuber_apply]

/-- Nonnegativity of `Optimization.sumOneSidedHuber C w` on `EuclideanSpace ℝ (Fin J)` for
`0 ≤ C`. -/
theorem sumOneSidedHuber_nonneg {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ (Fin J)) : 0 ≤ sumOneSidedHuber C w := by
  rw [sumOneSidedHuber_apply]
  exact Finset.sum_nonneg fun j _ ↦ oneSidedHuber_nonneg hC (w j)

/-- Vanishing characterization `sumOneSidedHuber C w = 0 ↔ ∀ j : Fin J, w j ≤ 0` for `0 < C`. -/
theorem sumOneSidedHuber_eq_zero_iff {J : ℕ} {C : ℝ} (hC : 0 < C)
    (w : EuclideanSpace ℝ (Fin J)) : sumOneSidedHuber C w = 0 ↔ ∀ j : Fin J, w j ≤ 0 := by
  rw [sumOneSidedHuber_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ oneSidedHuber_nonneg hC.le (w j))]
  simp [oneSidedHuber_eq_zero_iff hC]

/-- Coordinatewise monotonicity of `Optimization.sumOneSidedHuber C` on `EuclideanSpace ℝ (Fin J)`
for `0 ≤ C`. -/
theorem sumOneSidedHuber_mono {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {u v : EuclideanSpace ℝ (Fin J)} (huv : ∀ j : Fin J, u j ≤ v j) :
    sumOneSidedHuber C u ≤ sumOneSidedHuber C v := by
  rw [sumOneSidedHuber_apply, sumOneSidedHuber_apply]
  exact Finset.sum_le_sum fun j _ ↦ oneSidedHuber_mono hC (huv j)

/-- Gradient field `∇ L_C(w)` of `Optimization.sumOneSidedHuber C` on `EuclideanSpace ℝ (Fin J)`,
given coordinatewise by `deriv (oneSidedHuber C) (w j)`. -/
noncomputable def gradSumOneSidedHuber {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 fun j ↦ deriv (oneSidedHuber C) (w j)

/-- Definitional unfolding of `Optimization.gradSumOneSidedHuber`. -/
theorem gradSumOneSidedHuber_def {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) :
    gradSumOneSidedHuber C w = WithLp.toLp 2 fun j ↦ deriv (oneSidedHuber C) (w j) :=
  rfl

/-- Coordinatewise evaluation of `Optimization.gradSumOneSidedHuber`. -/
@[simp, grind =]
theorem gradSumOneSidedHuber_apply {J : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    gradSumOneSidedHuber C w j = deriv (oneSidedHuber C) (w j) :=
  rfl

/-- Global Euclidean norm bound `‖gradSumOneSidedHuber C w‖ ^ 2 ≤ J * C ^ 2` for `0 ≤ C`. -/
theorem norm_gradSumOneSidedHuber_sq_le {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ (Fin J)) : ‖gradSumOneSidedHuber C w‖ ^ 2 ≤ (J : ℝ) * C ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin J, ‖gradSumOneSidedHuber C w j‖ ^ 2 ≤ C ^ 2 := fun j ↦ by
    rw [gradSumOneSidedHuber_apply, Real.norm_eq_abs, sq_abs]
    exact (sq_le_sq₀ (deriv_oneSidedHuber_nonneg hC (w j)) hC).2
      (deriv_oneSidedHuber_le hC (w j))
  calc
    ∑ j : Fin J, ‖gradSumOneSidedHuber C w j‖ ^ 2 ≤ ∑ _j : Fin J, C ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (J : ℝ) * C ^ 2 := by simp

/-- Fréchet differentiability of `Optimization.sumOneSidedHuber C` on `EuclideanSpace ℝ (Fin J)`
for `0 ≤ C`, with gradient `Optimization.gradSumOneSidedHuber C w`. -/
theorem hasFDerivAt_sumOneSidedHuber {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (w : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (sumOneSidedHuber C) (innerSL ℝ (gradSumOneSidedHuber C w)) w := by
  have hterm : ∀ j : Fin J,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin J) ↦ oneSidedHuber C (z j))
        ((deriv (oneSidedHuber C) (w j)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin J ↦ ℝ) j)) w := fun j ↦ by
    have hcomp := (hasDerivAt_oneSidedHuber hC (w j)).comp_hasFDerivAt w
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin J ↦ ℝ) j).hasFDerivAt
    rw [← deriv_oneSidedHuber hC (w j)] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin J))) fun j _ ↦ hterm j
  have hsum : HasFDerivAt (sumOneSidedHuber C)
      (∑ j : Fin J,
        (deriv (oneSidedHuber C) (w j)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin J ↦ ℝ) j)) w := by
    convert hsum_raw using 1
    ext z
    simp [sumOneSidedHuber_apply]
  have hclm : (∑ j : Fin J,
      (deriv (oneSidedHuber C) (w j)) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin J ↦ ℝ) j)) =
      innerSL ℝ (gradSumOneSidedHuber C w) := by
    ext v
    simp [PiLp.inner_apply, PiLp.proj_apply, gradSumOneSidedHuber_apply, mul_comm]
  rw [hclm] at hsum
  exact hsum

/-- Everywhere Fréchet differentiability of `Optimization.sumOneSidedHuber C` on
`EuclideanSpace ℝ (Fin J)` when `0 ≤ C`. -/
theorem differentiable_sumOneSidedHuber {J : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    Differentiable ℝ (sumOneSidedHuber (J := J) C) :=
  fun w ↦ (hasFDerivAt_sumOneSidedHuber hC w).differentiableAt

/-- Global `1`-Lipschitz continuity of `Optimization.gradSumOneSidedHuber C` on
`EuclideanSpace ℝ (Fin J)` when `0 ≤ C`. -/
theorem lipschitzWith_gradSumOneSidedHuber {J : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    LipschitzWith 1 (gradSumOneSidedHuber (J := J) C) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, gradSumOneSidedHuber_apply, gradSumOneSidedHuber_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hlip := (lipschitzWith_deriv_oneSidedHuber hC).dist_le_mul (x j) (y j)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
  exact sq_le_sq.2 hlip

/-- Global continuity of `Optimization.sumOneSidedHuber C` on `EuclideanSpace ℝ (Fin J)` for
`0 ≤ C`. -/
theorem continuous_sumOneSidedHuber {J : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    Continuous (sumOneSidedHuber (J := J) C) :=
  (differentiable_sumOneSidedHuber hC).continuous

/-- First-order supporting tangent inequality for `Optimization.sumOneSidedHuber C` (`0 ≤ C`):
`sumOneSidedHuber C x + ⟪gradSumOneSidedHuber C x, y - x⟫_ℝ ≤ sumOneSidedHuber C y`. -/
theorem sumOneSidedHuber_tangent_le {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (x y : EuclideanSpace ℝ (Fin J)) :
    sumOneSidedHuber C x + ⟪gradSumOneSidedHuber C x, y - x⟫_ℝ ≤ sumOneSidedHuber C y := by
  have hinner : ⟪gradSumOneSidedHuber C x, y - x⟫_ℝ =
      ∑ j : Fin J, deriv (oneSidedHuber C) (x j) * (y j - x j) := by
    simp [PiLp.inner_apply, PiLp.sub_apply, gradSumOneSidedHuber_apply, mul_comm]
  rw [sumOneSidedHuber_apply, sumOneSidedHuber_apply, hinner, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ oneSidedHuber_tangent_le hC (x j) (y j)

/-- Global convexity of `Optimization.sumOneSidedHuber C` on `Set.univ` for `0 ≤ C`. -/
theorem convexOn_sumOneSidedHuber {J : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    ConvexOn ℝ Set.univ (sumOneSidedHuber (J := J) C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sumOneSidedHuber_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [smul_eq_mul] using
    (convexOn_oneSidedHuber hC).2 (Set.mem_univ (x j)) (Set.mem_univ (y j)) ha hb hab

/-- Global `1`-smooth quadratic descent upper bound for `Optimization.sumOneSidedHuber C` (`0 ≤ C`):
`sumOneSidedHuber C y ≤ sumOneSidedHuber C x + ∑ j, deriv (oneSidedHuber C) (x j) * (y j - x j) +`
`‖y - x‖ ^ 2 / 2`. -/
theorem sumOneSidedHuber_sub_le {J : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (x y : EuclideanSpace ℝ (Fin J)) :
    sumOneSidedHuber C y ≤
      sumOneSidedHuber C x +
        (∑ j : Fin J, deriv (oneSidedHuber C) (x j) * (y j - x j)) +
        ‖y - x‖ ^ 2 / 2 := by
  have hcoord : ∀ j : Fin J,
      oneSidedHuber C (y j) ≤
        oneSidedHuber C (x j) + deriv (oneSidedHuber C) (x j) * (y j - x j) +
          (y j - x j) ^ 2 / 2 :=
    fun j ↦ oneSidedHuber_sub_le hC (x j) (y j)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) fun j _ ↦ hcoord j
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hnorm : ∑ j : Fin J, (y j - x j) ^ 2 = ‖y - x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [sumOneSidedHuber_apply, sumOneSidedHuber_apply, ← hnorm]
  exact hsum

/-- Cauchy–Schwarz aggregate constraint-violation bound: if `w j ≤ C` for every `j : Fin J`, then
`(∑ j : Fin J, max (w j) 0) ^ 2 ≤ 2 * (J : ℝ) * sumOneSidedHuber C w`. -/
theorem sq_sum_posPart_le_two_mul_sumOneSidedHuber {J : ℕ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin J)} (hw : ∀ j, w j ≤ C) :
    (∑ j : Fin J, max (w j) 0) ^ 2 ≤ 2 * (J : ℝ) * sumOneSidedHuber C w := by
  have hcs : (∑ j : Fin J, max (w j) 0) ^ 2 ≤
      ((Finset.univ : Finset (Fin J)).card : ℝ) * ∑ j : Fin J, (max (w j) 0) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.univ : Finset (Fin J)).card : ℝ) = (J : ℝ) := by simp
  have hterm : ∀ j : Fin J, (max (w j) 0) ^ 2 ≤ 2 * oneSidedHuber C (w j) := fun j ↦ by
    linarith [half_posPart_sq_le_oneSidedHuber (hw j)]
  have hsum : ∑ j : Fin J, (max (w j) 0) ^ 2 ≤ 2 * sumOneSidedHuber C w := by
    rw [sumOneSidedHuber_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  rw [hcard] at hcs
  have hmul : (J : ℝ) * ∑ j : Fin J, (max (w j) 0) ^ 2 ≤
      (J : ℝ) * (2 * sumOneSidedHuber C w) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg J)
  linarith

end CompositeHuber

/-! ### Positive and negative sharpness witnesses -/

section Witnesses

/-- Concrete three-regime active witness for `Optimization.oneSidedHuber` at `C = 2`:
`oneSidedHuber 2 (-1) = 0`, `oneSidedHuber 2 1 = 1 / 2`, and `oneSidedHuber 2 3 = 4`. -/
theorem oneSidedHuber_witness_pos :
    oneSidedHuber 2 (-1) = 0 ∧ oneSidedHuber 2 1 = 1 / 2 ∧ oneSidedHuber 2 3 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact oneSidedHuber_of_nonpos (by norm_num)
  · rw [oneSidedHuber_of_mem_Icc ⟨by norm_num, by norm_num⟩]
    norm_num
  · rw [oneSidedHuber_of_gt (by norm_num) (by norm_num)]
    norm_num

/-- Concrete composite witness on `EuclideanSpace ℝ (Fin 2)` at `C = 2` and `w = (-1, 1)`,
evaluating `sumOneSidedHuber 2 w = 1 / 2` and `sq_sum_posPart_le_two_mul_sumOneSidedHuber`
(`1 ^ 2 ≤ 2 * 2 * (1 / 2) = 2`). -/
theorem sumOneSidedHuber_witness_pos :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    sumOneSidedHuber 2 w = 1 / 2 ∧
      (∑ j : Fin 2, max (w j) 0) ^ 2 ≤ 2 * ((2 : ℕ) : ℝ) * sumOneSidedHuber 2 w := by
  intro w
  have hw0 : w 0 = -1 := rfl
  have hw1 : w 1 = 1 := rfl
  have hval : sumOneSidedHuber 2 w = 1 / 2 := by
    rw [sumOneSidedHuber_apply, Fin.sum_univ_two, hw0, hw1,
      oneSidedHuber_of_nonpos (by norm_num),
      oneSidedHuber_of_mem_Icc ⟨by norm_num, by norm_num⟩]
    norm_num
  refine ⟨hval, ?_⟩
  refine sq_sum_posPart_le_two_mul_sumOneSidedHuber fun j ↦ ?_
  fin_cases j <;> norm_num [w]

/-- Sharpness counterexample showing that `Optimization.oneSidedHuber C` fails to be convex on
`Set.univ` when `C < 0`: for `C = -1`, midpoint convexity fails between `-1` and `1` because
`oneSidedHuber (-1) 0 = 0 > -3 / 4 = (1 / 2) * (oneSidedHuber (-1) (-1) + oneSidedHuber (-1) 1)`.
-/
theorem not_convexOn_oneSidedHuber_of_neg :
    ¬ ConvexOn ℝ Set.univ (oneSidedHuber (-1)) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (-1)) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hz : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  have hm1 : oneSidedHuber (-1) (-1) = 0 := oneSidedHuber_of_nonpos (by norm_num)
  have hp1 : oneSidedHuber (-1) 1 = -3 / 2 := by
    rw [oneSidedHuber_def]
    norm_num
  rw [hz, oneSidedHuber_zero, hm1, hp1] at hmid
  norm_num at hmid

end Witnesses

end Optimization
