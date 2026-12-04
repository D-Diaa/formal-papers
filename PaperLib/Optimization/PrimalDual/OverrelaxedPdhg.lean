/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Over-Relaxed Chambolle–Pock Primal–Dual Hybrid Gradient Splitting

For real Hilbert spaces `H₁`, `H₂`, a bounded linear operator `K : H₁ →L[ℝ] H₂`, and functionals
`g : H₁ → EReal`, `f : H₂ → EReal`, `min_x (g x + f (K x))` pairs with the Fenchel–Rockafellar
dual `min_y (g*(-K† y) + f*(y))` via `-K† y ∈ ∂g(x)` and `K x ∈ ∂f*(y)`. This module develops
over-relaxed PDHG for `ρ ∈ (0, 2)`, positive `α, β : ℝ≥0`, and `(α : ℝ) * β * ‖K‖ ^ 2 ≤ 1`
(including the degenerate equality boundary `= 1`).

## Main declarations

* `PaperLib.Optimization.IsOperatorPrimalDualSaddle`, `PaperLib.Optimization.opWeakDuality`,
  `PaperLib.Optimization.isOperatorPrimalDualSaddle_iff_mem_subdifferential`,
  `PaperLib.Optimization.isOperatorPrimalDualSaddle_iff_duality_gap_zero`,
  `PaperLib.Optimization.IsOperatorPrimalDualSaddle.isMinOn_primal`,
  `PaperLib.Optimization.IsOperatorPrimalDualSaddle.isMinOn_dual`,
  `PaperLib.Optimization.opSaddleLagrangian`, `PaperLib.Optimization.IsOperatorSaddleLagrangian`,
  `PaperLib.Optimization.isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian`,
  `PaperLib.Optimization.exists_isOperatorPrimalDualSaddle_of_min`,
  `PaperLib.Optimization.isOperatorPrimalDualSaddle_iff_proximalMap_fixed`: saddle points, weak
  duality, zero-gap optimality, Lagrangian equivalence, dual existence, and proximal fixed points.
* `PaperLib.Optimization.overrelaxedPdhgHalfStep`, `PaperLib.Optimization.overrelaxedPdhgStep`,
  `PaperLib.Optimization.overrelaxedPdhgIter`,
  `PaperLib.Optimization.overrelaxedPdhgHalfStep_eq_self_iff_isOperatorPrimalDualSaddle`,
  `PaperLib.Optimization.overrelaxedPdhgStep_eq_self_iff_isOperatorPrimalDualSaddle`,
  `PaperLib.Optimization.continuous_overrelaxedPdhgHalfStep`,
  `PaperLib.Optimization.continuous_overrelaxedPdhgStep`: PDHG step, iterates, fixed-point
  characterizations, and continuity.
* `PaperLib.Optimization.pdhgEnergy`, `PaperLib.Optimization.mul_le_pdhgEnergy`,
  `PaperLib.Optimization.pdhgEnergy_le_mul`, `PaperLib.Optimization.pdhgEnergy_nonneg`,
  `PaperLib.Optimization.pdhgEnergy_eq_zero_iff`, `PaperLib.Optimization.continuous_pdhgEnergy`,
  `PaperLib.Optimization.pdhgMetricApply`, `PaperLib.Optimization.pdhgPostMetricMap`,
  `PaperLib.Optimization.overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap`,
  `PaperLib.Optimization.lipschitzWith_pdhgPostMetricMap`,
  `PaperLib.Optimization.norm_sq_pdhgMetricApply_le_pdhgEnergy`: Lyapunov energy, Lipschitz metric
  factorization, and PSD metric discriminant bound up to `(α : ℝ) * β * ‖K‖ ^ 2 = 1`.
* `PaperLib.Optimization.pdhgEnergy_step_le`, `PaperLib.Optimization.antitone_pdhgEnergy_iter`,
  `PaperLib.Optimization.sum_pdhgEnergy_step_le`,
  `PaperLib.Optimization.tendsto_norm_overrelaxedPdhgIter_sub_zero`,
  `PaperLib.Optimization.tendsto_overrelaxedPdhgIter`: Fejér descent, general Hilbert-space
  asymptotic regularity, and finite-dimensional convergence up to `(α : ℝ) * β * ‖K‖ ^ 2 = 1`.
* `PaperLib.Optimization.overrelaxedPdhgIter_rho_two_not_convergent`,
  `PaperLib.Optimization.overrelaxedPdhgIter_stepsize_gt_one_not_convergent`: sharpness
  counterexamples at `ρ = 2` and `(α : ℝ) * β * ‖K‖ ^ 2 > 1`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti

/-! ### Inner-product-space definitions: Lagrangian, energy, and post-metric map -/

section InnerProductDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Extended-real *operator saddle Lagrangian* `L(x, y) = g x + ⟪K x, y⟫ - f*(y)`. -/
@[expose]
def opSaddleLagrangian (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (x : H₁) (y : H₂) :
    EReal := g x + ((⟪K x, y⟫ : ℝ) : EReal) - fenchelConjugate (innerₗ H₂) f y

/-- Defining formula of `PaperLib.Optimization.opSaddleLagrangian`. -/
theorem opSaddleLagrangian_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (x : H₁)
    (y : H₂) : opSaddleLagrangian K g f x y =
      g x + ((⟪K x, y⟫ : ℝ) : EReal) - fenchelConjugate (innerₗ H₂) f y := rfl

/-- Evaluation formula for `PaperLib.Optimization.opSaddleLagrangian`. -/
theorem opSaddleLagrangian_apply (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (x : H₁) (y : H₂) : opSaddleLagrangian K g f x y =
      g x + ((⟪K x, y⟫ : ℝ) : EReal) - fenchelConjugate (innerₗ H₂) f y := rfl

/-- A pair `(xStar, yStar)` is a *Lagrangian saddle point* of `opSaddleLagrangian K g f`. -/
@[expose]
def IsOperatorSaddleLagrangian (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (xStar : H₁) (yStar : H₂) : Prop :=
  (∀ y : H₂, opSaddleLagrangian K g f xStar y ≤ opSaddleLagrangian K g f xStar yStar) ∧
    (∀ x : H₁, opSaddleLagrangian K g f xStar yStar ≤ opSaddleLagrangian K g f x yStar)

/-- Defining formula of `PaperLib.Optimization.IsOperatorSaddleLagrangian`. -/
theorem isOperatorSaddleLagrangian_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (xStar : H₁) (yStar : H₂) : IsOperatorSaddleLagrangian K g f xStar yStar ↔
      (∀ y : H₂, opSaddleLagrangian K g f xStar y ≤ opSaddleLagrangian K g f xStar yStar) ∧
        (∀ x : H₁, opSaddleLagrangian K g f xStar yStar ≤ opSaddleLagrangian K g f x yStar) :=
  Iff.rfl

/-- Unfolding of `PaperLib.Optimization.IsOperatorSaddleLagrangian`. -/
theorem isOperatorSaddleLagrangian_iff {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal}
    {f : H₂ → EReal} {xStar : H₁} {yStar : H₂} : IsOperatorSaddleLagrangian K g f xStar yStar ↔
      (∀ y : H₂, opSaddleLagrangian K g f xStar y ≤ opSaddleLagrangian K g f xStar yStar) ∧
        (∀ x : H₁, opSaddleLagrangian K g f xStar yStar ≤ opSaddleLagrangian K g f x yStar) :=
  Iff.rfl

/-- **PDHG Lyapunov energy** associated with `K : H₁ →L[ℝ] H₂` and step sizes `α, β : ℝ≥0`. -/
@[expose]
def pdhgEnergy (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) : ℝ :=
  ‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) + ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)) - ⟪K (x₁ - x₂), y₁ - y₂⟫

/-- Defining formula of `PaperLib.Optimization.pdhgEnergy`. -/
theorem pdhgEnergy_def (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) :
    pdhgEnergy K α β x₁ y₁ x₂ y₂ =
      ‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) + ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)) -
        ⟪K (x₁ - x₂), y₁ - y₂⟫ := rfl

/-- Vanishing of `PaperLib.Optimization.pdhgEnergy` at identical primal–dual pairs. -/
@[simp, grind =] theorem pdhgEnergy_self (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (x : H₁) (y : H₂) :
    pdhgEnergy K α β x y x y = 0 := by simp [pdhgEnergy_def]

/-- Symmetry of `PaperLib.Optimization.pdhgEnergy` under swapping `(x₁, y₁)` and `(x₂, y₂)`. -/
theorem pdhgEnergy_symm (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) :
    pdhgEnergy K α β x₁ y₁ x₂ y₂ = pdhgEnergy K α β x₂ y₂ x₁ y₁ := by
  simp only [pdhgEnergy_def, norm_sub_rev x₁ x₂, norm_sub_rev y₁ y₂]
  rw [← neg_sub x₂ x₁, ← neg_sub y₂ y₁, map_neg, inner_neg_neg]

/-- Lower quadratic sandwich bound for `pdhgEnergy`. -/
theorem mul_le_pdhgEnergy (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) :
    (1 - Real.sqrt ((α : ℝ) * (β : ℝ) * ‖K‖ ^ 2)) *
        (‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) + ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ))) ≤
      pdhgEnergy K α β x₁ y₁ x₂ y₂ := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  have hcs : ⟪K (x₁ - x₂), y₁ - y₂⟫ ≤ ‖K‖ * ‖x₁ - x₂‖ * ‖y₁ - y₂‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _))
  set a := ‖x₁ - x₂‖ / Real.sqrt (α : ℝ); set b := ‖y₁ - y₂‖ / Real.sqrt (β : ℝ)
  set s := Real.sqrt ((α : ℝ) * (β : ℝ) * ‖K‖ ^ 2)
  have hmul : s * (2 * (a * b)) ≤ s * (a ^ 2 + b ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - b)]) (Real.sqrt_nonneg _)
  rw [show s * (2 * (a * b)) = 2 * (‖K‖ * ‖x₁ - x₂‖ * ‖y₁ - y₂‖) by
    simp only [s, Real.sqrt_mul (mul_nonneg hα'.le hβ'.le), Real.sqrt_sq (norm_nonneg K), a, b,
      div_mul_div_comm, ← Real.sqrt_mul hα'.le]
    field_simp [(Real.sqrt_pos.2 (mul_pos hα' hβ')).ne'],
    show s * (a ^ 2 + b ^ 2) = 2 * (s * (‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) +
      ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)))) by
    simp only [a, b, div_pow, Real.sq_sqrt hα'.le, Real.sq_sqrt hβ'.le]; ring] at hmul
  rw [pdhgEnergy_def]; linarith

/-- Upper quadratic sandwich bound for `pdhgEnergy`. -/
theorem pdhgEnergy_le_mul (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) :
    pdhgEnergy K α β x₁ y₁ x₂ y₂ ≤ (1 + Real.sqrt ((α : ℝ) * (β : ℝ) * ‖K‖ ^ 2)) *
      (‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) + ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ))) := by
  have hlow := mul_le_pdhgEnergy K hα hβ x₁ (-y₁) x₂ (-y₂)
  rw [pdhgEnergy_def, show -y₁ - -y₂ = -(y₁ - y₂) by abel, norm_neg, inner_neg_right] at hlow
  rw [pdhgEnergy_def]; linarith

/-- Nonnegativity of `pdhgEnergy` whenever `0 < α`, `0 < β`, and `(α : ℝ) * β * ‖K‖ ^ 2 ≤ 1`. -/
theorem pdhgEnergy_nonneg (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1) (x₁ : H₁) (y₁ : H₂) (x₂ : H₁) (y₂ : H₂) :
    0 ≤ pdhgEnergy K α β x₁ y₁ x₂ y₂ :=
  (mul_nonneg (sub_nonneg.2 (Real.sqrt_one ▸ Real.sqrt_le_sqrt hstep)) (by positivity)).trans
    (mul_le_pdhgEnergy K hα hβ x₁ y₁ x₂ y₂)

/-- Positive-definiteness of `pdhgEnergy` under `(α : ℝ) * β * ‖K‖ ^ 2 < 1`. -/
theorem pdhgEnergy_eq_zero_iff (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 < 1) {x₁ : H₁} {y₁ : H₂} {x₂ : H₁} {y₂ : H₂} :
    pdhgEnergy K α β x₁ y₁ x₂ y₂ = 0 ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, pdhgEnergy_self]⟩
  have hsum : ‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) + ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)) ≤ 0 :=
    nonpos_of_mul_nonpos_right (h0 ▸ mul_le_pdhgEnergy K hα hβ x₁ y₁ x₂ y₂)
      (sub_pos.2 (Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by positivity) hstep))
  have hx0 : ‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) ≤ 0 := by
    linarith [show 0 ≤ ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)) by positivity]
  have hy0 : ‖y₁ - y₂‖ ^ 2 / (2 * (β : ℝ)) ≤ 0 := by
    linarith [show 0 ≤ ‖x₁ - x₂‖ ^ 2 / (2 * (α : ℝ)) by positivity]
  rw [div_le_iff₀ (mul_pos two_pos (NNReal.coe_pos.2 hα)), zero_mul] at hx0
  rw [div_le_iff₀ (mul_pos two_pos (NNReal.coe_pos.2 hβ)), zero_mul] at hy0
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hx0 (sq_nonneg _)))),
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hy0 (sq_nonneg _))))⟩

/-- Continuity of `z ↦ pdhgEnergy K α β z.1 z.2 xStar yStar` on `H₁ × H₂`. -/
theorem continuous_pdhgEnergy (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (xStar : H₁) (yStar : H₂) :
    Continuous (fun z : H₁ × H₂ ↦ pdhgEnergy K α β z.1 z.2 xStar yStar) := by
  have h1 : Continuous (fun z : H₁ × H₂ ↦ ‖z.1 - xStar‖ ^ 2 / (2 * (α : ℝ))) :=
    (((continuous_fst.sub continuous_const).norm).pow 2).div_const _
  have h2 : Continuous (fun z : H₁ × H₂ ↦ ‖z.2 - yStar‖ ^ 2 / (2 * (β : ℝ))) :=
    (((continuous_snd.sub continuous_const).norm).pow 2).div_const _
  have h3 : Continuous (fun z : H₁ × H₂ ↦ ⟪K (z.1 - xStar), z.2 - yStar⟫) :=
    (K.continuous.comp (continuous_fst.sub continuous_const)).inner
      (continuous_snd.sub continuous_const)
  convert (h1.add h2).sub h3 using 1; funext z; simp [pdhgEnergy_def]

/-- Post-metric proximal map `Ψ_{K,g,f,α,β}` factoring `overrelaxedPdhgHalfStep`. -/
@[expose]
def pdhgPostMetricMap (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (α β : ℝ≥0)
    (q : H₁ × H₂) : H₁ × H₂ :=
  let xHat := proximalMap g α ((α : ℝ) • q.1)
  (xHat, proximalMap (fenchelConjugate (innerₗ H₂) f) β ((β : ℝ) • q.2 + (2 * (β : ℝ)) • K xHat))

/-- Defining formula of `PaperLib.Optimization.pdhgPostMetricMap`. -/
theorem pdhgPostMetricMap_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (α β : ℝ≥0)
    (q : H₁ × H₂) : pdhgPostMetricMap K g f α β q = (proximalMap g α ((α : ℝ) • q.1),
      proximalMap (fenchelConjugate (innerₗ H₂) f) β
        ((β : ℝ) • q.2 + (2 * (β : ℝ)) • K (proximalMap g α ((α : ℝ) • q.1)))) := rfl

/-- Primal coordinate of `PaperLib.Optimization.pdhgPostMetricMap`. -/
@[simp, grind =] theorem pdhgPostMetricMap_fst (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (q : H₁ × H₂) :
    (pdhgPostMetricMap K g f α β q).1 = proximalMap g α ((α : ℝ) • q.1) := rfl

/-- Dual coordinate of `PaperLib.Optimization.pdhgPostMetricMap` in terms of its updated primal
part. -/
@[simp, grind =] theorem pdhgPostMetricMap_snd (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (q : H₁ × H₂) :
    (pdhgPostMetricMap K g f α β q).2 = proximalMap (fenchelConjugate (innerₗ H₂) f) β
      ((β : ℝ) • q.2 + (2 * (β : ℝ)) • K (pdhgPostMetricMap K g f α β q).1) := rfl

end InnerProductDefs

/-! ### Operator primal–dual saddle points and Fenchel–Rockafellar existence -/

section OperatorSaddlePoints

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- An *operator primal–dual saddle point* `(x, y)` satisfies `-K† y ∈ ∂g(x)` and `K x ∈ ∂f*(y)`. -/
@[expose]
def IsOperatorPrimalDualSaddle (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (x : H₁) (y : H₂) : Prop :=
  -ContinuousLinearMap.adjoint K y ∈ subdifferential (innerₗ H₁) g x ∧
    K x ∈ subdifferential (innerₗ H₂) (fenchelConjugate (innerₗ H₂) f) y

/-- Defining formula of `PaperLib.Optimization.IsOperatorPrimalDualSaddle`. -/
theorem isOperatorPrimalDualSaddle_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (x : H₁) (y : H₂) : IsOperatorPrimalDualSaddle K g f x y ↔
      -ContinuousLinearMap.adjoint K y ∈ subdifferential (innerₗ H₁) g x ∧
        K x ∈ subdifferential (innerₗ H₂) (fenchelConjugate (innerₗ H₂) f) y := Iff.rfl

/-- Unfolding of `PaperLib.Optimization.IsOperatorPrimalDualSaddle`. -/
theorem isOperatorPrimalDualSaddle_iff {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal}
    {f : H₂ → EReal} {x : H₁} {y : H₂} : IsOperatorPrimalDualSaddle K g f x y ↔
      -ContinuousLinearMap.adjoint K y ∈ subdifferential (innerₗ H₁) g x ∧
        K x ∈ subdifferential (innerₗ H₂) (fenchelConjugate (innerₗ H₂) f) y := Iff.rfl

/-- **Operator weak duality:** whenever `g, f ≠ ⊥`, `-(g*(-K† y) + f*(y)) ≤ g x + f (K x)`. -/
theorem opWeakDuality (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal}
    (hg : ∀ z, g z ≠ ⊥) (hf : ∀ w, f w ≠ ⊥) (x : H₁) (y : H₂) :
    -(fenchelConjugate (innerₗ H₁) g (-ContinuousLinearMap.adjoint K y) +
        fenchelConjugate (innerₗ H₂) f y) ≤ g x + f (K x) := by
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.top_add_of_ne_bot (hf (K x))]; exact le_top
  rcases eq_or_ne (f (K x)) ⊤ with hfKx | hfKx
  · rw [hfKx, EReal.add_top_of_ne_bot (hg x)]; exact le_top
  have hr₁ := (EReal.coe_toReal hgx (hg x)).symm
  have hr₂ := (EReal.coe_toReal hfKx (hf (K x))).symm
  have h₁ := sub_le_fenchelConjugate (innerₗ H₁) g x (-ContinuousLinearMap.adjoint K y)
  have h₂ := sub_le_fenchelConjugate (innerₗ H₂) f (K x) y
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hr₁,
    ← EReal.coe_sub] at h₁
  rw [innerₗ_apply_apply, hr₂, ← EReal.coe_sub] at h₂
  have hsum := add_le_add h₁ h₂
  rw [← EReal.coe_add, show (-⟪K x, y⟫ - (g x).toReal) + (⟪K x, y⟫ - (f (K x)).toReal) =
    -((g x).toReal + (f (K x)).toReal) by ring, EReal.coe_neg] at hsum
  have hneg := EReal.neg_le_neg_iff.2 hsum; rwa [neg_neg, EReal.coe_add, ← hr₁, ← hr₂] at hneg

/-- Equivalent primal subdifferential form `-K† y ∈ ∂g(x) ∧ y ∈ ∂f(K x)`. -/
theorem isOperatorPrimalDualSaddle_iff_mem_subdifferential (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {x : H₁} {y : H₂} : IsOperatorPrimalDualSaddle K g f x y ↔
      -ContinuousLinearMap.adjoint K y ∈ subdifferential (innerₗ H₁) g x ∧
        y ∈ subdifferential (innerₗ H₂) f (K x) := by
  have hbiconj : fenchelConjugate (innerₗ H₂).flip (fenchelConjugate (innerₗ H₂) f) (K x) =
      f (K x) := by
    rw [flip_innerₗ]
    exact congrFun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf.ne_bot) (K x)
  have hrec := mem_subdifferential_fenchelConjugate_iff (innerₗ H₂) (f := f) (y := y) hbiconj
  rw [flip_innerₗ] at hrec; rw [isOperatorPrimalDualSaddle_iff, hrec]

/-- **Zero-duality-gap characterization of operator primal–dual saddle points.** -/
theorem isOperatorPrimalDualSaddle_iff_duality_gap_zero (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} (hg : IsProper g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {x : H₁} {y : H₂} : IsOperatorPrimalDualSaddle K g f x y ↔
      g x ≠ ⊤ ∧ f (K x) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₁) g (-ContinuousLinearMap.adjoint K y) ≠ ⊤ ∧
        fenchelConjugate (innerₗ H₂) f y ≠ ⊤ ∧ g x + f (K x) =
          -(fenchelConjugate (innerₗ H₁) g (-ContinuousLinearMap.adjoint K y) +
            fenchelConjugate (innerₗ H₂) f y) := by
  rw [isOperatorPrimalDualSaddle_iff_mem_subdifferential K hf hf_conv hf_lsc]
  have hkt := kuhn_tucker_fenchel_iff (innerₗ H₁) (innerₗ H₂) K.toLinearMap
    (ContinuousLinearMap.adjoint K).toLinearMap
    (fun u v ↦ by simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right])
    hg.ne_bot hf.ne_bot x (-y)
  simp only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] at hkt; rw [← hkt]
  refine ⟨fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩⟩ <;>
  · rw [hgap, ← EReal.coe_toReal h3 (fenchelConjugate_ne_bot (innerₗ H₁) h1 _),
      ← EReal.coe_toReal h4 (fenchelConjugate_ne_bot (innerₗ H₂) h2 y)]; norm_cast; ring

/-- Any operator primal–dual saddle point `(x, y)` globally minimizes `z ↦ g z + f (K z)`. -/
theorem IsOperatorPrimalDualSaddle.isMinOn_primal {K : H₁ →L[ℝ] H₂}
    {g : H₁ → EReal} {f : H₂ → EReal} (hg : IsProper g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {x : H₁} {y : H₂} (hsad : IsOperatorPrimalDualSaddle K g f x y) :
    IsMinOn (fun z ↦ g z + f (K z)) univ x :=
  let ⟨_, _, _, _, hgap⟩ :=
    (isOperatorPrimalDualSaddle_iff_duality_gap_zero K hg hf hf_conv hf_lsc).1 hsad
  isMinOn_univ_iff.2 fun z ↦ hgap ▸ opWeakDuality K hg.ne_bot hf.ne_bot z y

/-- Any operator primal–dual saddle point `(x, y)` globally minimizes `η ↦ g*(-K† η) + f*(η)`. -/
theorem IsOperatorPrimalDualSaddle.isMinOn_dual {K : H₁ →L[ℝ] H₂}
    {g : H₁ → EReal} {f : H₂ → EReal} (hg : IsProper g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {x : H₁} {y : H₂} (hsad : IsOperatorPrimalDualSaddle K g f x y) :
    IsMinOn (fun η ↦ fenchelConjugate (innerₗ H₁) g (-ContinuousLinearMap.adjoint K η) +
      fenchelConjugate (innerₗ H₂) f η) univ y :=
  let ⟨_, _, _, _, hgap⟩ :=
    (isOperatorPrimalDualSaddle_iff_duality_gap_zero K hg hf hf_conv hf_lsc).1 hsad
  isMinOn_univ_iff.2 fun η ↦ EReal.neg_le_neg_iff.1 (hgap ▸ opWeakDuality K hg.ne_bot hf.ne_bot x η)

/-- **Equivalence between subdifferential and Lagrangian saddle points.** -/
theorem isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} (hg : IsProper g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H₁} {yStar : H₂} :
    IsOperatorPrimalDualSaddle K g f xStar yStar ↔
      IsOperatorSaddleLagrangian K g f xStar yStar := by
  have hfc := isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc
  have htop_sub {a : EReal} (ha : a ≠ ⊤) : (⊤ : EReal) - a = ⊤ := by
    rw [sub_eq_add_neg]
    exact EReal.top_add_of_ne_bot (by rw [ne_eq, EReal.neg_eq_bot_iff]; exact ha)
  constructor
  · rintro ⟨hg_sub, hfc_sub⟩
    have hgx := ne_top_of_mem_subdifferential (innerₗ H₁) hg_sub
    have hfy := ne_top_of_mem_subdifferential (innerₗ H₂) hfc_sub
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩ <;> simp only [opSaddleLagrangian_apply]
    · rcases eq_or_ne (fenchelConjugate (innerₗ H₂) f y) ⊤ with htop | hne
      · rw [htop, EReal.sub_top]; exact bot_le
      · have hsub := add_le_of_mem_subdifferential (innerₗ H₂) hfc_sub y
        rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm (K xStar),
          real_inner_comm (K xStar), ← EReal.coe_toReal hfy (hfc.ne_bot yStar),
          ← EReal.coe_toReal hne (hfc.ne_bot y)] at hsub
        rw [← EReal.coe_toReal hgx (hg.ne_bot xStar), ← EReal.coe_toReal hfy (hfc.ne_bot yStar),
          ← EReal.coe_toReal hne (hfc.ne_bot y)]; norm_cast at hsub ⊢; linarith
    · rcases eq_or_ne (g x) ⊤ with htop | hne
      · rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), htop_sub hfy]; exact le_top
      · have hsub := add_le_of_mem_subdifferential (innerₗ H₁) hg_sub x
        rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub,
          inner_sub_left, ← EReal.coe_toReal hgx (hg.ne_bot xStar),
          ← EReal.coe_toReal hne (hg.ne_bot x)] at hsub
        rw [← EReal.coe_toReal hgx (hg.ne_bot xStar), ← EReal.coe_toReal hne (hg.ne_bot x),
          ← EReal.coe_toReal hfy (hfc.ne_bot yStar)]; norm_cast at hsub ⊢; linarith
  · rintro ⟨hmax, hmin⟩
    have hfy : fenchelConjugate (innerₗ H₂) f yStar ≠ ⊤ := fun htop ↦ by
      obtain ⟨y₀, hy₀⟩ := hfc.exists_ne_top; have hle := hmax y₀
      simp only [opSaddleLagrangian_apply, htop, EReal.sub_top, le_bot_iff] at hle
      exact (by rw [sub_eq_add_neg, EReal.add_ne_bot_iff, EReal.add_ne_bot_iff]; exact
        ⟨⟨hg.ne_bot xStar, EReal.coe_ne_bot _⟩, by rw [ne_eq, EReal.neg_eq_bot_iff]; exact hy₀⟩ :
        g xStar + ((⟪K xStar, y₀⟫ : ℝ) : EReal) - fenchelConjugate (innerₗ H₂) f y₀ ≠ ⊥) hle
    have hgx : g xStar ≠ ⊤ := fun htop ↦ by
      obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top; have hle := hmin x₀
      simp only [opSaddleLagrangian_apply, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        htop_sub hfy, top_le_iff] at hle
      have hnt : g x₀ + ((⟪K x₀, yStar⟫ : ℝ) : EReal) -
          fenchelConjugate (innerₗ H₂) f yStar ≠ ⊤ := by
        rw [sub_eq_add_neg]
        exact EReal.add_ne_top (EReal.add_ne_top hx₀ (EReal.coe_ne_top _))
          (by rw [ne_eq, EReal.neg_eq_top_iff]; exact hfc.ne_bot yStar)
      exact hnt hle
    refine ⟨(mem_subdifferential_iff (innerₗ H₁)).2 ⟨hg.ne_bot xStar, hgx, fun x ↦ ?_⟩,
      (mem_subdifferential_iff (innerₗ H₂)).2 ⟨hfc.ne_bot yStar, hfy, fun y ↦ ?_⟩⟩
    · rcases eq_or_ne (g x) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · have hle := hmin x; simp only [opSaddleLagrangian_apply] at hle
        rw [← EReal.coe_toReal hgx (hg.ne_bot xStar), ← EReal.coe_toReal hne (hg.ne_bot x),
          ← EReal.coe_toReal hfy (hfc.ne_bot yStar)] at hle
        rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub,
          inner_sub_left, ← EReal.coe_toReal hgx (hg.ne_bot xStar),
          ← EReal.coe_toReal hne (hg.ne_bot x)]; norm_cast at hle ⊢; linarith
    · rcases eq_or_ne (fenchelConjugate (innerₗ H₂) f y) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · have hle := hmax y; simp only [opSaddleLagrangian_apply] at hle
        rw [← EReal.coe_toReal hgx (hg.ne_bot xStar), ← EReal.coe_toReal hfy (hfc.ne_bot yStar),
          ← EReal.coe_toReal hne (hfc.ne_bot y)] at hle
        rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm (K xStar),
          real_inner_comm (K xStar), ← EReal.coe_toReal hfy (hfc.ne_bot yStar),
          ← EReal.coe_toReal hne (hfc.ne_bot y)]; norm_cast at hle ⊢; linarith

/-- **Fenchel–Rockafellar saddle-point existence from a primal minimizer.** -/
theorem exists_isOperatorPrimalDualSaddle_of_min (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H₁} (hmin : IsMinOn (fun z ↦ g z + f (K z)) univ xStar)
    (hgx : g xStar ≠ ⊤) (hfKx : f (K xStar) ≠ ⊤)
    (hqual : ∃ x₀ : H₁, g x₀ ≠ ⊤ ∧ f (K x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (K x₀), f w ≤ (M : EReal)) :
    ∃ yStar : H₂, IsOperatorPrimalDualSaddle K g f xStar yStar := by
  have hinf_eq : (⨅ z : H₁, (g z + f (K z))) = g xStar + f (K xStar) :=
    le_antisymm (iInf_le (fun z ↦ g z + f (K z)) xStar) (le_iInf (isMinOn_univ_iff.1 hmin))
  have hμ_bot : (⨅ z : H₁, (g z + f (K z))) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.add_eq_bot_iff]; push Not
    exact ⟨hg.ne_bot xStar, hf.ne_bot (K xStar)⟩
  obtain ⟨_, ⟨yTilde, hy_g, hy_f, hgap⟩, -⟩ :=
    fenchel_rockafellar_duality_innerₗ K hg_conv hf_conv hg.ne_bot hf.ne_bot hqual hμ_bot
  refine ⟨-yTilde, (isOperatorPrimalDualSaddle_iff_duality_gap_zero K hg hf hf_conv hf_lsc).2 ?_⟩
  rw [map_neg, neg_neg]; refine ⟨hgx, hfKx, hy_g, hy_f, ?_⟩; rw [hinf_eq] at hgap
  rw [hgap, ← EReal.coe_toReal hy_g (fenchelConjugate_ne_bot (innerₗ H₁) hgx _),
    ← EReal.coe_toReal hy_f (fenchelConjugate_ne_bot (innerₗ H₂) hfKx _)]; norm_cast; ring

/-- **Proximal fixed-point characterization of operator primal–dual saddle points.** -/
theorem isOperatorPrimalDualSaddle_iff_proximalMap_fixed (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β) (x : H₁) (y : H₂) :
    IsOperatorPrimalDualSaddle K g f x y ↔
      proximalMap g α (x - (α : ℝ) • ContinuousLinearMap.adjoint K y) = x ∧
        proximalMap (fenchelConjugate (innerₗ H₂) f) β (y + (β : ℝ) • K x) = y := by
  have hfc := isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc
  rw [isOperatorPrimalDualSaddle_iff,
    eq_comm (a := proximalMap g α (x - (α : ℝ) • ContinuousLinearMap.adjoint K y)),
    eq_proximalMap_iff_mem_moreauYosidaResolvent hg hg_conv hg_lsc hα,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hg hg_conv hα,
    show x - (α : ℝ) • ContinuousLinearMap.adjoint K y - x =
      -((α : ℝ) • ContinuousLinearMap.adjoint K y) by abel,
    smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hα).ne',
    eq_comm (a := proximalMap (fenchelConjugate (innerₗ H₂) f) β (y + (β : ℝ) • K x)),
    eq_proximalMap_iff_mem_moreauYosidaResolvent hfc
      (convex_epigraph_fenchelConjugate (innerₗ H₂) f)
      (lowerSemicontinuous_fenchelConjugate_innerₗ f) hβ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hfc
      (convex_epigraph_fenchelConjugate (innerₗ H₂) f) hβ,
    show y + (β : ℝ) • K x - y = (β : ℝ) • K x by abel,
    inv_smul_smul₀ (NNReal.coe_pos.2 hβ).ne']

end OperatorSaddlePoints

/-! ### Over-relaxed PDHG step, iterates, and metric factorization -/

section OverrelaxedPdhgDefs

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Unrelaxed Chambolle–Pock PDHG half-step on `H₁ × H₂`. -/
@[expose]
def overrelaxedPdhgHalfStep (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (α β : ℝ≥0)
    (z : H₁ × H₂) : H₁ × H₂ :=
  let xHat := proximalMap g α (z.1 - (α : ℝ) • ContinuousLinearMap.adjoint K z.2)
  (xHat, proximalMap (fenchelConjugate (innerₗ H₂) f) β
    (z.2 + (β : ℝ) • K ((2 : ℝ) • xHat - z.1)))

/-- Defining formula of `PaperLib.Optimization.overrelaxedPdhgHalfStep`. -/
theorem overrelaxedPdhgHalfStep_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (z : H₁ × H₂) : overrelaxedPdhgHalfStep K g f α β z =
      (proximalMap g α (z.1 - (α : ℝ) • ContinuousLinearMap.adjoint K z.2),
        proximalMap (fenchelConjugate (innerₗ H₂) f) β (z.2 + (β : ℝ) • K ((2 : ℝ) •
          proximalMap g α (z.1 - (α : ℝ) • ContinuousLinearMap.adjoint K z.2) - z.1))) := rfl

/-- Primal coordinate of `PaperLib.Optimization.overrelaxedPdhgHalfStep`. -/
@[simp, grind =] theorem overrelaxedPdhgHalfStep_fst (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (z : H₁ × H₂) : (overrelaxedPdhgHalfStep K g f α β z).1 =
      proximalMap g α (z.1 - (α : ℝ) • ContinuousLinearMap.adjoint K z.2) := rfl

/-- Dual coordinate of `PaperLib.Optimization.overrelaxedPdhgHalfStep` in terms of its updated
primal part. -/
@[simp, grind =] theorem overrelaxedPdhgHalfStep_snd (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (z : H₁ × H₂) : (overrelaxedPdhgHalfStep K g f α β z).2 =
      proximalMap (fenchelConjugate (innerₗ H₂) f) β
        (z.2 + (β : ℝ) • K ((2 : ℝ) • (overrelaxedPdhgHalfStep K g f α β z).1 - z.1)) := rfl

/-- Single over-relaxed PDHG step with relaxation parameter `ρ : ℝ`. -/
@[expose]
def overrelaxedPdhgStep (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal) (α β : ℝ≥0) (ρ : ℝ)
    (z : H₁ × H₂) : H₁ × H₂ :=
  let zHat := overrelaxedPdhgHalfStep K g f α β z
  ((1 - ρ) • z.1 + ρ • zHat.1, (1 - ρ) • z.2 + ρ • zHat.2)

/-- Defining formula of `PaperLib.Optimization.overrelaxedPdhgStep`. -/
theorem overrelaxedPdhgStep_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (ρ : ℝ) (z : H₁ × H₂) : overrelaxedPdhgStep K g f α β ρ z =
      ((1 - ρ) • z.1 + ρ • (overrelaxedPdhgHalfStep K g f α β z).1,
        (1 - ρ) • z.2 + ρ • (overrelaxedPdhgHalfStep K g f α β z).2) := rfl

/-- Primal coordinate of `PaperLib.Optimization.overrelaxedPdhgStep`. -/
@[simp, grind =] theorem overrelaxedPdhgStep_fst (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (ρ : ℝ) (z : H₁ × H₂) :
    (overrelaxedPdhgStep K g f α β ρ z).1 =
      (1 - ρ) • z.1 + ρ • (overrelaxedPdhgHalfStep K g f α β z).1 := rfl

/-- Dual coordinate of `PaperLib.Optimization.overrelaxedPdhgStep`. -/
@[simp, grind =] theorem overrelaxedPdhgStep_snd (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (ρ : ℝ) (z : H₁ × H₂) :
    (overrelaxedPdhgStep K g f α β ρ z).2 =
      (1 - ρ) • z.2 + ρ • (overrelaxedPdhgHalfStep K g f α β z).2 := rfl

/-- Over-relaxed PDHG iterate sequence starting at `(x₀, y₀) : H₁ × H₂`. -/
@[expose]
def overrelaxedPdhgIter (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (ρ : ℝ) (x₀ : H₁) (y₀ : H₂) : ℕ → H₁ × H₂
  | 0 => (x₀, y₀)
  | n + 1 => overrelaxedPdhgStep K g f α β ρ (overrelaxedPdhgIter K g f α β ρ x₀ y₀ n)

/-- Recursive defining formula of `PaperLib.Optimization.overrelaxedPdhgIter`. -/
theorem overrelaxedPdhgIter_def (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (f : H₂ → EReal)
    (α β : ℝ≥0) (ρ : ℝ) (x₀ : H₁) (y₀ : H₂) (n : ℕ) :
    overrelaxedPdhgIter K g f α β ρ x₀ y₀ n = Nat.casesOn n (x₀, y₀)
      (fun m ↦ overrelaxedPdhgStep K g f α β ρ (overrelaxedPdhgIter K g f α β ρ x₀ y₀ m)) := by
  cases n <;> rfl

/-- Initial value of `PaperLib.Optimization.overrelaxedPdhgIter` at step `0`. -/
@[simp, grind =] theorem overrelaxedPdhgIter_zero (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (ρ : ℝ) (x₀ : H₁) (y₀ : H₂) :
    overrelaxedPdhgIter K g f α β ρ x₀ y₀ 0 = (x₀, y₀) := rfl

/-- Successor-step recurrence of `PaperLib.Optimization.overrelaxedPdhgIter`. -/
@[simp, grind =] theorem overrelaxedPdhgIter_succ (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) (α β : ℝ≥0) (ρ : ℝ) (x₀ : H₁) (y₀ : H₂) (n : ℕ) :
    overrelaxedPdhgIter K g f α β ρ x₀ y₀ (n + 1) =
      overrelaxedPdhgStep K g f α β ρ (overrelaxedPdhgIter K g f α β ρ x₀ y₀ n) := rfl

/-- Fixed points of `overrelaxedPdhgHalfStep` are precisely operator primal–dual saddle points. -/
theorem overrelaxedPdhgHalfStep_eq_self_iff_isOperatorPrimalDualSaddle (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β) (z : H₁ × H₂) :
    overrelaxedPdhgHalfStep K g f α β z = z ↔ IsOperatorPrimalDualSaddle K g f z.1 z.2 := by
  rw [Prod.ext_iff, overrelaxedPdhgHalfStep_fst, overrelaxedPdhgHalfStep_snd,
    overrelaxedPdhgHalfStep_fst,
    isOperatorPrimalDualSaddle_iff_proximalMap_fixed K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨h1, by simpa only [h1, two_smul, add_sub_cancel_right] using h2⟩

/-- Fixed points of `overrelaxedPdhgStep` are precisely operator saddle points for `ρ ≠ 0`. -/
theorem overrelaxedPdhgStep_eq_self_iff_isOperatorPrimalDualSaddle (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β)
    {ρ : ℝ} (hρ : ρ ≠ 0) (z : H₁ × H₂) :
    overrelaxedPdhgStep K g f α β ρ z = z ↔ IsOperatorPrimalDualSaddle K g f z.1 z.2 := by
  rw [← overrelaxedPdhgHalfStep_eq_self_iff_isOperatorPrimalDualSaddle K hg hg_conv hg_lsc
    hf hf_conv hf_lsc hα hβ z, Prod.ext_iff, Prod.ext_iff, overrelaxedPdhgStep_fst,
    overrelaxedPdhgStep_snd]
  have h1 : (1 - ρ) • z.1 + ρ • (overrelaxedPdhgHalfStep K g f α β z).1 = z.1 ↔
      (overrelaxedPdhgHalfStep K g f α β z).1 = z.1 := by
    rw [show (1 - ρ) • z.1 + ρ • (overrelaxedPdhgHalfStep K g f α β z).1 =
      z.1 + ρ • ((overrelaxedPdhgHalfStep K g f α β z).1 - z.1) by module,
      add_eq_left, smul_eq_zero, or_iff_right hρ, sub_eq_zero]
  have h2 : (1 - ρ) • z.2 + ρ • (overrelaxedPdhgHalfStep K g f α β z).2 = z.2 ↔
      (overrelaxedPdhgHalfStep K g f α β z).2 = z.2 := by
    rw [show (1 - ρ) • z.2 + ρ • (overrelaxedPdhgHalfStep K g f α β z).2 =
      z.2 + ρ • ((overrelaxedPdhgHalfStep K g f α β z).2 - z.2) by module,
      add_eq_left, smul_eq_zero, or_iff_right hρ, sub_eq_zero]
  rw [h1, h2]

/-- Continuity of `overrelaxedPdhgHalfStep K g f α β` on `H₁ × H₂`. -/
theorem continuous_overrelaxedPdhgHalfStep (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (overrelaxedPdhgHalfStep K g f α β) := by
  have hfst : Continuous (fun z : H₁ × H₂ ↦ (overrelaxedPdhgHalfStep K g f α β z).1) :=
    (lipschitzWith_proximalMap hg hg_conv hg_lsc hα).continuous.comp
      (continuous_fst.sub
        (continuous_const.smul ((ContinuousLinearMap.adjoint K).continuous.comp continuous_snd)))
  exact hfst.prodMk
    ((lipschitzWith_proximalMap (isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
      (convex_epigraph_fenchelConjugate (innerₗ H₂) f)
      (lowerSemicontinuous_fenchelConjugate_innerₗ f) hβ).continuous.comp
      (continuous_snd.add (continuous_const.smul
        (K.continuous.comp ((continuous_const.smul hfst).sub continuous_fst)))))

/-- Continuity of `overrelaxedPdhgStep K g f α β ρ` on `H₁ × H₂`. -/
theorem continuous_overrelaxedPdhgStep (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β) (ρ : ℝ) :
    Continuous (overrelaxedPdhgStep K g f α β ρ) := by
  have hhalf := continuous_overrelaxedPdhgHalfStep K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ
  exact ((continuous_const.smul continuous_fst).add
      (continuous_const.smul (continuous_fst.comp hhalf))).prodMk
    ((continuous_const.smul continuous_snd).add (continuous_const.smul (continuous_snd.comp hhalf)))

/-- Self-adjoint block preconditioning metric operator `M_{K,α,β}` on `H₁ × H₂`. -/
@[expose]
def pdhgMetricApply (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (w : H₁ × H₂) : H₁ × H₂ :=
  ((α : ℝ)⁻¹ • w.1 - ContinuousLinearMap.adjoint K w.2, -K w.1 + (β : ℝ)⁻¹ • w.2)

/-- Defining formula of `PaperLib.Optimization.pdhgMetricApply`. -/
theorem pdhgMetricApply_def (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (w : H₁ × H₂) : pdhgMetricApply K α β w =
    ((α : ℝ)⁻¹ • w.1 - ContinuousLinearMap.adjoint K w.2, -K w.1 + (β : ℝ)⁻¹ • w.2) := rfl

/-- Primal coordinate of `PaperLib.Optimization.pdhgMetricApply`. -/
@[simp, grind =] theorem pdhgMetricApply_fst (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (w : H₁ × H₂) :
    (pdhgMetricApply K α β w).1 = (α : ℝ)⁻¹ • w.1 - ContinuousLinearMap.adjoint K w.2 := rfl

/-- Dual coordinate of `PaperLib.Optimization.pdhgMetricApply`. -/
@[simp, grind =] theorem pdhgMetricApply_snd (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (w : H₁ × H₂) :
    (pdhgMetricApply K α β w).2 = -K w.1 + (β : ℝ)⁻¹ • w.2 := rfl

private lemma pdhgMetricApply_smul (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (t : ℝ) (w : H₁ × H₂) :
    pdhgMetricApply K α β (t • w) = t • pdhgMetricApply K α β w := by
  refine Prod.ext ?_ ?_ <;> simp only [pdhgMetricApply_fst, pdhgMetricApply_snd,
    Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_add, smul_neg, smul_comm _ t]

/-- **Metric factorization of `overrelaxedPdhgHalfStep`.** -/
theorem overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal)
    (f : H₂ → EReal) {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β) (z : H₁ × H₂) :
    overrelaxedPdhgHalfStep K g f α β z =
      pdhgPostMetricMap K g f α β (pdhgMetricApply K α β z) := by
  have hfst : (overrelaxedPdhgHalfStep K g f α β z).1 =
      (pdhgPostMetricMap K g f α β (pdhgMetricApply K α β z)).1 := by
    rw [overrelaxedPdhgHalfStep_fst, pdhgPostMetricMap_fst, pdhgMetricApply_fst, smul_sub,
      smul_inv_smul₀ (NNReal.coe_pos.2 hα).ne']
  refine Prod.ext hfst ?_
  rw [overrelaxedPdhgHalfStep_snd, pdhgPostMetricMap_snd, ← hfst, pdhgMetricApply_snd]
  congr 1; rw [smul_add, smul_neg, smul_inv_smul₀ (NNReal.coe_pos.2 hβ).ne', map_sub, map_smul,
    smul_sub, smul_smul, mul_comm (β : ℝ) 2]; module

/-- **Lipschitz continuity of `pdhgPostMetricMap`.** -/
theorem lipschitzWith_pdhgPostMetricMap (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal}
    {α β : ℝ≥0} (hg : IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hα : 0 < α) (hβ : 0 < β) :
    LipschitzWith (α + β + 2 * α * β * ‖K‖₊) (pdhgPostMetricMap K g f α β) := by
  have hpg := lipschitzWith_proximalMap hg hg_conv hg_lsc hα
  have hpf := lipschitzWith_proximalMap (isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (lowerSemicontinuous_fenchelConjugate_innerₗ f) hβ
  rw [lipschitzWith_iff_dist_le_mul]; intro q₁ q₂
  have h2β : (0 : ℝ) ≤ 2 * (β : ℝ) := by positivity
  have h1 : ‖(pdhgPostMetricMap K g f α β q₁).1 - (pdhgPostMetricMap K g f α β q₂).1‖ ≤
      (α : ℝ) * ‖q₁ - q₂‖ := by
    have hd := (lipschitzWith_iff_dist_le_mul.1 hpg) ((α : ℝ) • q₁.1) ((α : ℝ) • q₂.1)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg α.coe_nonneg] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) α.coe_nonneg)
  have h2a : ‖(β : ℝ) • (q₁.2 - q₂.2)‖ ≤ (β : ℝ) * ‖q₁ - q₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg β.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) β.coe_nonneg
  have h2b : ‖(2 * (β : ℝ)) • K ((pdhgPostMetricMap K g f α β q₁).1 -
      (pdhgPostMetricMap K g f α β q₂).1)‖ ≤ 2 * (β : ℝ) * (‖K‖ * ((α : ℝ) * ‖q₁ - q₂‖)) := by
    rw [norm_smul, Real.norm_of_nonneg h2β]
    exact (mul_le_mul_of_nonneg_left (K.le_opNorm _) h2β).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg K)) h2β)
  have h2 : ‖(pdhgPostMetricMap K g f α β q₁).2 - (pdhgPostMetricMap K g f α β q₂).2‖ ≤
      ((β : ℝ) + 2 * (α : ℝ) * (β : ℝ) * ‖K‖) * ‖q₁ - q₂‖ := by
    have hd := (lipschitzWith_iff_dist_le_mul.1 hpf)
      ((β : ℝ) • q₁.2 + (2 * (β : ℝ)) • K (pdhgPostMetricMap K g f α β q₁).1)
      ((β : ℝ) • q₂.2 + (2 * (β : ℝ)) • K (pdhgPostMetricMap K g f α β q₂).1)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
    change ‖(pdhgPostMetricMap K g f α β q₁).2 - (pdhgPostMetricMap K g f α β q₂).2‖ ≤ _ at hd
    rw [show ((β : ℝ) • q₁.2 + (2 * (β : ℝ)) • K (pdhgPostMetricMap K g f α β q₁).1) -
        ((β : ℝ) • q₂.2 + (2 * (β : ℝ)) • K (pdhgPostMetricMap K g f α β q₂).1) =
        (β : ℝ) • (q₁.2 - q₂.2) + (2 * (β : ℝ)) • K ((pdhgPostMetricMap K g f α β q₁).1 -
          (pdhgPostMetricMap K g f α β q₂).1) by rw [map_sub, smul_sub, smul_sub]; abel] at hd
    linarith [hd.trans ((norm_add_le _ _).trans (add_le_add h2a h2b))]
  rw [dist_eq_norm, dist_eq_norm, show ((α + β + 2 * α * β * ‖K‖₊ : ℝ≥0) : ℝ) =
      (α : ℝ) + (β : ℝ) + 2 * (α : ℝ) * (β : ℝ) * ‖K‖ by push_cast; rfl]
  have hterm : 0 ≤ 2 * (α : ℝ) * (β : ℝ) * ‖K‖ := by positivity
  exact max_le (h1.trans (mul_le_mul_of_nonneg_right (by linarith [β.coe_nonneg]) (norm_nonneg _)))
    (h2.trans (mul_le_mul_of_nonneg_right (by linarith [α.coe_nonneg]) (norm_nonneg _)))

/-- **PSD metric quadratic discriminant bound** at `(α : ℝ) * β * ‖K‖ ^ 2 ≤ 1`. -/
theorem norm_sq_pdhgMetricApply_le_pdhgEnergy (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1) (w : H₁ × H₂) :
    ‖(pdhgMetricApply K α β w).1‖ ^ 2 + ‖(pdhgMetricApply K α β w).2‖ ^ 2 ≤
      4 * ((α : ℝ)⁻¹ + (β : ℝ)⁻¹) * pdhgEnergy K α β w.1 w.2 0 0 := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hβ' : (0 : ℝ) < β := NNReal.coe_pos.2 hβ
  set Λ : ℝ := (α : ℝ)⁻¹ + (β : ℝ)⁻¹; have hΛ : 0 < Λ := by positivity
  set Mw := pdhgMetricApply K α β w
  have hquad (u v : H₁ × H₂) : pdhgEnergy K α β (u.1 + v.1) (u.2 + v.2) 0 0 =
      pdhgEnergy K α β u.1 u.2 0 0 +
        (⟪u.1, (pdhgMetricApply K α β v).1⟫ + ⟪u.2, (pdhgMetricApply K α β v).2⟫) +
        pdhgEnergy K α β v.1 v.2 0 0 := by
    simp only [pdhgEnergy_def, pdhgMetricApply_fst, pdhgMetricApply_snd, sub_zero,
      norm_add_sq_real, map_add, inner_add_left, inner_add_right, inner_sub_right,
      inner_neg_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (K v.1) u.2]; field_simp [hα'.ne', hβ'.ne']; ring
  have hsymm (u v : H₁ × H₂) :
      ⟪u.1, (pdhgMetricApply K α β v).1⟫ + ⟪u.2, (pdhgMetricApply K α β v).2⟫ =
        ⟪(pdhgMetricApply K α β u).1, v.1⟫ + ⟪(pdhgMetricApply K α β u).2, v.2⟫ := by
    simp only [pdhgMetricApply_fst, pdhgMetricApply_snd, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]; ring
  have hE_up : pdhgEnergy K α β Mw.1 Mw.2 0 0 ≤ Λ * (‖Mw.1‖ ^ 2 + ‖Mw.2‖ ^ 2) := by
    have hsqrt : Real.sqrt ((α : ℝ) * (β : ℝ) * ‖K‖ ^ 2) ≤ 1 :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt hstep
    have hle := (pdhgEnergy_le_mul K hα hβ Mw.1 Mw.2 0 0).trans
      (mul_le_mul_of_nonneg_right
        (show 1 + Real.sqrt ((α : ℝ) * (β : ℝ) * ‖K‖ ^ 2) ≤ 2 by linarith) (by positivity))
    simp only [sub_zero] at hle
    rw [show 2 * (‖Mw.1‖ ^ 2 / (2 * (α : ℝ)) + ‖Mw.2‖ ^ 2 / (2 * (β : ℝ))) =
      (α : ℝ)⁻¹ * ‖Mw.1‖ ^ 2 + (β : ℝ)⁻¹ * ‖Mw.2‖ ^ 2 by field_simp [hα'.ne', hβ'.ne']] at hle
    have hnn : 0 ≤ (β : ℝ)⁻¹ * ‖Mw.1‖ ^ 2 + (α : ℝ)⁻¹ * ‖Mw.2‖ ^ 2 := by positivity
    linarith [show Λ * (‖Mw.1‖ ^ 2 + ‖Mw.2‖ ^ 2) =
      ((α : ℝ)⁻¹ * ‖Mw.1‖ ^ 2 + (β : ℝ)⁻¹ * ‖Mw.2‖ ^ 2) +
        ((β : ℝ)⁻¹ * ‖Mw.1‖ ^ 2 + (α : ℝ)⁻¹ * ‖Mw.2‖ ^ 2) by simp only [Λ]; ring]
  set t : ℝ := -(2 * Λ)⁻¹
  have hexp := hquad w (t • Mw); simp only [Prod.smul_fst, Prod.smul_snd] at hexp
  have hcross : ⟪w.1, (pdhgMetricApply K α β (t • Mw)).1⟫ +
      ⟪w.2, (pdhgMetricApply K α β (t • Mw)).2⟫ = t * (‖Mw.1‖ ^ 2 + ‖Mw.2‖ ^ 2) := by
    rw [pdhgMetricApply_smul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right,
      real_inner_smul_right, ← mul_add, hsymm w Mw, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hscale : pdhgEnergy K α β (t • Mw.1) (t • Mw.2) 0 0 =
      t ^ 2 * pdhgEnergy K α β Mw.1 Mw.2 0 0 := by
    simp only [pdhgEnergy_def, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul,
      real_inner_smul_left, real_inner_smul_right]; ring
  rw [hcross, hscale] at hexp
  have hnonneg := pdhgEnergy_nonneg K hα hβ hstep (w.1 + t • Mw.1) (w.2 + t • Mw.2) 0 0
  have hup := mul_le_mul_of_nonneg_left hE_up (sq_nonneg t)
  have ht_id : t + t ^ 2 * Λ = -(4 * Λ)⁻¹ := by simp only [t]; field_simp [hΛ.ne']; ring
  have hcomb : 0 ≤ pdhgEnergy K α β w.1 w.2 0 0 + (t + t ^ 2 * Λ) * (‖Mw.1‖ ^ 2 + ‖Mw.2‖ ^ 2) :=
    by nlinarith
  rw [ht_id] at hcomb
  have hmul := mul_le_mul_of_nonneg_left (show (4 * Λ)⁻¹ * (‖Mw.1‖ ^ 2 + ‖Mw.2‖ ^ 2) ≤
      pdhgEnergy K α β w.1 w.2 0 0 by linarith) (by positivity : (0 : ℝ) ≤ 4 * Λ)
  rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

end OverrelaxedPdhgDefs

/-! ### Over-relaxed Fejér descent, asymptotic regularity, and convergence -/

section OverrelaxedPdhgConvergence

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma pdhgMetricApply_sub (K : H₁ →L[ℝ] H₂) (α β : ℝ≥0) (u v : H₁ × H₂) :
    pdhgMetricApply K α β (u - v) = pdhgMetricApply K α β u - pdhgMetricApply K α β v := by
  refine Prod.ext ?_ ?_ <;>
    simp only [pdhgMetricApply_fst, pdhgMetricApply_snd, Prod.fst_sub, Prod.snd_sub,
      smul_sub, map_sub] <;> abel

private lemma norm_sq_pdhgMetricApply_sub_le (K : H₁ →L[ℝ] H₂) {α β : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1) (u v : H₁ × H₂) :
    ‖pdhgMetricApply K α β u - pdhgMetricApply K α β v‖ ^ 2 ≤
      4 * ((α : ℝ)⁻¹ + (β : ℝ)⁻¹) * pdhgEnergy K α β u.1 u.2 v.1 v.2 := by
  rw [← pdhgMetricApply_sub]
  have hbd := norm_sq_pdhgMetricApply_le_pdhgEnergy K hα hβ hstep (u - v)
  rw [show pdhgEnergy K α β (u - v).1 (u - v).2 0 0 = pdhgEnergy K α β u.1 u.2 v.1 v.2 by
    simp [pdhgEnergy_def]] at hbd
  set q := pdhgMetricApply K α β (u - v)
  have hmax : ‖q‖ ^ 2 ≤ ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact hmax.trans hbd

private lemma tendsto_zero_of_contraction_rec {a e : ℕ → ℝ} {r : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrec : ∀ k, a (k + 1) ≤ r * a k + e k) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢; intro ε hε; have h1r : 0 < 1 - r := sub_pos.2 hr1
  obtain ⟨N, hN⟩ := he ((1 - r) * ε / 2) (by positivity)
  have he_le : ∀ k ≥ N, e k ≤ (1 - r) * ε / 2 := fun k hk ↦ by
    have hdist := hN k hk; rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (e k)).trans hdist.le
  have hiter : ∀ m, a (N + m) ≤ r ^ m * a N + (1 - r ^ m) * (ε / 2) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (N + (m + 1)) = a (N + m + 1) := by rw [Nat.add_assoc]
        _ ≤ r * a (N + m) + e (N + m) := hrec (N + m)
        _ ≤ r * (r ^ m * a N + (1 - r ^ m) * (ε / 2)) + (1 - r) * ε / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hr0) (he_le _ (Nat.le_add_right N m))
        _ = r ^ (m + 1) * a N + (1 - r ^ (m + 1)) * (ε / 2) := by rw [pow_succ']; ring
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 (by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (a N))) (ε / 2) (half_pos hε)
  refine ⟨N + M, fun n hn ↦ ?_⟩; set m := n - N
  have hnm : n = N + m := (Nat.add_sub_of_le (le_trans (Nat.le_add_right N M) hn)).symm
  have hrm : r ^ m * a N < ε / 2 := by
    have hd := hM m (Nat.le_sub_of_add_le' hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 m) (ha N))] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n), hnm]
  have h1mr : (1 - r ^ m) * (ε / 2) ≤ ε / 2 := by nlinarith [pow_nonneg hr0 m]
  linarith [hiter m]

/-- **One-step over-relaxed Fejér descent.** -/
theorem pdhgEnergy_step_le (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal}
    {α β : ℝ≥0} (hg : IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hα : 0 < α) (hβ : 0 < β) {xStar : H₁} {yStar : H₂}
    (hsad : IsOperatorPrimalDualSaddle K g f xStar yStar) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : H₁ × H₂) :
    let zHat := overrelaxedPdhgHalfStep K g f α β z
    let zPlus := overrelaxedPdhgStep K g f α β ρ z
    pdhgEnergy K α β zPlus.1 zPlus.2 xStar yStar +
        ρ * (2 - ρ) * pdhgEnergy K α β z.1 z.2 zHat.1 zHat.2 ≤
      pdhgEnergy K α β z.1 z.2 xStar yStar := by
  dsimp only; have hα_ne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
  have hβ_ne : (β : ℝ) ≠ 0 := (NNReal.coe_pos.2 hβ).ne'
  set x := z.1; set y := z.2; set zHat := overrelaxedPdhgHalfStep K g f α β z
  set xHat := zHat.1; set yHat := zHat.2; set zPlus := overrelaxedPdhgStep K g f α β ρ z
  have hxHat_sub : ((α : ℝ)⁻¹ • (x - xHat) - ContinuousLinearMap.adjoint K y) ∈
      subdifferential (innerₗ H₁) g xHat := by
    have h := smul_sub_proximalMap_mem_subdifferential hg hg_conv hg_lsc hα
      (x - (α : ℝ) • ContinuousLinearMap.adjoint K y)
    rwa [show x - (α : ℝ) • ContinuousLinearMap.adjoint K y -
      proximalMap g α (x - (α : ℝ) • ContinuousLinearMap.adjoint K y) =
      (x - xHat) - (α : ℝ) • ContinuousLinearMap.adjoint K y by
        rw [← overrelaxedPdhgHalfStep_fst]; abel, smul_sub, inv_smul_smul₀ hα_ne] at h
  have hyHat_sub : ((β : ℝ)⁻¹ • (y - yHat) + K ((2 : ℝ) • xHat - x)) ∈
      subdifferential (innerₗ H₂) (fenchelConjugate (innerₗ H₂) f) yHat := by
    have h := smul_sub_proximalMap_mem_subdifferential
      (isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
      (convex_epigraph_fenchelConjugate (innerₗ H₂) f)
      (lowerSemicontinuous_fenchelConjugate_innerₗ f) hβ (y + (β : ℝ) • K ((2 : ℝ) • xHat - x))
    rw [show proximalMap (fenchelConjugate (innerₗ H₂) f) β
      (y + (β : ℝ) • K ((2 : ℝ) • xHat - x)) = yHat from
      (overrelaxedPdhgHalfStep_snd K g f α β z).symm] at h
    rwa [show y + (β : ℝ) • K ((2 : ℝ) • xHat - x) - yHat =
      (y - yHat) + (β : ℝ) • K ((2 : ℝ) • xHat - x) by abel, smul_add, inv_smul_smul₀ hβ_ne] at h
  have hmg := apply_le_apply_of_mem_subdifferential (innerₗ H₁) hsad.1 hxHat_sub
  have hmfc := apply_le_apply_of_mem_subdifferential (innerₗ H₂) hsad.2 hyHat_sub
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_sub_right,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right] at hmg
  have hm1 : ⟪yHat - yStar, K xStar⟫ = ⟪K xStar, yHat - yStar⟫ := real_inner_comm _ _
  have hm2 : ⟪yHat - yStar, K ((2 : ℝ) • xHat - x)⟫ =
      2 * ⟪K xHat, yHat - yStar⟫ - ⟪K x, yHat - yStar⟫ := by
    rw [real_inner_comm, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_add_right, real_inner_smul_right,
    hm1, hm2] at hmfc
  have hmono : 0 ≤ (α : ℝ)⁻¹ * ⟪xHat - xStar, x - xHat⟫ + (β : ℝ)⁻¹ * ⟪yHat - yStar, y - yHat⟫ -
      ⟪K (xHat - xStar), y - yHat⟫ - ⟪K (x - xHat), yHat - yStar⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right] at hmg hmfc ⊢; linarith
  have hdx : zPlus.1 - xStar = (x - xStar) - ρ • (x - xHat) := by
    simp only [zPlus, overrelaxedPdhgStep_fst, x, xHat]; module
  have hdy : zPlus.2 - yStar = (y - yStar) - ρ • (y - yHat) := by
    simp only [zPlus, overrelaxedPdhgStep_snd, y, yHat]; module
  have hnx : ‖zPlus.1 - xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 - 2 * ρ * (⟪xHat - xStar, x - xHat⟫ +
      ‖x - xHat‖ ^ 2) + ρ ^ 2 * ‖x - xHat‖ ^ 2 := by
    rw [hdx, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      show x - xStar = (xHat - xStar) + (x - xHat) by abel, inner_add_left,
      real_inner_self_eq_norm_sq]; ring
  have hny : ‖zPlus.2 - yStar‖ ^ 2 = ‖y - yStar‖ ^ 2 - 2 * ρ * (⟪yHat - yStar, y - yHat⟫ +
      ‖y - yHat‖ ^ 2) + ρ ^ 2 * ‖y - yHat‖ ^ 2 := by
    rw [hdy, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      show y - yStar = (yHat - yStar) + (y - yHat) by abel, inner_add_left,
      real_inner_self_eq_norm_sq]; ring
  have hnk : ⟪K (zPlus.1 - xStar), zPlus.2 - yStar⟫ = ⟪K (x - xStar), y - yStar⟫ -
      ρ * (⟪K (xHat - xStar), y - yHat⟫ + ⟪K (x - xHat), y - yHat⟫) -
      ρ * (⟪K (x - xHat), yHat - yStar⟫ + ⟪K (x - xHat), y - yHat⟫) +
      ρ ^ 2 * ⟪K (x - xHat), y - yHat⟫ := by
    rw [hdx, hdy, show x - xStar = (xHat - xStar) + (x - xHat) by abel,
      show y - yStar = (yHat - yStar) + (y - yHat) by abel, map_sub, map_add, map_smul]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hid : pdhgEnergy K α β zPlus.1 zPlus.2 xStar yStar +
      ρ * (2 - ρ) * pdhgEnergy K α β x y xHat yHat +
      ρ * ((α : ℝ)⁻¹ * ⟪xHat - xStar, x - xHat⟫ + (β : ℝ)⁻¹ * ⟪yHat - yStar, y - yHat⟫ -
        ⟪K (xHat - xStar), y - yHat⟫ - ⟪K (x - xHat), yHat - yStar⟫) =
      pdhgEnergy K α β x y xStar yStar := by
    rw [pdhgEnergy_def, pdhgEnergy_def, pdhgEnergy_def, hnx, hny, hnk]
    field_simp [hα_ne, hβ_ne]; ring
  nlinarith

/-- Monotonicity (`Antitone`) of `k ↦ pdhgEnergy K α β (z k).1 (z k).2 xStar yStar`. -/
theorem antitone_pdhgEnergy_iter (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal}
    {α β : ℝ≥0} (hg : IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hα : 0 < α) (hβ : 0 < β) (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) {xStar : H₁} {yStar : H₂}
    (hsad : IsOperatorPrimalDualSaddle K g f xStar yStar) (x₀ : H₁) (y₀ : H₂) :
    Antitone (fun k ↦ pdhgEnergy K α β (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).1
      (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).2 xStar yStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [overrelaxedPdhgIter_succ]
    have hdesc := pdhgEnergy_step_le K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ hsad hρ0
      (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)
    have hnn := pdhgEnergy_nonneg K hα hβ hstep
      (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).1 (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).2
      (overrelaxedPdhgHalfStep K g f α β (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)).1
      (overrelaxedPdhgHalfStep K g f α β (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)).2
    have hcoef : 0 ≤ ρ * (2 - ρ) := mul_nonneg hρ0 (sub_nonneg.2 hρ2)
    nlinarith

/-- Telescoping bound on the sum of half-step energies along `overrelaxedPdhgIter`. -/
theorem sum_pdhgEnergy_step_le (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal}
    {α β : ℝ≥0} (hg : IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hα : 0 < α) (hβ : 0 < β) (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {xStar : H₁} {yStar : H₂}
    (hsad : IsOperatorPrimalDualSaddle K g f xStar yStar) (x₀ : H₁) (y₀ : H₂) (N : ℕ) :
    ∑ k ∈ Finset.range N, ρ * (2 - ρ) * pdhgEnergy K α β
      (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).1 (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k).2
      (overrelaxedPdhgHalfStep K g f α β (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)).1
      (overrelaxedPdhgHalfStep K g f α β (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)).2 ≤
      pdhgEnergy K α β x₀ y₀ xStar yStar := by
  set z := overrelaxedPdhgIter K g f α β ρ x₀ y₀
  have htel : ∀ M : ℕ, (∑ k ∈ Finset.range M, ρ * (2 - ρ) * pdhgEnergy K α β (z k).1 (z k).2
      (overrelaxedPdhgHalfStep K g f α β (z k)).1 (overrelaxedPdhgHalfStep K g f α β (z k)).2) +
      pdhgEnergy K α β (z M).1 (z M).2 xStar yStar ≤ pdhgEnergy K α β x₀ y₀ xStar yStar := by
    intro M; induction M with
    | zero => simp [z]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hdesc := pdhgEnergy_step_le K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ hsad hρ0 (z m)
      rw [← overrelaxedPdhgIter_succ] at hdesc; linarith
  linarith [htel N, pdhgEnergy_nonneg K hα hβ hstep (z N).1 (z N).2 xStar yStar]

/-- **General Hilbert-space boundedness and asymptotic regularity** (no `[FiniteDimensional]`) for
over-relaxed PDHG across `(α : ℝ) * β * ‖K‖ ^ 2 ≤ 1` and `0 < ρ < 2`. -/
theorem tendsto_norm_overrelaxedPdhgIter_sub_zero (K : H₁ →L[ℝ] H₂)
    {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0} (hg : IsProper g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    (hf : IsProper f) (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hβ : 0 < β)
    (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    {xStar : H₁} {yStar : H₂} (hsad : IsOperatorPrimalDualSaddle K g f xStar yStar)
    (x₀ : H₁) (y₀ : H₂) :
    let z := overrelaxedPdhgIter K g f α β ρ x₀ y₀
    let zHat := fun k ↦ overrelaxedPdhgHalfStep K g f α β (z k)
    (∃ R : ℝ, ∀ k, ‖z k‖ ≤ R) ∧
      Tendsto (fun k ↦ ‖(z k).1 - (zHat k).1‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(z k).2 - (zHat k).2‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(z (k + 1)).1 - (z k).1‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖(z (k + 1)).2 - (z k).2‖) atTop (𝓝 0) := by
  dsimp only; set z := overrelaxedPdhgIter K g f α β ρ x₀ y₀
  set zHat := fun k ↦ overrelaxedPdhgHalfStep K g f α β (z k)
  set zStar : H₁ × H₂ := (xStar, yStar); set L : ℝ≥0 := α + β + 2 * α * β * ‖K‖₊
  have hLip := lipschitzWith_pdhgPostMetricMap K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ
  have hfix : overrelaxedPdhgHalfStep K g f α β zStar = zStar :=
    (overrelaxedPdhgHalfStep_eq_self_iff_isOperatorPrimalDualSaddle K hg hg_conv hg_lsc
      hf hf_conv hf_lsc hα hβ zStar).2 hsad
  set C_M : ℝ := 4 * ((α : ℝ)⁻¹ + (β : ℝ)⁻¹)
  have hCM_pos : 0 < C_M := by
    have : (0 : ℝ) < α := NNReal.coe_pos.2 hα
    have : (0 : ℝ) < β := NNReal.coe_pos.2 hβ; positivity
  set r : ℝ := |1 - ρ|; have hr0 : 0 ≤ r := abs_nonneg _
  have hr1 : r < 1 := abs_lt.2 ⟨by linarith, by linarith⟩; have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hbdd : ∃ R : ℝ, ∀ k, ‖z k‖ ≤ R := by
    set E₀ := pdhgEnergy K α β x₀ y₀ xStar yStar
    set Rhat : ℝ := ‖zStar‖ + (L : ℝ) * Real.sqrt (C_M * E₀)
    have hhat_bd : ∀ k, ‖zHat k‖ ≤ Rhat := fun k ↦ by
      have hEk := antitone_pdhgEnergy_iter K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ hstep
        hρ0.le hρ2.le hsad x₀ y₀ (Nat.zero_le k)
      have hM_le : ‖pdhgMetricApply K α β (z k) - pdhgMetricApply K α β zStar‖ ≤
          Real.sqrt (C_M * E₀) := Real.le_sqrt_of_sq_le
        ((norm_sq_pdhgMetricApply_sub_le K hα hβ hstep (z k) zStar).trans
          (mul_le_mul_of_nonneg_left hEk hCM_pos.le))
      have hd := (lipschitzWith_iff_dist_le_mul.1 hLip)
        (pdhgMetricApply K α β (z k)) (pdhgMetricApply K α β zStar)
      rw [← overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ (z k),
        ← overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ zStar, hfix,
        dist_eq_norm, dist_eq_norm] at hd
      have htri := norm_add_le (zHat k - zStar) zStar; rw [sub_add_cancel] at htri
      linarith [hd.trans (mul_le_mul_of_nonneg_left hM_le L.coe_nonneg)]
    set R := max ‖z 0‖ (ρ * Rhat / (1 - r)); refine ⟨R, fun k ↦ ?_⟩
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      rw [show z (k + 1) = (1 - ρ) • z k + ρ • zHat k by
        ext <;> simp [z, overrelaxedPdhgIter_succ, overrelaxedPdhgStep_fst,
          overrelaxedPdhgStep_snd, zHat]]
      have h1 := (norm_add_le ((1 - ρ) • z k) (ρ • zHat k)).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hρ0.le])
      have h2 : ρ * Rhat ≤ (1 - r) * R := (div_le_iff₀' h1r).1 (le_max_right _ _)
      have h3 := add_le_add (mul_le_mul_of_nonneg_left ih hr0)
        (mul_le_mul_of_nonneg_left (hhat_bd k) hρ0.le)
      linarith
  have hcoef_pos : 0 < ρ * (2 - ρ) := mul_pos hρ0 (sub_pos.2 hρ2)
  have hsum_step := summable_of_sum_range_le
    (fun k ↦ mul_nonneg hcoef_pos.le
      (pdhgEnergy_nonneg K hα hβ hstep (z k).1 (z k).2 (zHat k).1 (zHat k).2))
    (sum_pdhgEnergy_step_le K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ hstep hρ0.le hsad x₀ y₀)
  have hE_zero : Tendsto (fun k ↦ pdhgEnergy K α β (z k).1 (z k).2 (zHat k).1 (zHat k).2)
      atTop (𝓝 0) := by
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hcoef_pos.ne', one_mul] using
      hsum_step.tendsto_atTop_zero.const_mul (ρ * (2 - ρ))⁻¹
  have hM_diff_zero : Tendsto (fun k ↦ ‖pdhgMetricApply K α β (z k) -
      pdhgMetricApply K α β (zHat k)‖) atTop (𝓝 0) := by
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ norm_sq_pdhgMetricApply_sub_le K hα hβ hstep (z k) (zHat k))
      (by simpa only [mul_zero] using hE_zero.const_mul C_M)
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have he_zero : Tendsto (fun k ↦ ‖zHat k - zHat (k + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hM_diff_zero.const_mul ((L : ℝ) * ρ))
    have hM_step : pdhgMetricApply K α β (z k) - pdhgMetricApply K α β (z (k + 1)) =
        ρ • (pdhgMetricApply K α β (z k) - pdhgMetricApply K α β (zHat k)) := by
      rw [← pdhgMetricApply_sub, show z k - z (k + 1) = ρ • (z k - zHat k) by
        ext <;> simp [z, overrelaxedPdhgIter_succ, overrelaxedPdhgStep_fst,
          overrelaxedPdhgStep_snd, zHat] <;> module, pdhgMetricApply_smul, pdhgMetricApply_sub]
    have hd := (lipschitzWith_iff_dist_le_mul.1 hLip)
      (pdhgMetricApply K α β (z k)) (pdhgMetricApply K α β (z (k + 1)))
    rw [← overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ (z k),
      ← overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ (z (k + 1)),
      dist_eq_norm, dist_eq_norm, hM_step, norm_smul, Real.norm_of_nonneg hρ0.le] at hd; linarith
  have hdiff_zero : Tendsto (fun k ↦ ‖z k - zHat k‖) atTop (𝓝 0) :=
    tendsto_zero_of_contraction_rec (fun _ ↦ norm_nonneg _) hr0 hr1 (fun k ↦ by
      rw [show z (k + 1) - zHat (k + 1) = (1 - ρ) • (z k - zHat k) + (zHat k - zHat (k + 1)) by
        ext <;> simp [z, overrelaxedPdhgIter_succ, overrelaxedPdhgStep_fst,
          overrelaxedPdhgStep_snd, zHat] <;> module]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])) he_zero
  have hfst_hat : Tendsto (fun k ↦ ‖(z k).1 - (zHat k).1‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ le_max_left _ _) hdiff_zero
  have hsnd_hat : Tendsto (fun k ↦ ‖(z k).2 - (zHat k).2‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ le_max_right _ _) hdiff_zero
  refine ⟨hbdd, hfst_hat, hsnd_hat, ?_, ?_⟩
  · have heq : (fun k ↦ ‖(z (k + 1)).1 - (z k).1‖) = fun k ↦ ρ * ‖(z k).1 - (zHat k).1‖ := by
      funext k; rw [show (z (k + 1)).1 - (z k).1 = (-ρ) • ((z k).1 - (zHat k).1) by
        simp only [z, overrelaxedPdhgIter_succ, overrelaxedPdhgStep_fst, zHat]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0]
    rw [heq]; simpa only [mul_zero] using hfst_hat.const_mul ρ
  · have heq : (fun k ↦ ‖(z (k + 1)).2 - (z k).2‖) = fun k ↦ ρ * ‖(z k).2 - (zHat k).2‖ := by
      funext k; rw [show (z (k + 1)).2 - (z k).2 = (-ρ) • ((z k).2 - (zHat k).2) by
        simp only [z, overrelaxedPdhgIter_succ, overrelaxedPdhgStep_snd, zHat]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρ0]
    rw [heq]; simpa only [mul_zero] using hsnd_hat.const_mul ρ

/-- **Finite-dimensional convergence of over-relaxed PDHG up to `(α : ℝ) * β * ‖K‖ ^ 2 = 1`.** -/
theorem tendsto_overrelaxedPdhgIter [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {g : H₁ → EReal} {f : H₂ → EReal} {α β : ℝ≥0}
    (hg : IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hf : IsProper f)
    (hf_conv : Convex ℝ {q : H₂ × ℝ | f q.1 ≤ q.2}) (hf_lsc : LowerSemicontinuous f)
    (hα : 0 < α) (hβ : 0 < β) (hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ≤ 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (hex : ∃ xStar : H₁, ∃ yStar : H₂, IsOperatorPrimalDualSaddle K g f xStar yStar)
    (x₀ : H₁) (y₀ : H₂) :
    ∃ xHat : H₁, ∃ yHat : H₂, IsOperatorPrimalDualSaddle K g f xHat yHat ∧
      Tendsto (overrelaxedPdhgIter K g f α β ρ x₀ y₀) atTop (𝓝 (xHat, yHat)) ∧
      Tendsto (fun k ↦ overrelaxedPdhgHalfStep K g f α β
        (overrelaxedPdhgIter K g f α β ρ x₀ y₀ k)) atTop (𝓝 (xHat, yHat)) := by
  obtain ⟨xStar, yStar, hsad⟩ := hex; set z := overrelaxedPdhgIter K g f α β ρ x₀ y₀
  set zHat := fun k ↦ overrelaxedPdhgHalfStep K g f α β (z k)
  obtain ⟨⟨R, hR⟩, hfst_hat, hsnd_hat, -, -⟩ :=
    tendsto_norm_overrelaxedPdhgIter_sub_zero K hg hg_conv hg_lsc hf hf_conv hf_lsc
      hα hβ hstep hρ0 hρ2 hsad x₀ y₀
  obtain ⟨pHat, _, κ, hκ_mono, hκ_lim⟩ := (isCompact_closedBall (0 : H₁ × H₂) R).tendsto_subseq
    fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR k
  have hdiff_zero : Tendsto (fun k ↦ z k - zHat k) atTop (𝓝 (0 : H₁ × H₂)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum := hfst_hat.add hsnd_hat; rw [add_zero] at hsum
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))) hsum
  have hκ_hat₁ : Tendsto (fun j ↦ zHat (κ j)) atTop (𝓝 pHat) := by
    have hsub : Tendsto (fun j ↦ z (κ j) - (z (κ j) - zHat (κ j))) atTop (𝓝 (pHat - 0)) :=
      hκ_lim.sub (hdiff_zero.comp hκ_mono.tendsto_atTop)
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hκ_hat₂ : Tendsto (fun j ↦ zHat (κ j)) atTop (𝓝 (overrelaxedPdhgHalfStep K g f α β pHat)) :=
    ((continuous_overrelaxedPdhgHalfStep K hg hg_conv hg_lsc hf hf_conv hf_lsc hα hβ).tendsto
      pHat).comp hκ_lim
  have hpHat_fix : overrelaxedPdhgHalfStep K g f α β pHat = pHat :=
    tendsto_nhds_unique hκ_hat₂ hκ_hat₁
  have hpHat_sad : IsOperatorPrimalDualSaddle K g f pHat.1 pHat.2 :=
    (overrelaxedPdhgHalfStep_eq_self_iff_isOperatorPrimalDualSaddle K hg hg_conv hg_lsc
      hf hf_conv hf_lsc hα hβ pHat).1 hpHat_fix
  let E : ℕ → ℝ := fun k ↦ pdhgEnergy K α β (z k).1 (z k).2 pHat.1 pHat.2
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hlim := tendsto_atTop_ciInf (antitone_pdhgEnergy_iter K hg hg_conv hg_lsc hf hf_conv hf_lsc
      hα hβ hstep hρ0.le hρ2.le hpHat_sad x₀ y₀)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact pdhgEnergy_nonneg K hα hβ hstep _ _ _ _⟩
    have hc := (continuous_pdhgEnergy K α β pHat.1 pHat.2).tendsto pHat
    rw [pdhgEnergy_self] at hc
    rwa [tendsto_nhds_unique (hlim.comp hκ_mono.tendsto_atTop) (hc.comp hκ_lim)] at hlim
  have hM_lim : Tendsto (fun k ↦ pdhgMetricApply K α β (z k)) atTop
      (𝓝 (pdhgMetricApply K α β pHat)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq := squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ norm_sq_pdhgMetricApply_sub_le K hα hβ hstep (z k) pHat)
      (by simpa only [mul_zero] using hE_lim.const_mul (4 * ((α : ℝ)⁻¹ + (β : ℝ)⁻¹)))
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hzHat_lim : Tendsto zHat atTop (𝓝 pHat) := by
    have hcomp := ((lipschitzWith_pdhgPostMetricMap K hg hg_conv hg_lsc hf hf_conv hf_lsc
      hα hβ).continuous.tendsto (pdhgMetricApply K α β pHat)).comp hM_lim
    rw [← overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ pHat, hpHat_fix] at hcomp
    exact hcomp.congr fun k ↦ (overrelaxedPdhgHalfStep_eq_pdhgPostMetricMap K g f hα hβ (z k)).symm
  have hz_lim : Tendsto z atTop (𝓝 pHat) := by
    simpa only [add_sub_cancel, add_zero] using hzHat_lim.add hdiff_zero
  exact ⟨pHat.1, pHat.2, hpHat_sad, hz_lim, hzHat_lim⟩

end OverrelaxedPdhgConvergence

/-! ### Nontrivial boundary-equality witness and parameter-sharpness counterexamples -/

section WitnessesAndSharpness

private lemma zero_triple_pdhg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsProper (0 : H → EReal) ∧ Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨isProper_coe (fun _ : H ↦ (0 : ℝ)), ?_, continuous_const.lowerSemicontinuous⟩
  have heq : (0 : H → EReal) = erealIndicator univ := erealIndicator_univ.symm
  rw [heq]; exact convex_epigraph_erealIndicator_iff.2 convex_univ

private lemma proximalMap_zero_pdhg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) : proximalMap (0 : H → EReal) τ x = x := by
  have ⟨h0_prop, h0_conv, h0_lsc⟩ := zero_triple_pdhg (H := H)
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent h0_prop h0_conv h0_lsc hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential h0_prop h0_conv hτ, sub_self, smul_zero,
    zero_mem_subdifferential_iff_forall_le (innerₗ H) h0_prop]
  exact fun _ ↦ le_rfl

private lemma proximalMap_erealIndicator_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalMap (erealIndicator ({0} : Set H)) τ x = 0 := by
  have hp : IsProper (erealIndicator ({0} : Set H)) :=
    isProper_erealIndicator_iff.2 (singleton_nonempty 0)
  have hc : Convex ℝ {p : H × ℝ | erealIndicator ({0} : Set H) p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hl : LowerSemicontinuous (erealIndicator ({0} : Set H)) :=
    lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  rw [eq_comm, eq_proximalMap_iff_mem_moreauYosidaResolvent hp hc hl hτ,
    mem_moreauYosidaResolvent_iff_mem_subdifferential hp hc hτ, mem_subdifferential_iff]
  refine ⟨erealIndicator_ne_bot _ 0, by simp, fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [erealIndicator_of_mem (mem_singleton 0), erealIndicator_of_notMem (by simpa using hz)]
    exact le_top

private lemma fenchelConjugate_zero_inner_real :
    fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal) = erealIndicator ({0} : Set ℝ) := by
  ext y; rcases eq_or_ne y 0 with rfl | hy
  · simp [fenchelConjugate_apply]
  · rw [erealIndicator_of_notMem (by simpa using hy), eq_top_iff]
    refine le_of_not_gt fun hlt ↦ ?_
    have hbot := fenchelConjugate_ne_bot (innerₗ ℝ) (x := 0) (by simp : (0 : ℝ → EReal) 0 ≠ ⊤) y
    set r := (fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal) y).toReal
    have hcoe : fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal) y = (r : EReal) :=
      (EReal.coe_toReal hlt.ne hbot).symm
    have hle := sub_le_fenchelConjugate (innerₗ ℝ) (0 : ℝ → EReal) ((r + 1) / y) y
    simp only [innerₗ_apply_apply, Pi.zero_apply, sub_zero, RCLike.inner_apply, conj_trivial]
      at hle
    rw [show y * ((r + 1) / y) = r + 1 by field_simp [hy], hcoe, EReal.coe_le_coe_iff] at hle
    linarith

/-- **Positive boundary-equality witness with over-relaxation (`ρ = 3 / 2`) and `K = 2 • id`.** -/
private theorem overrelaxedPdhgIter_boundary_witness :
    let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal); let f : ℝ → EReal := 0
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩; let β : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ρ : ℝ := 3 / 2
    IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
    IsProper f ∧ Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} ∧ LowerSemicontinuous f ∧
    0 < α ∧ 0 < β ∧ (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 = 1 ∧ 0 < ρ ∧ ρ < 2 ∧
    pdhgEnergy K α β 1 1 0 0 = 0 ∧
    (∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0) ∧
    Tendsto (overrelaxedPdhgIter K g f α β ρ 1 1) atTop (𝓝 (0, 0)) ∧
    Tendsto (fun k ↦ overrelaxedPdhgHalfStep K g f α β
      (overrelaxedPdhgIter K g f α β ρ 1 1 k)) atTop (𝓝 (0, 0)) := by
  dsimp only; set K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set g : ℝ → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal); set f : ℝ → EReal := 0
  set α : ℝ≥0 := ⟨1 / 2, by norm_num⟩; set β : ℝ≥0 := ⟨1 / 2, by norm_num⟩; set ρ : ℝ := 3 / 2
  have hα : 0 < α := by change (0 : ℝ) < 1 / 2; norm_num
  have hβ : 0 < β := by change (0 : ℝ) < 1 / 2; norm_num
  have hstep_eq : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 = 1 := by
    rw [show ‖K‖ = 2 by simp [K, norm_smul]]; change (1 / 2 : ℝ) * (1 / 2 : ℝ) * 2 ^ 2 = 1; norm_num
  have hρ0 : (0 : ℝ) < ρ := by norm_num [ρ]
  have hρ2 : ρ < 2 := by norm_num [ρ]
  have ⟨hf_prop, hf_conv, hf_lsc⟩ := zero_triple_pdhg (H := ℝ)
  have hE_deg : pdhgEnergy K α β 1 1 0 0 = 0 := by
    simp only [pdhgEnergy_def, K, sub_zero, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      norm_one]
    change 1 ^ 2 / (2 * (1 / 2 : ℝ)) + 1 ^ 2 / (2 * (1 / 2 : ℝ)) - ⟪(2 : ℝ) * 1, 1⟫ = 0
    simp only [RCLike.inner_apply, conj_trivial]; norm_num
  have hsad_iff : ∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0 := fun x y ↦ by
    rw [isOperatorPrimalDualSaddle_iff_proximalMap_fixed K isProper_half_norm_sq
      convex_epigraph_half_norm_sq lowerSemicontinuous_half_norm_sq hf_prop hf_conv hf_lsc hα hβ,
      fenchelConjugate_zero_inner_real, proximalMap_erealIndicator_singleton_zero hβ,
      proximalMap_half_norm_sq]
    refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩
    rw [← hy, map_zero, smul_zero, sub_zero, smul_eq_mul,
      show (1 + (α : ℝ))⁻¹ = 2 / 3 by change (1 + (1 / 2 : ℝ))⁻¹ = 2 / 3; norm_num] at hx
    exact ⟨by linarith, hy.symm⟩
  obtain ⟨xHat, yHat, hsadHat, hz, hzHat⟩ := tendsto_overrelaxedPdhgIter K isProper_half_norm_sq
    convex_epigraph_half_norm_sq lowerSemicontinuous_half_norm_sq hf_prop hf_conv hf_lsc
    hα hβ hstep_eq.le hρ0 hρ2 ⟨0, 0, (hsad_iff 0 0).2 ⟨rfl, rfl⟩⟩ 1 1
  obtain ⟨rfl, rfl⟩ := (hsad_iff xHat yHat).1 hsadHat
  exact ⟨isProper_half_norm_sq, convex_epigraph_half_norm_sq, lowerSemicontinuous_half_norm_sq,
    hf_prop, hf_conv, hf_lsc, hα, hβ, hstep_eq, hρ0, hρ2, hE_deg, hsad_iff, hz, hzHat⟩

/-- **Sharpness counterexample at the relaxation boundary `ρ = 2`.** -/
theorem overrelaxedPdhgIter_rho_two_not_convergent :
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := erealIndicator ({0} : Set ℝ); let f : ℝ → EReal := 0
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩; let β : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
    IsProper f ∧ Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} ∧ LowerSemicontinuous f ∧
    0 < α ∧ 0 < β ∧ (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 < 1 ∧
    (∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0) ∧
    (∀ k, overrelaxedPdhgIter K g f α β 2 1 0 k = ((-1 : ℝ) ^ k, 0)) ∧
    ¬ ∃ p : ℝ × ℝ, Tendsto (overrelaxedPdhgIter K g f α β 2 1 0) atTop (𝓝 p) := by
  dsimp only; set K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set g : ℝ → EReal := erealIndicator ({0} : Set ℝ); set f : ℝ → EReal := 0
  set α : ℝ≥0 := ⟨1 / 2, by norm_num⟩; set β : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hα : 0 < α := by change (0 : ℝ) < 1 / 2; norm_num
  have hβ : 0 < β := by change (0 : ℝ) < 1 / 2; norm_num
  have hstep : (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 < 1 := by
    simp only [K, ContinuousLinearMap.norm_id]
    change (1 / 2 : ℝ) * (1 / 2 : ℝ) * 1 ^ 2 < 1; norm_num
  have hg_prop : IsProper g := isProper_erealIndicator_iff.2 (singleton_nonempty 0)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have ⟨hf_prop, hf_conv, hf_lsc⟩ := zero_triple_pdhg (H := ℝ)
  have hsad_iff : ∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0 := fun x y ↦ by
    rw [isOperatorPrimalDualSaddle_iff_proximalMap_fixed K hg_prop hg_conv hg_lsc
      hf_prop hf_conv hf_lsc hα hβ, fenchelConjugate_zero_inner_real,
      proximalMap_erealIndicator_singleton_zero hα, proximalMap_erealIndicator_singleton_zero hβ]
    tauto
  have hiter : ∀ k, overrelaxedPdhgIter K g f α β 2 1 0 k = ((-1 : ℝ) ^ k, 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [overrelaxedPdhgIter_succ, ih, overrelaxedPdhgStep_def, overrelaxedPdhgHalfStep_fst,
        overrelaxedPdhgHalfStep_snd, fenchelConjugate_zero_inner_real,
        proximalMap_erealIndicator_singleton_zero hα, proximalMap_erealIndicator_singleton_zero hβ]
      ext <;> simp [pow_succ']; ring
  refine ⟨hg_prop, hg_conv, hg_lsc, hf_prop, hf_conv, hf_lsc, hα, hβ, hstep, hsad_iff, hiter, ?_⟩
  rintro ⟨p, hp⟩
  have hfst := continuous_fst.continuousAt.tendsto.comp hp
  have heven : Tendsto (fun m ↦ (overrelaxedPdhgIter K g f α β 2 1 0 (2 * m)).1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_; rw [hiter (2 * m)]; simp [pow_mul]
  have hodd : Tendsto (fun m ↦ (overrelaxedPdhgIter K g f α β 2 1 0 (2 * m + 1)).1)
      atTop (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr fun m ↦ ?_; rw [hiter (2 * m + 1)]; simp [pow_succ, pow_mul]
  have h1 := tendsto_nhds_unique (hfst.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)) heven
  have h2 := tendsto_nhds_unique (hfst.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)) hodd
  linarith

/-- **Sharpness counterexample beyond `(α : ℝ) * β * ‖K‖ ^ 2 ≤ 1`.** -/
theorem overrelaxedPdhgIter_stepsize_gt_one_not_convergent :
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := 0; let f : ℝ → EReal := erealIndicator ({0} : Set ℝ)
    let α : ℝ≥0 := 1; let β : ℝ≥0 := ⟨25 / 16, by norm_num⟩
    IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
    IsProper f ∧ Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} ∧ LowerSemicontinuous f ∧
    0 < α ∧ 0 < β ∧ 1 < (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 ∧
    (∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0) ∧
    (∀ k, overrelaxedPdhgIter K g f α β 1 2 5 k = ((-3 / 2 : ℝ) ^ k * 2, (-3 / 2 : ℝ) ^ k * 5)) ∧
    ¬ ∃ p : ℝ × ℝ, Tendsto (overrelaxedPdhgIter K g f α β 1 2 5) atTop (𝓝 p) := by
  dsimp only; set K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set g : ℝ → EReal := 0; set f : ℝ → EReal := erealIndicator ({0} : Set ℝ)
  set α : ℝ≥0 := 1; set β : ℝ≥0 := ⟨25 / 16, by norm_num⟩
  have hα : 0 < α := zero_lt_one; have hβ : 0 < β := by change (0 : ℝ) < 25 / 16; norm_num
  have hstep : 1 < (α : ℝ) * (β : ℝ) * ‖K‖ ^ 2 := by
    simp only [K, ContinuousLinearMap.norm_id]; change (1 : ℝ) < 1 * (25 / 16 : ℝ) * 1 ^ 2; norm_num
  have ⟨hg_prop, hg_conv, hg_lsc⟩ := zero_triple_pdhg (H := ℝ)
  have hf_prop : IsProper f := isProper_erealIndicator_iff.2 (singleton_nonempty 0)
  have hf_conv : Convex ℝ {q : ℝ × ℝ | f q.1 ≤ q.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hfc_zero : fenchelConjugate (innerₗ ℝ) f = (0 : ℝ → EReal) :=
    funext fun ξ ↦ fenchelConjugate_erealIndicator_zero (innerₗ ℝ) ξ
  have hsad_iff : ∀ x y : ℝ, IsOperatorPrimalDualSaddle K g f x y ↔ x = 0 ∧ y = 0 := fun x y ↦ by
    rw [isOperatorPrimalDualSaddle_iff_proximalMap_fixed K hg_prop hg_conv hg_lsc
      hf_prop hf_conv hf_lsc hα hβ, hfc_zero, proximalMap_zero_pdhg hα, proximalMap_zero_pdhg hβ]
    simp only [K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul,
      sub_eq_self, add_eq_left, mul_eq_zero]
    have hαne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
    have hβne : (β : ℝ) ≠ 0 := (NNReal.coe_pos.2 hβ).ne'; tauto
  have hiter : ∀ k, overrelaxedPdhgIter K g f α β 1 2 5 k =
      ((-3 / 2 : ℝ) ^ k * 2, (-3 / 2 : ℝ) ^ k * 5) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [overrelaxedPdhgIter_succ, ih, overrelaxedPdhgStep_def, overrelaxedPdhgHalfStep_snd,
        overrelaxedPdhgHalfStep_fst, hfc_zero, proximalMap_zero_pdhg hα, proximalMap_zero_pdhg hβ]
      simp only [K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, sub_self,
        smul_eq_mul]
      have hαv : (α : ℝ) = 1 := rfl; have hβv : (β : ℝ) = 25 / 16 := rfl
      ext <;> simp only [hαv, hβv, pow_succ] <;> ring
  refine ⟨hg_prop, hg_conv, hg_lsc, hf_prop, hf_conv, hf_lsc, hα, hβ, hstep, hsad_iff, hiter, ?_⟩
  rintro ⟨p, hp⟩
  have hfix := tendsto_nhds_unique (((continuous_overrelaxedPdhgStep K hg_prop hg_conv hg_lsc
    hf_prop hf_conv hf_lsc hα hβ 1).tendsto p).comp hp) (hp.comp (tendsto_add_atTop_nat 1))
  obtain ⟨hp1, -⟩ := (hsad_iff p.1 p.2).1
    ((overrelaxedPdhgStep_eq_self_iff_isOperatorPrimalDualSaddle K hg_prop hg_conv hg_lsc
      hf_prop hf_conv hf_lsc hα hβ one_ne_zero p).1 hfix)
  have hnorm_lim : Tendsto (fun k ↦ |(overrelaxedPdhgIter K g f α β 1 2 5 k).1|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hp1, abs_zero] using
      (continuous_abs.comp continuous_fst).continuousAt.tendsto.comp hp
  have hge : ∀ k, (2 : ℝ) ≤ |(overrelaxedPdhgIter K g f α β 1 2 5 k).1| := fun k ↦ by
    rw [hiter k, abs_mul, abs_pow, abs_of_neg (by norm_num : (-3 / 2 : ℝ) < 0)]
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    norm_num at *; linarith
  linarith [ge_of_tendsto' hnorm_lim hge]

end WitnessesAndSharpness

end PaperLib.Optimization

end
