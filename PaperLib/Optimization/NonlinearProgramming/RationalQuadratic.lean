/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First-Order Optimization of Linear-over-Quadratic Objectives on the Half-Line

Reusable continuous and discrete optimization theory for linear-over-quadratic rational functions
`R(P) = α * P / (P ^ 2 + B * P + C)` on `(0, ∞)`, `[0, ∞)`, `ℕ`, and `ℕ+`, together with sharp
half-line positivity criteria for monic quadratics and optimal-value envelope asymptotics.

## Main declarations

* `RationalQuadratic.IsHalfLinePositiveQuad`, `RationalQuadratic.isHalfLinePositiveQuad_iff_of_pos`,
  `RationalQuadratic.quad_ge_of_pos`, `RationalQuadratic.quad_eq_iff_eq_sqrt`: half-line positivity
  of `P ^ 2 + B * P + C` on `(0, ∞)` and its sharp AM-GM characterization `-2 * √C < B`.
* `RationalQuadratic.rationalQuad`, `RationalQuadratic.rationalQuadCritPoint`,
  `RationalQuadratic.rationalQuadMaxVal`, `RationalQuadratic.hasDerivAt_rationalQuad`,
  `RationalQuadratic.strictMonoOn_rationalQuad_Icc`,
  `RationalQuadratic.strictAntiOn_rationalQuad_Ici`,
  `RationalQuadratic.isGreatest_rationalQuad_Ioi`: continuous calculus, unimodality around `√C`,
  and global maximization on `(0, ∞)`.
* `RationalQuadratic.rationalQuad_natCast_succ_le_iff`,
  `RationalQuadratic.rationalQuadNatMaximizer`, `RationalQuadratic.rationalQuadPNatMaximizer`,
  `RationalQuadratic.rationalQuadNatMaximizerReversed`,
  `RationalQuadratic.isGreatest_rationalQuad_nat`, `RationalQuadratic.isGreatest_rationalQuad_pnat`:
  discrete maximization on `ℕ` and `ℕ+`, floor tie-breaking, and reversed-selector failure.
* `RationalQuadratic.rationalQuadOptEnvelope`,
  `RationalQuadratic.tendsto_rationalQuadOptEnvelope_atTop`,
  `RationalQuadratic.rationalQuadMaxVal_lt_iff`,
  `RationalQuadratic.rationalQuadOptEnvelope_lt_inv_iff`: optimal-value envelope and sharp ceilings.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace RationalQuadratic

/-! ### Half-line positivity of monic quadratics -/

section HalfLineQuadratic

/-- Strict positivity of the monic quadratic `P ↦ P ^ 2 + B * P + C` on `(0, ∞)`. -/
def IsHalfLinePositiveQuad (B C : ℝ) : Prop :=
  ∀ P : ℝ, 0 < P → 0 < P ^ 2 + B * P + C

lemma isHalfLinePositiveQuad_def (B C : ℝ) :
    IsHalfLinePositiveQuad B C = (∀ P : ℝ, 0 < P → 0 < P ^ 2 + B * P + C) := rfl

@[simp, grind =]
lemma isHalfLinePositiveQuad_iff (B C : ℝ) :
    IsHalfLinePositiveQuad B C ↔ ∀ P : ℝ, 0 < P → 0 < P ^ 2 + B * P + C := Iff.rfl

/-- Evaluating `IsHalfLinePositiveQuad B C` at a positive real `P`. -/
theorem IsHalfLinePositiveQuad.pos {B C P : ℝ} (h : IsHalfLinePositiveQuad B C) (hP : 0 < P) :
    0 < P ^ 2 + B * P + C := h P hP

/-- Under `0 < C` and `IsHalfLinePositiveQuad B C`, `P ^ 2 + B * P + C > 0` for all `P ≥ 0`. -/
theorem IsHalfLinePositiveQuad.pos_of_nonneg {B C P : ℝ} (h : IsHalfLinePositiveQuad B C)
    (hC : 0 < C) (hP : 0 ≤ P) : 0 < P ^ 2 + B * P + C := by
  rcases hP.eq_or_lt with rfl | hPpos
  · simpa using hC
  · exact h P hPpos

/-- Completion-of-square identity `P ^ 2 + B * P + C - (B + 2 * √C) * P = (P - √C) ^ 2` for
`0 ≤ C`. -/
theorem quad_sub_eq_sq {B C : ℝ} (hC : 0 ≤ C) (P : ℝ) :
    P ^ 2 + B * P + C - (B + 2 * Real.sqrt C) * P = (P - Real.sqrt C) ^ 2 := by
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  linarith [show (P - Real.sqrt C) ^ 2 = P ^ 2 - 2 * Real.sqrt C * P + Real.sqrt C ^ 2 by ring]

/-- Sharp AM-GM lower bound `(B + 2 * √C) * P ≤ P ^ 2 + B * P + C` for `0 < C` and any `P : ℝ`. -/
theorem quad_ge_of_pos {B C : ℝ} (hC : 0 < C) (P : ℝ) :
    (B + 2 * Real.sqrt C) * P ≤ P ^ 2 + B * P + C := by
  linarith [quad_sub_eq_sq (B := B) hC.le P, sq_nonneg (P - Real.sqrt C)]

/-- Equality criterion in the AM-GM lower bound: for `0 < C`,
`P ^ 2 + B * P + C = (B + 2 * √C) * P ↔ P = √C`. -/
theorem quad_eq_iff_eq_sqrt {B C : ℝ} (hC : 0 < C) (P : ℝ) :
    P ^ 2 + B * P + C = (B + 2 * Real.sqrt C) * P ↔ P = Real.sqrt C := by
  rw [← sub_eq_zero, quad_sub_eq_sq hC.le, sq_eq_zero_iff, sub_eq_zero]

/-- Sharp criterion for half-line positivity when `0 < C`:
`IsHalfLinePositiveQuad B C ↔ -2 * √C < B`. -/
theorem isHalfLinePositiveQuad_iff_of_pos {B C : ℝ} (hC : 0 < C) :
    IsHalfLinePositiveQuad B C ↔ -2 * Real.sqrt C < B := by
  constructor
  · intro h
    have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    have hval := h (Real.sqrt C) hsqrt
    rw [(quad_eq_iff_eq_sqrt (B := B) hC (Real.sqrt C)).mpr rfl] at hval
    linarith [pos_of_mul_pos_left hval hsqrt.le]
  · intro hB P hP
    exact (mul_pos (by linarith) hP).trans_le (quad_ge_of_pos hC P)

/-- Under `0 < C` and `IsHalfLinePositiveQuad B C`, the factor `B + 2 * √C` is positive. -/
theorem IsHalfLinePositiveQuad.add_two_mul_sqrt_pos {B C : ℝ} (h : IsHalfLinePositiveQuad B C)
    (hC : 0 < C) : 0 < B + 2 * Real.sqrt C := by
  linarith [(isHalfLinePositiveQuad_iff_of_pos hC).mp h]

/-- Nonnegativity `0 ≤ B` together with `0 < C` guarantees `IsHalfLinePositiveQuad B C`. -/
theorem isHalfLinePositiveQuad_of_nonneg_of_pos {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C) :
    IsHalfLinePositiveQuad B C := fun _ hP ↦ by positivity

/-- Sharpness at the boundary `B = -2 * √C`: for `0 < C`, `IsHalfLinePositiveQuad (-2 * √C) C`
fails (vanishing at `P = √C`). -/
theorem not_isHalfLinePositiveQuad_neg_two_mul_sqrt {C : ℝ} (hC : 0 < C) :
    ¬ IsHalfLinePositiveQuad (-2 * Real.sqrt C) C := by
  rw [isHalfLinePositiveQuad_iff_of_pos hC]
  exact lt_irrefl _

/-- Sharpness of `0 < C` in `isHalfLinePositiveQuad_iff_of_pos`: `IsHalfLinePositiveQuad 0 0`
holds while `-2 * √0 < 0` fails. -/
theorem isHalfLinePositiveQuad_zero_zero : IsHalfLinePositiveQuad 0 0 := fun _ hP ↦ by
  simpa using sq_pos_of_pos hP

end HalfLineQuadratic

/-! ### Continuous linear-over-quadratic objective -/

section ContinuousObjective

/-- Linear-over-quadratic rational objective `R(P) = α * P / (P ^ 2 + B * P + C)`. -/
def rationalQuad (α B C P : ℝ) : ℝ := α * P / (P ^ 2 + B * P + C)

lemma rationalQuad_def (α B C P : ℝ) :
    rationalQuad α B C P = α * P / (P ^ 2 + B * P + C) := rfl

/-- Unique positive critical point `√C` of `rationalQuad α B C` on `(0, ∞)`. -/
def rationalQuadCritPoint (C : ℝ) : ℝ := Real.sqrt C

lemma rationalQuadCritPoint_def (C : ℝ) : rationalQuadCritPoint C = Real.sqrt C := rfl

@[simp, grind =]
lemma rationalQuadCritPoint_apply (C : ℝ) : rationalQuadCritPoint C = Real.sqrt C := rfl

/-- Continuous global maximum value `α / (B + 2 * √C)` of `rationalQuad α B C` on `(0, ∞)`. -/
def rationalQuadMaxVal (α B C : ℝ) : ℝ := α / (B + 2 * Real.sqrt C)

lemma rationalQuadMaxVal_def (α B C : ℝ) :
    rationalQuadMaxVal α B C = α / (B + 2 * Real.sqrt C) := rfl

@[simp, grind =]
lemma rationalQuadMaxVal_apply (α B C : ℝ) :
    rationalQuadMaxVal α B C = α / (B + 2 * Real.sqrt C) := rfl

/-- At `P = 0`, `rationalQuad α B C 0 = 0`. -/
@[simp, grind =]
theorem rationalQuad_zero (α B C : ℝ) : rationalQuad α B C 0 = 0 := by simp [rationalQuad_def]

/-- Positivity of `rationalQuad α B C P` on `(0, ∞)` when `0 < α` and
`IsHalfLinePositiveQuad B C`. -/
theorem rationalQuad_pos {α B C P : ℝ} (hα : 0 < α) (hpos : IsHalfLinePositiveQuad B C)
    (hP : 0 < P) : 0 < rationalQuad α B C P := by
  rw [rationalQuad_def]; exact div_pos (mul_pos hα hP) (hpos.pos hP)

/-- Nonnegativity of `rationalQuad α B C P` on `[0, ∞)` when `0 ≤ α`, `0 < C`, and
`IsHalfLinePositiveQuad B C`. -/
theorem rationalQuad_nonneg {α B C P : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 ≤ P) : 0 ≤ rationalQuad α B C P := by
  rw [rationalQuad_def]; exact div_nonneg (mul_nonneg hα hP) (hpos.pos_of_nonneg hC hP).le

/-- Evaluating `rationalQuad α B C` at `rationalQuadCritPoint C = √C` gives
`rationalQuadMaxVal α B C` whenever `0 < C`. -/
theorem rationalQuad_critPoint (α B : ℝ) {C : ℝ} (hC : 0 < C) :
    rationalQuad α B C (rationalQuadCritPoint C) = rationalQuadMaxVal α B C := by
  rw [rationalQuad_def, rationalQuadCritPoint_apply, rationalQuadMaxVal_apply,
    (quad_eq_iff_eq_sqrt (B := B) hC (Real.sqrt C)).mpr rfl]
  exact mul_div_mul_right α (B + 2 * Real.sqrt C) (Real.sqrt_pos.mpr hC).ne'

/-- Asymptotic decay `lim_{P → +∞} rationalQuad α B C P = 0` for arbitrary real `α, B, C`. -/
theorem tendsto_rationalQuad_atTop_zero (α B C : ℝ) :
    Tendsto (rationalQuad α B C) atTop (𝓝 0) := by
  have hden : Tendsto (fun P : ℝ ↦ P + B + C / P) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_add (tendsto_const_nhds.div_atTop tendsto_id)
  refine (Tendsto.div_atTop (tendsto_const_nhds (x := α)) hden).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [rationalQuad_def]
  field_simp [hP.ne']

/-- Exact derivative of `rationalQuad α B C` at any `P` with `P ^ 2 + B * P + C ≠ 0`. -/
theorem hasDerivAt_rationalQuad (α B C : ℝ) {P : ℝ} (hq : P ^ 2 + B * P + C ≠ 0) :
    HasDerivAt (rationalQuad α B C)
      (α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2) P := by
  rw [show rationalQuad α B C = fun x : ℝ ↦ α * x / (x ^ 2 + B * x + C) from
    funext (rationalQuad_def α B C)]
  have hnum : HasDerivAt (fun x : ℝ ↦ α * x) α P := by simpa using (hasDerivAt_id P).const_mul α
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2 + B * x + C) (2 * P + B) P := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * P) P := by simpa using hasDerivAt_pow 2 P
    have h2 : HasDerivAt (fun x : ℝ ↦ B * x) B P := by simpa using (hasDerivAt_id P).const_mul B
    exact (h1.add h2).add_const C
  convert hnum.div hden hq using 1
  ring

/-- Under `IsHalfLinePositiveQuad B C`, `rationalQuad α B C` has the exact derivative
`α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2` at every `P > 0`. -/
theorem hasDerivAt_rationalQuad_of_pos (α : ℝ) {B C P : ℝ} (hpos : IsHalfLinePositiveQuad B C)
    (hP : 0 < P) :
    HasDerivAt (rationalQuad α B C)
      (α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2) P :=
  hasDerivAt_rationalQuad α B C (hpos.pos hP).ne'

/-- Explicit formula for `deriv (rationalQuad α B C) P` whenever `P ^ 2 + B * P + C ≠ 0`. -/
theorem deriv_rationalQuad_eq (α B C : ℝ) {P : ℝ} (hq : P ^ 2 + B * P + C ≠ 0) :
    deriv (rationalQuad α B C) P = α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2 :=
  (hasDerivAt_rationalQuad α B C hq).deriv

/-- Unique positive critical point criterion: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`,
and `0 < P`, `α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2 = 0 ↔ P = √C`. -/
theorem deriv_rationalQuad_eq_zero_iff {α B C P : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 < P) :
    α * (C - P ^ 2) / (P ^ 2 + B * P + C) ^ 2 = 0 ↔ P = Real.sqrt C := by
  have hden : (P ^ 2 + B * P + C) ^ 2 ≠ 0 := pow_ne_zero 2 (hpos.pos hP).ne'
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero, or_iff_right hα.ne', sub_eq_zero]
  exact ⟨fun h ↦ by rw [← Real.sqrt_sq hP.le, ← h], fun h ↦ by rw [h, Real.sq_sqrt hC.le]⟩

/-- Unique positive critical point characterization in terms of `deriv (rationalQuad α B C) P`. -/
theorem deriv_rationalQuad_eq_zero_iff_of_pos {α B C P : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 < P) :
    deriv (rationalQuad α B C) P = 0 ↔ P = Real.sqrt C := by
  rw [deriv_rationalQuad_eq α B C (hpos.pos hP).ne']
  exact deriv_rationalQuad_eq_zero_iff hα hC hpos hP

/-- Exact two-point difference identity for `rationalQuad`, in which `B` cancels from the
numerator. -/
theorem rationalQuad_sub (α B C : ℝ) {P₁ P₂ : ℝ}
    (hq₁ : P₁ ^ 2 + B * P₁ + C ≠ 0) (hq₂ : P₂ ^ 2 + B * P₂ + C ≠ 0) :
    rationalQuad α B C P₂ - rationalQuad α B C P₁ =
      α * (P₂ - P₁) * (C - P₁ * P₂) /
        ((P₂ ^ 2 + B * P₂ + C) * (P₁ ^ 2 + B * P₁ + C)) := by
  rw [rationalQuad_def, rationalQuad_def, div_sub_div _ _ hq₂ hq₁]
  congr 1
  ring

/-- `rationalQuad α B C` is strictly increasing on `[0, √C]` when `0 < α`, `0 < C`, and
`IsHalfLinePositiveQuad B C`. -/
theorem strictMonoOn_rationalQuad_Icc {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    StrictMonoOn (rationalQuad α B C) (Icc 0 (Real.sqrt C)) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have hq₁ : 0 < P₁ ^ 2 + B * P₁ + C := hpos.pos_of_nonneg hC hP₁.1
  have hq₂ : 0 < P₂ ^ 2 + B * P₂ + C := hpos.pos_of_nonneg hC hP₂.1
  have hP₂pos : 0 < P₂ := lt_of_le_of_lt hP₁.1 hlt
  have hprod : P₁ * P₂ < C := calc
    P₁ * P₂ < P₂ * P₂ := mul_lt_mul_of_pos_right hlt hP₂pos
    _ = P₂ ^ 2 := (sq P₂).symm
    _ ≤ Real.sqrt C ^ 2 := by nlinarith [hP₂.2, Real.sqrt_nonneg C]
    _ = C := Real.sq_sqrt hC.le
  have hdiff : 0 < rationalQuad α B C P₂ - rationalQuad α B C P₁ := by
    rw [rationalQuad_sub α B C hq₁.ne' hq₂.ne']
    exact div_pos (mul_pos (mul_pos hα (sub_pos.mpr hlt)) (sub_pos.mpr hprod)) (mul_pos hq₂ hq₁)
  linarith

/-- `rationalQuad α B C` is strictly decreasing on `[√C, ∞)` when `0 < α`, `0 < C`, and
`IsHalfLinePositiveQuad B C`. -/
theorem strictAntiOn_rationalQuad_Ici {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    StrictAntiOn (rationalQuad α B C) (Ici (Real.sqrt C)) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  have hP₁ge : Real.sqrt C ≤ P₁ := hP₁
  have hsqrt : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hP₁pos : 0 < P₁ := lt_of_lt_of_le hsqrt hP₁ge
  have hq₁ : 0 < P₁ ^ 2 + B * P₁ + C := hpos.pos hP₁pos
  have hq₂ : 0 < P₂ ^ 2 + B * P₂ + C := hpos.pos (hP₁pos.trans hlt)
  have hprod : C < P₁ * P₂ := calc
    C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC.le).symm
    _ ≤ P₁ ^ 2 := by nlinarith [hP₁ge, hsqrt]
    _ = P₁ * P₁ := sq P₁
    _ < P₁ * P₂ := mul_lt_mul_of_pos_left hlt hP₁pos
  have hdiff : rationalQuad α B C P₂ - rationalQuad α B C P₁ < 0 := by
    rw [rationalQuad_sub α B C hq₁.ne' hq₂.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hα (sub_pos.mpr hlt)) (sub_neg.mpr hprod)) (mul_pos hq₂ hq₁)
  linarith

/-- Global upper bound `rationalQuad α B C P ≤ rationalQuadMaxVal α B C` for `P ≥ 0`. -/
theorem rationalQuad_le_maxVal {α B C P : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 ≤ P) :
    rationalQuad α B C P ≤ rationalQuadMaxVal α B C := by
  have hden : 0 < B + 2 * Real.sqrt C := hpos.add_two_mul_sqrt_pos hC
  rcases hP.eq_or_lt with rfl | hPpos
  · rw [rationalQuad_zero, rationalQuadMaxVal_apply]
    exact (div_pos hα hden).le
  · rw [rationalQuad_def, rationalQuadMaxVal_apply]
    calc
      α * P / (P ^ 2 + B * P + C) ≤ α * P / ((B + 2 * Real.sqrt C) * P) :=
        div_le_div_of_nonneg_left (mul_pos hα hPpos).le (mul_pos hden hPpos) (quad_ge_of_pos hC P)
      _ = α / (B + 2 * Real.sqrt C) := mul_div_mul_right _ _ hPpos.ne'

/-- Equality criterion in the global upper bound: for `0 < α`, `0 < C`,
`IsHalfLinePositiveQuad B C`, and `0 ≤ P`, `rationalQuad α B C P = rationalQuadMaxVal α B C ↔
P = √C`. -/
theorem rationalQuad_eq_maxVal_iff {α B C P : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 ≤ P) :
    rationalQuad α B C P = rationalQuadMaxVal α B C ↔ P = Real.sqrt C := by
  have hden : 0 < B + 2 * Real.sqrt C := hpos.add_two_mul_sqrt_pos hC
  rcases hP.eq_or_lt with rfl | hPpos
  · rw [rationalQuad_zero, rationalQuadMaxVal_apply]
    exact ⟨fun h ↦ absurd h (div_pos hα hden).ne, fun h ↦ absurd h (Real.sqrt_pos.mpr hC).ne⟩
  · have hq : 0 < P ^ 2 + B * P + C := hpos.pos hPpos
    rw [rationalQuad_def, rationalQuadMaxVal_apply, div_eq_div_iff hq.ne' hden.ne']
    constructor
    · intro h
      have hmul : α * ((B + 2 * Real.sqrt C) * P) = α * (P ^ 2 + B * P + C) := by linarith
      exact (quad_eq_iff_eq_sqrt (B := B) hC P).mp (mul_left_cancel₀ hα.ne' hmul).symm
    · intro h
      linarith [congrArg (α * ·) ((quad_eq_iff_eq_sqrt (B := B) hC P).mpr h)]

/-- Strict suboptimality away from `√C`: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`,
`0 ≤ P`, and `P ≠ √C`, `rationalQuad α B C P < rationalQuadMaxVal α B C`. -/
theorem rationalQuad_lt_maxVal_of_ne {α B C P : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hP : 0 ≤ P) (hne : P ≠ Real.sqrt C) :
    rationalQuad α B C P < rationalQuadMaxVal α B C :=
  lt_of_le_of_ne (rationalQuad_le_maxVal hα hC hpos hP)
    (mt (rationalQuad_eq_maxVal_iff hα hC hpos hP).mp hne)

/-- `rationalQuadMaxVal α B C` is the greatest value of `rationalQuad α B C` on `(0, ∞)`. -/
theorem isGreatest_rationalQuad_Ioi {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    IsGreatest (rationalQuad α B C '' Ioi 0) (rationalQuadMaxVal α B C) :=
  ⟨⟨Real.sqrt C, Real.sqrt_pos.mpr hC, rationalQuad_critPoint α B hC⟩, by
    rintro _ ⟨P, hP, rfl⟩; exact rationalQuad_le_maxVal hα hC hpos hP.le⟩

/-- `rationalQuadMaxVal α B C` is the greatest value of `rationalQuad α B C` on `[0, ∞)`. -/
theorem isGreatest_rationalQuad_Ici {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    IsGreatest (rationalQuad α B C '' Ici 0) (rationalQuadMaxVal α B C) :=
  ⟨⟨Real.sqrt C, (Real.sqrt_pos.mpr hC).le, rationalQuad_critPoint α B hC⟩, by
    rintro _ ⟨P, hP, rfl⟩; exact rationalQuad_le_maxVal hα hC hpos hP⟩

end ContinuousObjective

/-! ### Discrete maximization on `ℕ` and `ℕ+` -/

section DiscreteMaximizer

private lemma rationalQuad_natCast_succ_den_pos {B C : ℝ} (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (k : ℕ) :
    0 < (((k : ℝ) + 1) ^ 2 + B * ((k : ℝ) + 1) + C) * ((k : ℝ) ^ 2 + B * (k : ℝ) + C) :=
  mul_pos (hpos.pos (by positivity)) (hpos.pos_of_nonneg hC (Nat.cast_nonneg k))

private lemma rationalQuad_natCast_succ_sub {α B C : ℝ} (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (k : ℕ) :
    rationalQuad α B C (k + 1 : ℕ) - rationalQuad α B C (k : ℕ) =
      α * (C - (k : ℝ) * ((k : ℝ) + 1)) /
        ((((k : ℝ) + 1) ^ 2 + B * ((k : ℝ) + 1) + C) * ((k : ℝ) ^ 2 + B * (k : ℝ) + C)) := by
  have hq₁ : 0 < (k : ℝ) ^ 2 + B * (k : ℝ) + C := hpos.pos_of_nonneg hC (Nat.cast_nonneg k)
  have hq₂ : 0 < ((k : ℝ) + 1) ^ 2 + B * ((k : ℝ) + 1) + C := hpos.pos (by positivity)
  rw [Nat.cast_succ, rationalQuad_sub α B C hq₁.ne' hq₂.ne']
  ring

/-- Consecutive-integer weak comparison: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`, and
`k : ℕ`, `rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) ↔ C ≤ k * (k + 1)`. -/
theorem rationalQuad_natCast_succ_le_iff {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (k : ℕ) :
    rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) ↔
      C ≤ (k : ℝ) * ((k : ℝ) + 1) := by
  have hden := rationalQuad_natCast_succ_den_pos hC hpos k
  rw [← sub_nonpos, rationalQuad_natCast_succ_sub hC hpos k, div_nonpos_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr h), hden.le⟩⟩
  rintro (⟨_, hbad⟩ | ⟨hnum, _⟩)
  · exact absurd hbad (not_le_of_gt hden)
  · linarith [nonpos_of_mul_nonpos_right hnum hα]

/-- Consecutive-integer strict comparison: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`, and
`k : ℕ`, `rationalQuad α B C (k + 1 : ℕ) < rationalQuad α B C (k : ℕ) ↔ C < k * (k + 1)`. -/
theorem rationalQuad_natCast_succ_lt_iff {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (k : ℕ) :
    rationalQuad α B C (k + 1 : ℕ) < rationalQuad α B C (k : ℕ) ↔
      C < (k : ℝ) * ((k : ℝ) + 1) := by
  have hden := rationalQuad_natCast_succ_den_pos hC hpos k
  rw [← sub_neg, rationalQuad_natCast_succ_sub hC hpos k, div_neg_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨mul_neg_of_pos_of_neg hα (sub_neg.mpr h), hden⟩⟩
  rintro (⟨_, hbad⟩ | ⟨hnum, _⟩)
  · exact absurd hbad (not_lt_of_gt hden)
  · linarith [neg_of_mul_neg_right hnum hα.le]

/-- Consecutive-integer equality criterion: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`,
and `k : ℕ`, `rationalQuad α B C (k + 1 : ℕ) = rationalQuad α B C (k : ℕ) ↔ C = k * (k + 1)`. -/
theorem rationalQuad_natCast_succ_eq_iff {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (k : ℕ) :
    rationalQuad α B C (k + 1 : ℕ) = rationalQuad α B C (k : ℕ) ↔
      C = (k : ℝ) * ((k : ℝ) + 1) := by
  have hden := rationalQuad_natCast_succ_den_pos hC hpos k
  rw [← sub_eq_zero, rationalQuad_natCast_succ_sub hC hpos k, div_eq_zero_iff,
    or_iff_left hden.ne', mul_eq_zero, or_iff_right hα.ne', sub_eq_zero]

/-- Discrete integer maximizer of `rationalQuad α B C` on `ℕ`, selecting `⌊√C⌋₊` when
`R(⌊√C⌋₊ + 1) ≤ R(⌊√C⌋₊)` (breaking ties to the floor) and `⌊√C⌋₊ + 1` otherwise. -/
def rationalQuadNatMaximizer (α B C : ℝ) : ℕ :=
  let k := Nat.floor (Real.sqrt C)
  if rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) then k else k + 1

lemma rationalQuadNatMaximizer_def (α B C : ℝ) :
    rationalQuadNatMaximizer α B C =
      let k := Nat.floor (Real.sqrt C)
      if rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) then k else k + 1 := rfl

/-- Positive-integer maximizer of `rationalQuad α B C` on `ℕ+` (as a `ℕ` value guaranteed `≥ 1`),
explicitly guarding the `⌊√C⌋₊ = 0` branch. -/
def rationalQuadPNatMaximizer (α B C : ℝ) : ℕ :=
  let k := Nat.floor (Real.sqrt C)
  if k = 0 then 1
  else if rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) then k else k + 1

lemma rationalQuadPNatMaximizer_def (α B C : ℝ) :
    rationalQuadPNatMaximizer α B C =
      let k := Nat.floor (Real.sqrt C)
      if k = 0 then 1
      else if rationalQuad α B C (k + 1 : ℕ) ≤ rationalQuad α B C (k : ℕ) then k else k + 1 := rfl

/-- Reversed-branch discrete selector choosing `⌊√C⌋₊` when `R(⌊√C⌋₊) ≤ R(⌊√C⌋₊ + 1)` and
`⌊√C⌋₊ + 1` otherwise, picking the minimum rather than the maximum of the two adjacent integers. -/
def rationalQuadNatMaximizerReversed (α B C : ℝ) : ℕ :=
  let k := Nat.floor (Real.sqrt C)
  if rationalQuad α B C (k : ℕ) ≤ rationalQuad α B C (k + 1 : ℕ) then k else k + 1

lemma rationalQuadNatMaximizerReversed_def (α B C : ℝ) :
    rationalQuadNatMaximizerReversed α B C =
      let k := Nat.floor (Real.sqrt C)
      if rationalQuad α B C (k : ℕ) ≤ rationalQuad α B C (k + 1 : ℕ) then k else k + 1 := rfl

/-- `rationalQuadNatMaximizer α B C` always belongs to `{⌊√C⌋₊, ⌊√C⌋₊ + 1}`. -/
theorem rationalQuadNatMaximizer_mem_pair (α B C : ℝ) :
    rationalQuadNatMaximizer α B C ∈
      ({Nat.floor (Real.sqrt C), Nat.floor (Real.sqrt C) + 1} : Set ℕ) := by
  rw [rationalQuadNatMaximizer_def]; dsimp only
  split_ifs
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

/-- Evaluating `rationalQuad α B C` at `rationalQuadNatMaximizer α B C` yields the maximum of the
two adjacent integer evaluations around `√C`. -/
theorem rationalQuad_natMaximizer_eq_max (α B C : ℝ) :
    rationalQuad α B C (rationalQuadNatMaximizer α B C : ℕ) =
      max (rationalQuad α B C (Nat.floor (Real.sqrt C) : ℕ))
        (rationalQuad α B C (Nat.floor (Real.sqrt C) + 1 : ℕ)) := by
  rw [rationalQuadNatMaximizer_def]; dsimp only
  split_ifs with hle
  · exact (max_eq_left hle).symm
  · exact (max_eq_right (le_of_not_ge hle)).symm

/-- When `R(⌊√C⌋₊) = R(⌊√C⌋₊ + 1)`, `rationalQuadNatMaximizer α B C` breaks the tie to `⌊√C⌋₊`. -/
theorem rationalQuadNatMaximizer_eq_floor_of_tie {α B C : ℝ}
    (htie : rationalQuad α B C (Nat.floor (Real.sqrt C) : ℕ) =
      rationalQuad α B C (Nat.floor (Real.sqrt C) + 1 : ℕ)) :
    rationalQuadNatMaximizer α B C = Nat.floor (Real.sqrt C) := by
  rw [rationalQuadNatMaximizer_def]; dsimp only
  exact ite_eq_left htie.ge

/-- Sharp branch criterion for `rationalQuadNatMaximizer`: under `0 < α`, `0 < C`, and
`IsHalfLinePositiveQuad B C`, `rationalQuadNatMaximizer α B C = k ↔ C ≤ k * (k + 1)` where
`k = ⌊√C⌋₊`. -/
theorem rationalQuadNatMaximizer_eq_floor_iff {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    rationalQuadNatMaximizer α B C = Nat.floor (Real.sqrt C) ↔
      C ≤ (Nat.floor (Real.sqrt C) : ℝ) * ((Nat.floor (Real.sqrt C) : ℝ) + 1) := by
  rw [rationalQuadNatMaximizer_def]; dsimp only
  rw [← rationalQuad_natCast_succ_le_iff hα hC hpos (Nat.floor (Real.sqrt C))]
  split_ifs with hle
  · exact iff_of_true rfl hle
  · exact iff_of_false (Nat.succ_ne_self _) hle

/-- Under `0 < α`, `0 < C`, and `IsHalfLinePositiveQuad B C`, `1 ≤ rationalQuadNatMaximizer`. -/
theorem one_le_rationalQuadNatMaximizer {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) : 1 ≤ rationalQuadNatMaximizer α B C := by
  rw [rationalQuadNatMaximizer_def]; dsimp only
  set k := Nat.floor (Real.sqrt C)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk]
    have hnot : ¬ rationalQuad α B C ((0 + 1 : ℕ) : ℝ) ≤ rationalQuad α B C ((0 : ℕ) : ℝ) := by
      rw [rationalQuad_natCast_succ_le_iff hα hC hpos 0]; simpa using not_le_of_gt hC
    rw [ite_eq_right hnot]
  · split_ifs
    · exact hk
    · omega

/-- Unconditionally for all real `α, B, C`, `1 ≤ rationalQuadPNatMaximizer α B C`. -/
theorem one_le_rationalQuadPNatMaximizer (α B C : ℝ) : 1 ≤ rationalQuadPNatMaximizer α B C := by
  rw [rationalQuadPNatMaximizer_def]; dsimp only
  split_ifs with hk
  · exact le_rfl
  · exact Nat.pos_of_ne_zero hk
  · omega

/-- Under `0 < α`, `0 < C`, and `IsHalfLinePositiveQuad B C`, `rationalQuadPNatMaximizer` coincides
with `rationalQuadNatMaximizer`. -/
theorem rationalQuadPNatMaximizer_eq_natMaximizer {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    rationalQuadPNatMaximizer α B C = rationalQuadNatMaximizer α B C := by
  rw [rationalQuadPNatMaximizer_def, rationalQuadNatMaximizer_def]; dsimp only
  set k := Nat.floor (Real.sqrt C)
  by_cases hk : k = 0
  · rw [ite_eq_left hk, hk]
    have hnot : ¬ rationalQuad α B C ((0 + 1 : ℕ) : ℝ) ≤ rationalQuad α B C ((0 : ℕ) : ℝ) := by
      rw [rationalQuad_natCast_succ_le_iff hα hC hpos 0]; simpa using not_le_of_gt hC
    rw [ite_eq_right hnot]
  · rw [ite_eq_right hk]

/-- Global discrete optimality of `rationalQuadNatMaximizer` over `ℕ`. -/
theorem rationalQuad_natCast_le_natMaximizer {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (n : ℕ) :
    rationalQuad α B C n ≤ rationalQuad α B C (rationalQuadNatMaximizer α B C : ℕ) := by
  rw [rationalQuad_natMaximizer_eq_max]
  set k := Nat.floor (Real.sqrt C)
  by_cases hnk : n ≤ k
  · have hk_le : (k : ℝ) ≤ Real.sqrt C := Nat.floor_le (Real.sqrt_nonneg C)
    have hn_le : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
    exact ((strictMonoOn_rationalQuad_Icc hα hC hpos).monotoneOn
      ⟨Nat.cast_nonneg n, hn_le.trans hk_le⟩ ⟨Nat.cast_nonneg k, hk_le⟩ hn_le).trans
      (le_max_left _ _)
  · have hkn : k + 1 ≤ n := Nat.lt_of_not_ge hnk
    have hsqrt_le : Real.sqrt C ≤ ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_succ] using (Nat.lt_floor_add_one (Real.sqrt C)).le
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    exact ((strictAntiOn_rationalQuad_Ici hα hC hpos).antitoneOn
      hsqrt_le (hsqrt_le.trans hle) hle).trans (le_max_right _ _)

/-- `rationalQuadNatMaximizer α B C` achieves the greatest value of `rationalQuad α B C` on `ℕ`. -/
theorem isGreatest_rationalQuad_nat {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    IsGreatest (range fun n : ℕ ↦ rationalQuad α B C n)
      (rationalQuad α B C (rationalQuadNatMaximizer α B C : ℕ)) :=
  ⟨⟨rationalQuadNatMaximizer α B C, rfl⟩, by
    rintro _ ⟨n, rfl⟩; exact rationalQuad_natCast_le_natMaximizer hα hC hpos n⟩

/-- `rationalQuadPNatMaximizer α B C` achieves the greatest value of `rationalQuad α B C` on `ℕ+`.
-/
theorem isGreatest_rationalQuad_pnat {α B C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) :
    IsGreatest (range fun n : ℕ+ ↦ rationalQuad α B C (n : ℕ))
      (rationalQuad α B C (rationalQuadPNatMaximizer α B C : ℕ)) := by
  refine ⟨⟨⟨rationalQuadPNatMaximizer α B C, one_le_rationalQuadPNatMaximizer α B C⟩, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [rationalQuadPNatMaximizer_eq_natMaximizer hα hC hpos]
  exact rationalQuad_natCast_le_natMaximizer hα hC hpos (n : ℕ)

/-- Evaluating `rationalQuad α B C` at `rationalQuadNatMaximizerReversed α B C` yields the minimum
of the two adjacent integer values around `√C`. -/
theorem rationalQuad_reversed_eq_min (α B C : ℝ) :
    rationalQuad α B C (rationalQuadNatMaximizerReversed α B C : ℕ) =
      min (rationalQuad α B C (Nat.floor (Real.sqrt C) : ℕ))
        (rationalQuad α B C (Nat.floor (Real.sqrt C) + 1 : ℕ)) := by
  rw [rationalQuadNatMaximizerReversed_def]; dsimp only
  split_ifs with hle
  · exact (min_eq_left hle).symm
  · exact (min_eq_right (le_of_not_ge hle)).symm

/-- Whenever `R(⌊√C⌋₊) ≠ R(⌊√C⌋₊ + 1)`, the reversed selector is strictly suboptimal compared to
`rationalQuadNatMaximizer`. -/
theorem rationalQuad_reversed_lt_natMaximizer_of_ne {α B C : ℝ}
    (hne : rationalQuad α B C (Nat.floor (Real.sqrt C) : ℕ) ≠
      rationalQuad α B C (Nat.floor (Real.sqrt C) + 1 : ℕ)) :
    rationalQuad α B C (rationalQuadNatMaximizerReversed α B C : ℕ) <
      rationalQuad α B C (rationalQuadNatMaximizer α B C : ℕ) := by
  rw [rationalQuad_reversed_eq_min, rationalQuad_natMaximizer_eq_max]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · rwa [min_eq_right hgt.le, max_eq_left hgt.le]

/-- Whenever `R(⌊√C⌋₊) ≠ R(⌊√C⌋₊ + 1)`, the reversed selector fails to achieve the maximum of
`rationalQuad α B C` over `ℕ`. -/
theorem not_isGreatest_rationalQuad_nat_reversed {α B C : ℝ}
    (hne : rationalQuad α B C (Nat.floor (Real.sqrt C) : ℕ) ≠
      rationalQuad α B C (Nat.floor (Real.sqrt C) + 1 : ℕ)) :
    ¬ IsGreatest (range fun n : ℕ ↦ rationalQuad α B C n)
      (rationalQuad α B C (rationalQuadNatMaximizerReversed α B C : ℕ)) := fun hgreat ↦
  not_lt_of_ge (hgreat.2 ⟨rationalQuadNatMaximizer α B C, rfl⟩)
    (rationalQuad_reversed_lt_natMaximizer_of_ne hne)

end DiscreteMaximizer

/-! ### Optimal envelope and asymptotic ceiling -/

section OptimalEnvelope

/-- Optimal-value envelope `(a + 2 * b / x + c / x ^ 2)⁻¹` parameterized by a scale variable `x`.
-/
def rationalQuadOptEnvelope (a b c x : ℝ) : ℝ := (a + 2 * b / x + c / x ^ 2)⁻¹

lemma rationalQuadOptEnvelope_def (a b c x : ℝ) :
    rationalQuadOptEnvelope a b c x = (a + 2 * b / x + c / x ^ 2)⁻¹ := rfl

@[simp, grind =]
lemma rationalQuadOptEnvelope_apply (a b c x : ℝ) :
    rationalQuadOptEnvelope a b c x = (a + 2 * b / x + c / x ^ 2)⁻¹ := rfl

/-- Exact reparameterization of `rationalQuadMaxVal` via `rationalQuadOptEnvelope`: for `0 < a`,
`0 < b`, `0 < τ`, and any `d : ℝ`, setting `x = √(b * τ / a)` yields
`rationalQuadMaxVal (τ / a) (τ + d / a) (b * τ / a) = rationalQuadOptEnvelope a b (d * b / a) x`.
-/
theorem rationalQuadMaxVal_eq_optEnvelope {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ)
    (d : ℝ) :
    rationalQuadMaxVal (τ / a) (τ + d / a) (b * τ / a) =
      rationalQuadOptEnvelope a b (d * b / a) (Real.sqrt (b * τ / a)) := by
  rw [rationalQuadMaxVal_apply, rationalQuadOptEnvelope_apply]
  have hrad : 0 < b * τ / a := div_pos (mul_pos hb hτ) ha
  have hsqrt : 0 < Real.sqrt (b * τ / a) := Real.sqrt_pos.mpr hrad
  have hsq : Real.sqrt (b * τ / a) ^ 2 = b * τ / a := Real.sq_sqrt hrad.le
  rw [hsq]
  have hmul : (τ / a) * (2 * b / Real.sqrt (b * τ / a)) = 2 * Real.sqrt (b * τ / a) := by
    rw [mul_div_assoc', div_eq_iff hsqrt.ne']
    linarith [show 2 * Real.sqrt (b * τ / a) * Real.sqrt (b * τ / a) =
      2 * Real.sqrt (b * τ / a) ^ 2 by ring, hsq, show (τ / a) * (2 * b) = 2 * (b * τ / a) by ring]
  have hterm : (τ / a) * (d * b / a / (b * τ / a)) = d / a := by
    field_simp [ha.ne', hb.ne', hτ.ne']
  have haux : (τ / a) * (a + 2 * b / Real.sqrt (b * τ / a) + d * b / a / (b * τ / a)) =
      τ + d / a + 2 * Real.sqrt (b * τ / a) := by
    have hfirst : (τ / a) * a = τ := div_mul_cancel₀ τ ha.ne'
    linarith [show (τ / a) * (a + 2 * b / Real.sqrt (b * τ / a) + d * b / a / (b * τ / a)) =
      (τ / a) * a + (τ / a) * (2 * b / Real.sqrt (b * τ / a)) +
        (τ / a) * (d * b / a / (b * τ / a)) by ring]
  rw [← haux, div_mul_eq_div_div, div_self (div_pos hτ ha).ne', one_div]

/-- Asymptotic ceiling `lim_{x → +∞} rationalQuadOptEnvelope a b c x = a⁻¹` for any `a ≠ 0`. -/
theorem tendsto_rationalQuadOptEnvelope_atTop {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    Tendsto (rationalQuadOptEnvelope a b c) atTop (𝓝 a⁻¹) := by
  have h1 : Tendsto (fun x : ℝ ↦ 2 * b / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ c / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  exact (by simpa only [add_zero] using (tendsto_const_nhds.add h1).add h2 :
    Tendsto (fun x : ℝ ↦ a + 2 * b / x + c / x ^ 2) atTop (𝓝 a)).inv₀ ha

/-- Sharp strict upper bound criterion for `rationalQuadMaxVal`: for any `α : ℝ`, `0 < C`,
`IsHalfLinePositiveQuad B C`, and `0 < M`,
`rationalQuadMaxVal α B C < M ↔ α / M < B + 2 * √C`. -/
theorem rationalQuadMaxVal_lt_iff {α B C M : ℝ} (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hM : 0 < M) :
    rationalQuadMaxVal α B C < M ↔ α / M < B + 2 * Real.sqrt C := by
  rw [rationalQuadMaxVal_apply, div_lt_iff₀ (hpos.add_two_mul_sqrt_pos hC),
    div_lt_iff₀ hM, mul_comm M]

/-- Sharp global strict ceiling on `(0, ∞)`: for `0 < α`, `0 < C`, `IsHalfLinePositiveQuad B C`,
and `0 < M`, `(∀ P > 0, rationalQuad α B C P < M) ↔ α / M < B + 2 * √C`. -/
theorem forall_pos_rationalQuad_lt_iff {α B C M : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hpos : IsHalfLinePositiveQuad B C) (hM : 0 < M) :
    (∀ P : ℝ, 0 < P → rationalQuad α B C P < M) ↔ α / M < B + 2 * Real.sqrt C := by
  rw [← rationalQuadMaxVal_lt_iff hC hpos hM]
  exact ⟨fun hall ↦ rationalQuad_critPoint α B hC ▸ hall (Real.sqrt C) (Real.sqrt_pos.mpr hC),
    fun hlt P hP ↦ (rationalQuad_le_maxVal hα hC hpos hP.le).trans_lt hlt⟩

/-- Sharp envelope ceiling criterion: for `0 < a`, `0 < x`, and positive denominator
`0 < a + 2 * b / x + c / x ^ 2`, `rationalQuadOptEnvelope a b c x < a⁻¹ ↔ 0 < 2 * b * x + c`. -/
theorem rationalQuadOptEnvelope_lt_inv_iff {a b c x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hden : 0 < a + 2 * b / x + c / x ^ 2) :
    rationalQuadOptEnvelope a b c x < a⁻¹ ↔ 0 < 2 * b * x + c := by
  rw [rationalQuadOptEnvelope_apply, inv_lt_inv₀ hden ha]
  have halg : 2 * b / x + c / x ^ 2 = (2 * b * x + c) / x ^ 2 := by field_simp [hx.ne']
  have hstep : a < a + 2 * b / x + c / x ^ 2 ↔ 0 < 2 * b / x + c / x ^ 2 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep, halg, div_pos_iff_of_pos_right (sq_pos_of_pos hx)]

end OptimalEnvelope

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma floor_sqrt_eq_one {C : ℝ} (hlo : 1 ≤ C) (hhi : C < 4) :
    Nat.floor (Real.sqrt C) = 1 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg C)]
  exact ⟨by rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by linarith)]; linarith,
    by rw [Nat.cast_one, Real.sqrt_lt' (by norm_num)]; linarith⟩

/-- Concrete positive witness for `IsHalfLinePositiveQuad` with negative `B = -1` and `C = 1`. -/
theorem exists_isHalfLinePositiveQuad :
    ∃ B C : ℝ, B < 0 ∧ 0 < C ∧ IsHalfLinePositiveQuad B C :=
  ⟨-1, 1, by norm_num, by norm_num, by
    rw [isHalfLinePositiveQuad_iff_of_pos (by norm_num : (0 : ℝ) < 1)]; norm_num⟩

/-- Concrete negative witness showing `IsHalfLinePositiveQuad` is non-tautological for `0 < C`
(at `B = -2`, `C = 1`, vanishing at `P = 1`). -/
theorem exists_not_isHalfLinePositiveQuad :
    ∃ B C : ℝ, 0 < C ∧ ¬ IsHalfLinePositiveQuad B C :=
  ⟨-2, 1, by norm_num, by
    simpa using not_isHalfLinePositiveQuad_neg_two_mul_sqrt (by norm_num : (0 : ℝ) < 1)⟩

/-- Strict continuous suboptimality witness: at `α = 1, B = 1, C = 4, P = 1`,
`rationalQuad 1 1 4 1 = 1 / 6 < 1 / 5 = rationalQuadMaxVal 1 1 4`. -/
theorem witness_strict_suboptimality :
    IsHalfLinePositiveQuad 1 4 ∧ rationalQuad 1 1 4 1 < rationalQuadMaxVal 1 1 4 := by
  refine ⟨isHalfLinePositiveQuad_of_nonneg_of_pos (by norm_num) (by norm_num), ?_⟩
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [rationalQuad_def, rationalQuadMaxVal_apply, h4]; norm_num

/-- Discrete tie witness: at `α = 1, B = 1, C = 2`, `⌊√2⌋₊ = 1`, `R(1) = R(2) = 1 / 4`, and
`rationalQuadNatMaximizer 1 1 2 = 1`. -/
theorem witness_discrete_tie :
    Nat.floor (Real.sqrt 2) = 1 ∧
      rationalQuad 1 1 2 (1 : ℕ) = rationalQuad 1 1 2 (2 : ℕ) ∧
      rationalQuadNatMaximizer 1 1 2 = 1 := by
  have hfl : Nat.floor (Real.sqrt 2) = 1 := floor_sqrt_eq_one (by norm_num) (by norm_num)
  have htie : rationalQuad 1 1 2 (1 : ℕ) = rationalQuad 1 1 2 (2 : ℕ) := by
    norm_num [rationalQuad_def]
  refine ⟨hfl, htie, ?_⟩
  simpa [hfl] using rationalQuadNatMaximizer_eq_floor_of_tie
    (show rationalQuad 1 1 2 (Nat.floor (Real.sqrt 2) : ℕ) =
      rationalQuad 1 1 2 (Nat.floor (Real.sqrt 2) + 1 : ℕ) by simpa [hfl] using htie)

/-- Discrete strict-inequality witness favoring `⌊√C⌋₊ + 1`: at `α = 1, B = 1, C = 3`,
`⌊√3⌋₊ = 1`, `R(1) = 1 / 5 < 2 / 9 = R(2)`, and `rationalQuadNatMaximizer 1 1 3 = 2`. -/
theorem witness_discrete_strict_succ :
    Nat.floor (Real.sqrt 3) = 1 ∧
      rationalQuad 1 1 3 (1 : ℕ) < rationalQuad 1 1 3 (2 : ℕ) ∧
      rationalQuadNatMaximizer 1 1 3 = 2 := by
  have hfl : Nat.floor (Real.sqrt 3) = 1 := floor_sqrt_eq_one (by norm_num) (by norm_num)
  have hlt : rationalQuad 1 1 3 (1 : ℕ) < rationalQuad 1 1 3 (2 : ℕ) := by
    norm_num [rationalQuad_def]
  refine ⟨hfl, hlt, ?_⟩
  rw [rationalQuadNatMaximizer_def]; dsimp only; rw [hfl]; exact ite_eq_right (not_le_of_gt hlt)

/-- Reversed-selector failure witness: at `α = 1, B = 1, C = 1 / 4`, `⌊√C⌋₊ = 0`, the reversed
selector outputs `0` with `R(0) = 0 < 4 / 9 = R(1)`, failing to maximize `R` on `ℕ`. -/
theorem witness_reversed_selector_suboptimal :
    IsHalfLinePositiveQuad 1 (1 / 4) ∧
      rationalQuadNatMaximizerReversed 1 1 (1 / 4) = 0 ∧
      rationalQuad 1 1 (1 / 4) (rationalQuadNatMaximizerReversed 1 1 (1 / 4) : ℕ) <
        rationalQuad 1 1 (1 / 4) (rationalQuadNatMaximizer 1 1 (1 / 4) : ℕ) ∧
      ¬ IsGreatest (range fun n : ℕ ↦ rationalQuad 1 1 (1 / 4) n)
        (rationalQuad 1 1 (1 / 4) (rationalQuadNatMaximizerReversed 1 1 (1 / 4) : ℕ)) := by
  have hfl : Nat.floor (Real.sqrt (1 / 4)) = 0 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Nat.floor_eq_zero]; norm_num
  have hlt : rationalQuad 1 1 (1 / 4) (Nat.floor (Real.sqrt (1 / 4)) : ℕ) <
      rationalQuad 1 1 (1 / 4) (Nat.floor (Real.sqrt (1 / 4)) + 1 : ℕ) := by
    rw [hfl]; norm_num [rationalQuad_def]
  refine ⟨isHalfLinePositiveQuad_of_nonneg_of_pos (by norm_num) (by norm_num), ?_,
    rationalQuad_reversed_lt_natMaximizer_of_ne hlt.ne,
    not_isGreatest_rationalQuad_nat_reversed hlt.ne⟩
  rw [rationalQuadNatMaximizerReversed_def]; dsimp only; rw [ite_eq_left hlt.le, hfl]

/-- Sharpness witness for the envelope ceiling: when `2 * b * x + c < 0` with positive denominator
(`a = 1, b = 1 / 9, c = -8 / 81, x = 1 / 3`), `rationalQuadOptEnvelope a b c x = 9 / 7 > 1 = a⁻¹`.
-/
theorem witness_optEnvelope_exceeds_inv :
    0 < (1 : ℝ) + 2 * (1 / 9) / (1 / 3) + (-8 / 81) / (1 / 3) ^ 2 ∧
      (1 : ℝ)⁻¹ < rationalQuadOptEnvelope 1 (1 / 9) (-8 / 81) (1 / 3) :=
  ⟨by norm_num, by norm_num [rationalQuadOptEnvelope_apply]⟩

end Witnesses

end RationalQuadratic
