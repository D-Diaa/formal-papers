/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.InexactExtragradient.CubicOracle

/-!
# Accelerated Inexact Newton Extragradient (AINE) Algorithm and Lyapunov Inequality

Algorithmic state `Optimization.AineState`, adaptive epoch-doubling guess `Optimization.aineGuess`,
single-step update `Optimization.aineNextStep`, iterated trajectory `Optimization.aineRun`,
Lyapunov potential `Optimization.ainePot`, state invariants, and the one-step Lyapunov decrease
inequality `Optimization.aine_lyapunov_step_le` for the $p = 2$ Accelerated Inexact Newton
Extragradient (AINE) method.

## Main declarations

* Algorithmic state and initialization: `Optimization.AineState`, `Optimization.aineInit`,
  `Optimization.aineInit_{x,v,A,lamAnchor,AAnchor,step}`.
* Adaptive guess and query step primitives: `Optimization.aineGuess`, `Optimization.aineGuess_def`,
  `Optimization.aineStepSizePrime`, `Optimization.aineStepSizePrime_def`,
  `Optimization.aineAPrime`, `Optimization.aineAPrime_def`, `Optimization.aineQuery`,
  `Optimization.aineQuery_def`.
* Algorithm transition and run trajectory: `Optimization.aineNextStep`,
  `Optimization.aineNextStep_def`, `Optimization.aineRun`, `Optimization.aineRun_def`,
  `Optimization.aineRun_zero`, `Optimization.aineRun_succ`, `Optimization.aineRun_step_eq`.
* Lyapunov potential and decrease inequality: `Optimization.ainePot`, `Optimization.ainePot_def`,
  `Optimization.ainePot_aineInit`, `Optimization.aine_lyapunov_one_step`,
  `Optimization.aine_lyapunov_step_le`, `Optimization.aine_lyapunov_telescope_subset`.
-/

@[expose] public section

open Filter Finset Set
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization

/-! ### AINE state, adaptive guess, and algorithm transition -/

/-- State of the Accelerated Inexact Newton Extragradient (AINE) algorithm. -/
@[ext]
structure AineState (E : Type*) where
  /-- Current primal iterate `x_j`. -/
  x : E
  /-- Current dual-mirror iterate `v_j`. -/
  v : E
  /-- Cumulative weight `A_j`. -/
  A : ℝ
  /-- Anchored regularization guess `λ'_s` for the active epoch. -/
  lamAnchor : ℝ
  /-- Cumulative weight `A_s` at the start of the active epoch. -/
  AAnchor : ℝ
  /-- Iteration index `j`. -/
  step : ℕ

section AineStateDefs

/-- Initial AINE state at `x₀` with `x = v = x₀`, `A = 0`, `step = 0`. -/
def aineInit {E : Type*} (x₀ : E) : AineState E where
  x := x₀
  v := x₀
  A := 0
  lamAnchor := 0
  AAnchor := 0
  step := 0

@[simp, grind =] theorem aineInit_x {E : Type*} (x₀ : E) : (aineInit x₀).x = x₀ := rfl

@[simp, grind =] theorem aineInit_v {E : Type*} (x₀ : E) : (aineInit x₀).v = x₀ := rfl

@[simp, grind =] theorem aineInit_A {E : Type*} (x₀ : E) : (aineInit x₀).A = 0 := rfl

@[simp, grind =] theorem aineInit_lamAnchor {E : Type*} (x₀ : E) :
    (aineInit x₀).lamAnchor = 0 := rfl

@[simp, grind =] theorem aineInit_AAnchor {E : Type*} (x₀ : E) : (aineInit x₀).AAnchor = 0 := rfl

@[simp, grind =] theorem aineInit_step {E : Type*} (x₀ : E) : (aineInit x₀).step = 0 := rfl

/-- Adaptive epoch-doubling guess `λ'_j` at `j ≥ 1`: refreshes to
`2 * c * β + c * (D₀ * L ^ 2 / A_j ^ (3 / 2)) ^ (2 / 7)` whenever `j = 1` or `A_j > 2 * A_s`,
and otherwise keeps `lamAnchor`. -/
noncomputable def aineGuess {E : Type*} (D₀ β L c : ℝ) (s : AineState E) : ℝ :=
  if s.step = 1 ∨ s.A > 2 * s.AAnchor then
    2 * c * β + c * (D₀ * L ^ 2 / s.A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)
  else s.lamAnchor

/-- Definitional formula for `Optimization.aineGuess`. -/
theorem aineGuess_def {E : Type*} (D₀ β L c : ℝ) (s : AineState E) :
    aineGuess D₀ β L c s =
      if s.step = 1 ∨ s.A > 2 * s.AAnchor then
        2 * c * β + c * (D₀ * L ^ 2 / s.A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)
      else s.lamAnchor := rfl

/-- Predicted step weight `a'_{j+1} = (1 + √(1 + 4 λ' A)) / (2 λ')`. -/
noncomputable def aineStepSizePrime (lam' A : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * lam' * A)) / (2 * lam')

/-- Definitional formula for `Optimization.aineStepSizePrime`. -/
theorem aineStepSizePrime_def (lam' A : ℝ) :
    aineStepSizePrime lam' A = (1 + Real.sqrt (1 + 4 * lam' * A)) / (2 * lam') := rfl

/-- Positivity of `aineStepSizePrime lam' A` when `0 < lam'` and `0 ≤ A`. -/
theorem aineStepSizePrime_pos {lam' A : ℝ} (hlam' : 0 < lam') (hA : 0 ≤ A) :
    0 < aineStepSizePrime lam' A := by
  rw [aineStepSizePrime_def]
  have hr : 0 ≤ Real.sqrt (1 + 4 * lam' * A) := Real.sqrt_nonneg _
  positivity

/-- Lower bound `√(A / lam') ≤ aineStepSizePrime lam' A` when `0 < lam'` and `0 ≤ A`. -/
theorem sqrt_div_le_aineStepSizePrime {lam' A : ℝ} (hlam' : 0 < lam') (hA : 0 ≤ A) :
    Real.sqrt (A / lam') ≤ aineStepSizePrime lam' A := by
  rw [aineStepSizePrime_def, le_div_iff₀ (by positivity)]
  have hle : Real.sqrt (4 * lam' * A) ≤ Real.sqrt (1 + 4 * lam' * A) :=
    Real.sqrt_le_sqrt (by linarith)
  have heq : 2 * lam' * Real.sqrt (A / lam') = Real.sqrt (4 * lam' * A) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hlam'.ne']
    ring
  linarith [heq, hle]

/-- Predicted cumulative weight `A'_{j+1} = A + a'_{j+1}`. -/
noncomputable def aineAPrime (lam' A : ℝ) : ℝ :=
  A + aineStepSizePrime lam' A

/-- Definitional formula for `Optimization.aineAPrime`. -/
theorem aineAPrime_def (lam' A : ℝ) :
    aineAPrime lam' A = A + aineStepSizePrime lam' A := rfl

/-- Positivity of `aineAPrime lam' A` when `0 < lam'` and `0 ≤ A`. -/
theorem aineAPrime_pos {lam' A : ℝ} (hlam' : 0 < lam') (hA : 0 ≤ A) :
    0 < aineAPrime lam' A := by
  rw [aineAPrime_def]
  linarith [aineStepSizePrime_pos hlam' hA]

/-- Monotonicity `A ≤ aineAPrime lam' A` when `0 < lam'` and `0 ≤ A`. -/
theorem le_aineAPrime {lam' A : ℝ} (hlam' : 0 < lam') (hA : 0 ≤ A) :
    A ≤ aineAPrime lam' A := by
  rw [aineAPrime_def]
  linarith [aineStepSizePrime_pos hlam' hA]

/-- Quadratic identity `lam' * (aineStepSizePrime lam' A) ^ 2 = aineAPrime lam' A`. -/
theorem aineStepSizePrime_sq_eq {lam' A : ℝ} (hlam' : 0 < lam') (hA : 0 ≤ A) :
    lam' * (aineStepSizePrime lam' A) ^ 2 = aineAPrime lam' A := by
  rw [aineStepSizePrime_def, aineAPrime_def, aineStepSizePrime_def]
  have hr : Real.sqrt (1 + 4 * lam' * A) ^ 2 = 1 + 4 * lam' * A :=
    Real.sq_sqrt (by positivity)
  have hlam'0 : lam' ≠ 0 := hlam'.ne'
  field_simp
  rw [show lam' * 4 * A = 4 * lam' * A by ring]
  nlinarith [hr]

/-- Extragradient query point `z_j = (A_j / A'_{j+1}) • x_j + (a'_{j+1} / A'_{j+1}) • v_j`. -/
noncomputable def aineQuery {E : Type*} [Add E] [SMul ℝ E] (s : AineState E) (lam' : ℝ) : E :=
  (s.A / aineAPrime lam' s.A) • s.x +
    (aineStepSizePrime lam' s.A / aineAPrime lam' s.A) • s.v

/-- Definitional formula for `Optimization.aineQuery`. -/
theorem aineQuery_def {E : Type*} [Add E] [SMul ℝ E] (s : AineState E) (lam' : ℝ) :
    aineQuery s lam' =
      (s.A / aineAPrime lam' s.A) • s.x +
        (aineStepSizePrime lam' s.A / aineAPrime lam' s.A) • s.v := rfl

/-- At `s.A = 0` and `s.x = s.v` with `0 < lam'`, `aineQuery s lam' = s.x`. -/
theorem aineQuery_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : AineState E) (hA0 : s.A = 0) (hx : s.x = s.v) {lam' : ℝ} (hlam' : 0 < lam') :
    aineQuery s lam' = s.x := by
  rw [aineQuery_def, aineAPrime_def, hA0, zero_div, zero_smul, zero_add, zero_add]
  have ha' : aineStepSizePrime lam' 0 ≠ 0 := (aineStepSizePrime_pos hlam' le_rfl).ne'
  rw [div_self ha', one_smul, hx]

/-- Lyapunov potential `Φ(s) = s.A * (F s.x - F xStar) + (1 / 2) * ‖s.v - xStar‖ ^ 2`. -/
noncomputable def ainePot {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (xStar : E)
    (s : AineState E) : ℝ :=
  s.A * (F s.x - F xStar) + (1 / 2) * ‖s.v - xStar‖ ^ 2

/-- Definitional formula for `Optimization.ainePot`. -/
theorem ainePot_def {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (xStar : E)
    (s : AineState E) :
    ainePot F xStar s = s.A * (F s.x - F xStar) + (1 / 2) * ‖s.v - xStar‖ ^ 2 := rfl

@[simp, grind =]
theorem ainePot_aineInit {E : Type*} [NormedAddCommGroup E] (F : E → ℝ) (x₀ xStar : E) :
    ainePot F xStar (aineInit x₀) = (1 / 2) * ‖x₀ - xStar‖ ^ 2 := by
  simp [ainePot_def]

/-- Nonnegativity of `ainePot F xStar s` when `xStar` globally minimizes `F` and `0 ≤ s.A`. -/
theorem ainePot_nonneg {E : Type*} [NormedAddCommGroup E] {F : E → ℝ} {xStar : E}
    (hmin : PaperLib.Optimization.IsGlobalMinimizer F xStar) {s : AineState E} (hA : 0 ≤ s.A) :
    0 ≤ ainePot F xStar s := by
  rw [ainePot_def]
  have hF_nn : 0 ≤ F s.x - F xStar := sub_nonneg.mpr (hmin s.x)
  positivity

end AineStateDefs

/-! ### AINE iteration map, invariants, and Lyapunov step inequality -/

section AineAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single iteration of the AINE algorithm. -/
noncomputable def aineNextStep (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ)
    (s : AineState E) : AineState E :=
  let (y₀, lam₀) := oracle s.x
  let lam' := if s.step = 0 then lam₀ else aineGuess D₀ β L c s
  let a' := aineStepSizePrime lam' s.A
  let A' := aineAPrime lam' s.A
  let z := aineQuery s lam'
  let (y, lam) := if s.step = 0 then (y₀, lam₀) else oracle z
  let θ := min 1 (lam' / lam)
  let a := θ * a'
  let ANext := s.A + a
  let xNext := ((1 - θ) * s.A / ANext) • s.x + (θ * A' / ANext) • y
  let vNext := s.v - a • gradient F y
  let isNewEpoch := s.step = 1 ∨ s.A > 2 * s.AAnchor
  let lamAnchorNext := if s.step = 0 then lam' else if isNewEpoch then lam' else s.lamAnchor
  let AAnchorNext := if s.step = 0 then s.A else if isNewEpoch then s.A else s.AAnchor
  { x := xNext
    v := vNext
    A := ANext
    lamAnchor := lamAnchorNext
    AAnchor := AAnchorNext
    step := s.step + 1 }

/-- Definitional formula for `Optimization.aineNextStep`. -/
theorem aineNextStep_def (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (s : AineState E) :
    aineNextStep F oracle D₀ β L c s =
      (let (y₀, lam₀) := oracle s.x
       let lam' := if s.step = 0 then lam₀ else aineGuess D₀ β L c s
       let a' := aineStepSizePrime lam' s.A
       let A' := aineAPrime lam' s.A
       let z := aineQuery s lam'
       let (y, lam) := if s.step = 0 then (y₀, lam₀) else oracle z
       let θ := min 1 (lam' / lam)
       let a := θ * a'
       let ANext := s.A + a
       let xNext := ((1 - θ) * s.A / ANext) • s.x + (θ * A' / ANext) • y
       let vNext := s.v - a • gradient F y
       let isNewEpoch := s.step = 1 ∨ s.A > 2 * s.AAnchor
       let lamAnchorNext :=
         if s.step = 0 then lam' else if isNewEpoch then lam' else s.lamAnchor
       let AAnchorNext :=
         if s.step = 0 then s.A else if isNewEpoch then s.A else s.AAnchor
       { x := xNext, v := vNext, A := ANext, lamAnchor := lamAnchorNext,
         AAnchor := AAnchorNext, step := s.step + 1 }) := rfl

@[simp, grind =]
theorem aineNextStep_step (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (s : AineState E) :
    (aineNextStep F oracle D₀ β L c s).step = s.step + 1 := rfl

/-- Running `t` iterations of AINE starting from `aineInit x₀`. -/
noncomputable def aineRun (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) :
    ℕ → AineState E
  | 0 => aineInit x₀
  | t + 1 => aineNextStep F oracle D₀ β L c (aineRun F oracle D₀ β L c x₀ t)

theorem aineRun_def (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) (t : ℕ) :
    aineRun F oracle D₀ β L c x₀ t =
      match t with
      | 0 => aineInit x₀
      | k + 1 => aineNextStep F oracle D₀ β L c (aineRun F oracle D₀ β L c x₀ k) := by
  cases t <;> rfl

@[simp, grind =]
theorem aineRun_zero (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) :
    aineRun F oracle D₀ β L c x₀ 0 = aineInit x₀ := rfl

@[simp, grind =]
theorem aineRun_succ (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) (t : ℕ) :
    aineRun F oracle D₀ β L c x₀ (t + 1) =
      aineNextStep F oracle D₀ β L c (aineRun F oracle D₀ β L c x₀ t) := rfl

/-- Step index invariant `(aineRun ... j).step = j`. -/
@[simp, grind =]
theorem aineRun_step_eq (F : E → ℝ) (oracle : E → E × ℝ) (D₀ β L c : ℝ) (x₀ : E) (j : ℕ) :
    (aineRun F oracle D₀ β L c x₀ j).step = j := by
  induction j with
  | zero => simp
  | succ k ih => simp [ih]

/-- Step-1 cumulative weight `(aineRun ... 1).A = 1 / (oracle x₀).2` when `0 < (oracle x₀).2`. -/
theorem aineRun_one_A {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ} {x₀ : E}
    (hlam0 : 0 < (oracle x₀).2) :
    (aineRun F oracle D₀ β L c x₀ 1).A = 1 / (oracle x₀).2 := by
  rw [aineRun_succ, aineRun_zero, aineNextStep_def]
  simp only [aineInit_x, aineInit_step, ↓reduceIte, aineInit_A, zero_add]
  rw [div_self hlam0.ne', min_self, one_mul, aineStepSizePrime_def, mul_zero, add_zero,
    Real.sqrt_one]
  field_simp [hlam0.ne']
  norm_num

/-- Step-1 state fields when `0 < (oracle x₀).2`. -/
theorem aineRun_one_eq {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ} {x₀ : E}
    (hlam0 : 0 < (oracle x₀).2) :
    (aineRun F oracle D₀ β L c x₀ 1).x = (oracle x₀).1 ∧
      (aineRun F oracle D₀ β L c x₀ 1).v = x₀ - (1 / (oracle x₀).2) • gradient F (oracle x₀).1 ∧
      (aineRun F oracle D₀ β L c x₀ 1).AAnchor = 0 ∧
      (aineRun F oracle D₀ β L c x₀ 1).lamAnchor = (oracle x₀).2 := by
  rw [aineRun_succ, aineRun_zero, aineNextStep_def]
  simp only [aineInit_x, aineInit_v, aineInit_step, ↓reduceIte, aineInit_A, zero_add]
  have ha' : aineStepSizePrime (oracle x₀).2 0 = 1 / (oracle x₀).2 := by
    rw [aineStepSizePrime_def, mul_zero, add_zero, Real.sqrt_one]
    field_simp [hlam0.ne']; norm_num
  have hA' : aineAPrime (oracle x₀).2 0 = 1 / (oracle x₀).2 := by
    rw [aineAPrime_def, zero_add, ha']
  have hθ : min 1 ((oracle x₀).2 / (oracle x₀).2) = 1 := by
    rw [div_self hlam0.ne', min_self]
  refine ⟨?_, ?_, by simp, by simp⟩
  · simp [hθ, hA', ha', inv_mul_cancel₀ hlam0.ne']
  · rw [hθ, one_mul, ha']

/-- Next-step transition formulas when `s.step ≠ 0`. -/
theorem aineNextStep_fields_of_ne_zero {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ}
    {s : AineState E} (hs : s.step ≠ 0) :
    let lam' := aineGuess D₀ β L c s
    let a' := aineStepSizePrime lam' s.A
    let A' := aineAPrime lam' s.A
    let z := aineQuery s lam'
    let (y, lam) := oracle z
    let θ := min 1 (lam' / lam)
    let a := θ * a'
    let ANext := s.A + a
    (aineNextStep F oracle D₀ β L c s).A = ANext ∧
      (aineNextStep F oracle D₀ β L c s).x =
        ((1 - θ) * s.A / ANext) • s.x + (θ * A' / ANext) • y ∧
      (aineNextStep F oracle D₀ β L c s).v = s.v - a • gradient F y ∧
      (aineNextStep F oracle D₀ β L c s).AAnchor =
        (if s.step = 1 ∨ s.A > 2 * s.AAnchor then s.A else s.AAnchor) ∧
      (aineNextStep F oracle D₀ β L c s).lamAnchor =
        (if s.step = 1 ∨ s.A > 2 * s.AAnchor then lam' else s.lamAnchor) := by
  rw [aineNextStep_def]
  simp only [hs, ↓reduceIte, and_self]

/-- General one-step Lyapunov decrease inequality for an arbitrary positive regularization guess
`lam' > 0` and oracle response `(y, lam)` satisfying `0 < lam` and
`‖gradient F y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖`. -/
theorem aine_lyapunov_one_step {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hdF : Differentiable ℝ F) {s : AineState E} (hA : 0 ≤ s.A)
    {lam' : ℝ} (hlam' : 0 < lam') {y : E} {lam : ℝ} (hlam : 0 < lam)
    (hms : ‖gradient F y + lam • (y - aineQuery s lam')‖ ≤
      (lam / 2) * ‖y - aineQuery s lam'‖) (xStar : E) :
    let a' := aineStepSizePrime lam' s.A
    let A' := aineAPrime lam' s.A
    let z := aineQuery s lam'
    let θ := min 1 (lam' / lam)
    let a := θ * a'
    let ANext := s.A + a
    let xNext := ((1 - θ) * s.A / ANext) • s.x + (θ * A' / ANext) • y
    let vNext := s.v - a • gradient F y
    (ANext * (F xNext - F xStar) + (1 / 2) * ‖vNext - xStar‖ ^ 2) +
        (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2 ≤
      ainePot F xStar s := by
  intro a' A' z θ a ANext xNext vNext
  have ha'_pos : 0 < a' := aineStepSizePrime_pos hlam' hA
  have hA'_pos : 0 < A' := aineAPrime_pos hlam' hA
  have hsq_eq : lam' * a' ^ 2 = A' := aineStepSizePrime_sq_eq hlam' hA
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hlam' hlam)
  have hθ_le_one : θ ≤ 1 := min_le_left _ _
  have hθ_le_div : θ ≤ lam' / lam := min_le_right _ _
  have ha_pos : 0 < a := mul_pos hθ_pos ha'_pos
  have hANext_pos : 0 < ANext := by positivity
  have hANext_eq : ANext = (1 - θ) * s.A + θ * A' := by
    dsimp [ANext, a, A', a', aineAPrime_def]; ring
  have hw1_nn : 0 ≤ (1 - θ) * s.A / ANext :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le_one) hA) hANext_pos.le
  have hw2_nn : 0 ≤ θ * A' / ANext :=
    div_nonneg (mul_nonneg hθ_pos.le hA'_pos.le) hANext_pos.le
  have hw_sum : (1 - θ) * s.A / ANext + θ * A' / ANext = 1 := by
    rw [← add_div, ← hANext_eq, div_self hANext_pos.ne']
  have hconv_x : F xNext ≤
      ((1 - θ) * s.A / ANext) * F s.x + (θ * A' / ANext) * F y := by
    simpa [xNext, smul_eq_mul] using hF.2 (mem_univ s.x) (mem_univ y) hw1_nn hw2_nn hw_sum
  have hconv_mul : ANext * (F xNext - F xStar) ≤
      (1 - θ) * s.A * (F s.x - F xStar) + θ * A' * (F y - F xStar) := by
    have hmul := mul_le_mul_of_nonneg_left hconv_x hANext_pos.le
    have hlhs : ANext * (((1 - θ) * s.A / ANext) * F s.x + (θ * A' / ANext) * F y) =
        (1 - θ) * s.A * F s.x + θ * A' * F y := by
      field_simp [hANext_pos.ne']
    have hstar : ANext * F xStar = (1 - θ) * s.A * F xStar + θ * A' * F xStar := by
      rw [hANext_eq]; ring
    linarith
  have hgrad_x : F y - F s.x ≤ ⟪gradient F y, y - s.x⟫_ℝ := by
    have h := hF.add_inner_le_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hdF y).hasGradientAt) s.x
    rw [← neg_sub y s.x, inner_neg_right] at h
    linarith
  have hgrad_star : F y - F xStar ≤ ⟪gradient F y, y - xStar⟫_ℝ := by
    have h := hF.add_inner_le_of_hasFDerivAt (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hdF y).hasGradientAt) xStar
    rw [← neg_sub y xStar, inner_neg_right] at h
    linarith
  have hF_diff : ANext * (F xNext - F xStar) - s.A * (F s.x - F xStar) ≤
      ⟪gradient F y, (θ * s.A) • (y - s.x) + a • (y - xStar)⟫_ℝ := by
    have hid : (1 - θ) * s.A * (F s.x - F xStar) + θ * A' * (F y - F xStar) -
        s.A * (F s.x - F xStar) =
        (θ * s.A) * (F y - F s.x) + (θ * A' - θ * s.A) * (F y - F xStar) := by ring
    have ha_eq : θ * A' - θ * s.A = a := by dsimp [a, A', aineAPrime_def]; ring
    have h1 : ANext * (F xNext - F xStar) - s.A * (F s.x - F xStar) ≤
        (θ * s.A) * (F y - F s.x) + a * (F y - F xStar) := by
      rw [ha_eq] at hid; linarith
    have h2 : (θ * s.A) * (F y - F s.x) + a * (F y - F xStar) ≤
        (θ * s.A) * ⟪gradient F y, y - s.x⟫_ℝ + a * ⟪gradient F y, y - xStar⟫_ℝ :=
      add_le_add (mul_le_mul_of_nonneg_left hgrad_x (mul_nonneg hθ_pos.le hA))
        (mul_le_mul_of_nonneg_left hgrad_star ha_pos.le)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact h1.trans h2
  have hvec : (θ * s.A) • (y - s.x) + a • (y - xStar) =
      (θ * A') • (y - z) + a • (s.v - xStar) := by
    have hz_eq : A' • z = s.A • s.x + a' • s.v := by
      dsimp [z, A', a']
      rw [aineQuery_def, smul_add, smul_smul, smul_smul]
      have hA'0 : aineAPrime lam' s.A ≠ 0 := hA'_pos.ne'
      rw [mul_div_cancel₀ _ hA'0, mul_div_cancel₀ _ hA'0]
    have hA'eq : A' = s.A + a' := by dsimp [A', aineAPrime_def]
    calc (θ * s.A) • (y - s.x) + a • (y - xStar)
        = (θ * A') • y - θ • (s.A • s.x + a' • s.v) + (θ * a') • s.v - (θ * a') • xStar := by
            rw [hA'eq]; simp only [a]; module
      _ = (θ * A') • y - θ • (A' • z) + a • (s.v - xStar) := by
            rw [hz_eq]; simp only [a]; module
      _ = (θ * A') • (y - z) + a • (s.v - xStar) := by
            rw [smul_smul]; module
  have hv_exp : (1 / 2 : ℝ) * ‖vNext - xStar‖ ^ 2 - (1 / 2 : ℝ) * ‖s.v - xStar‖ ^ 2 =
      -a * ⟪gradient F y, s.v - xStar⟫_ℝ + (1 / 2 : ℝ) * a ^ 2 * ‖gradient F y‖ ^ 2 := by
    have hsub : vNext - xStar = (s.v - xStar) - a • gradient F y := by
      dsimp [vNext]; abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (s.v - xStar) (gradient F y)]
    ring
  have hcomb : (ANext * (F xNext - F xStar) + (1 / 2) * ‖vNext - xStar‖ ^ 2) -
      ainePot F xStar s ≤
      (θ * A') * ⟪gradient F y, y - z⟫_ℝ + (1 / 2) * a ^ 2 * ‖gradient F y‖ ^ 2 := by
    rw [ainePot_def]
    rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hF_diff
    linarith
  have ha_sq_bound : (1 / 2 : ℝ) * a ^ 2 ≤ (θ * A') / (2 * lam) := by
    have hlamθ : lam * θ ≤ lam' := by
      rw [mul_comm]
      exact (le_div_iff₀ hlam).mp hθ_le_div
    have hmul : lam * a ^ 2 ≤ θ * A' := by
      calc lam * a ^ 2 = (lam * θ) * (θ * a' ^ 2) := by dsimp [a]; ring
        _ ≤ lam' * (θ * a' ^ 2) := mul_le_mul_of_nonneg_right hlamθ (by positivity)
        _ = θ * (lam' * a' ^ 2) := by ring
        _ = θ * A' := by rw [hsq_eq]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hms_sq : ‖gradient F y + lam • (y - z)‖ ^ 2 ≤ (lam / 2 * ‖y - z‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hms
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow,
    real_inner_smul_right] at hms_sq
  have hms_div : ⟪gradient F y, y - z⟫_ℝ + (1 / (2 * lam)) * ‖gradient F y‖ ^ 2 ≤
      -(3 / 8 : ℝ) * lam * ‖y - z‖ ^ 2 := by
    have hmul : (2 * lam) * (⟪gradient F y, y - z⟫_ℝ + (1 / (2 * lam)) * ‖gradient F y‖ ^ 2) ≤
        (2 * lam) * (-(3 / 8 : ℝ) * lam * ‖y - z‖ ^ 2) := by
      have h1 : (2 * lam) * (⟪gradient F y, y - z⟫_ℝ + (1 / (2 * lam)) * ‖gradient F y‖ ^ 2) =
          ‖gradient F y‖ ^ 2 + 2 * lam * ⟪gradient F y, y - z⟫_ℝ := by
        field_simp [hlam.ne']; ring
      rw [h1]
      linarith [show (2 * lam) * (-(3 / 8 : ℝ) * lam * ‖y - z‖ ^ 2) =
        (lam / 2 * ‖y - z‖) ^ 2 - lam ^ 2 * ‖y - z‖ ^ 2 by ring]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hθA'_pos : 0 < θ * A' := mul_pos hθ_pos hA'_pos
  have hscaled := mul_le_mul_of_nonneg_left hms_div hθA'_pos.le
  have hgrad_coef : (1 / 2 : ℝ) * a ^ 2 * ‖gradient F y‖ ^ 2 ≤
      ((θ * A') * (1 / (2 * lam))) * ‖gradient F y‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa [div_eq_mul_inv] using ha_sq_bound
  have hθlam : θ * lam = min lam lam' := by
    dsimp [θ]
    rw [min_mul_of_nonneg _ _ hlam.le, one_mul, div_mul_cancel₀ _ hlam.ne', min_comm]
  have hrhs_eq : (θ * A') * (-(3 / 8 : ℝ) * lam * ‖y - z‖ ^ 2) =
      -((3 / 8 : ℝ) * A' * min lam lam' * ‖y - z‖ ^ 2) := by
    rw [← hθlam]; ring
  rw [mul_add, hrhs_eq] at hscaled
  linarith

/-- Positivity and anchor invariants along `aineRun` under a valid $\beta$-inexact MS oracle. -/
theorem aineRun_state_invariants {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ}
    (hD₀ : 0 < D₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    (x₀ : E) :
    ∀ j : ℕ, 0 ≤ (aineRun F oracle D₀ β L c x₀ j).A ∧
      (1 ≤ j → 0 < (aineRun F oracle D₀ β L c x₀ j).A) ∧
      0 < (let s := aineRun F oracle D₀ β L c x₀ j
           if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s) ∧
      (1 ≤ j → 0 < (aineRun F oracle D₀ β L c x₀ j).lamAnchor) ∧
      (1 ≤ j → 0 ≤ (aineRun F oracle D₀ β L c x₀ j).AAnchor) ∧
      (2 ≤ j → 0 < (aineRun F oracle D₀ β L c x₀ j).AAnchor) := by
  have hlam0_pos : 0 < (oracle x₀).2 := (horacle x₀).lam_pos
  have hβL_pos : 0 < β ∨ 0 < L := by
    by_contra hnot
    push Not at hnot
    have hβ0 : β = 0 := le_antisymm hnot.1 hβ
    have hL0 : L = 0 := le_antisymm hnot.2 hL
    have hle := (horacle x₀).lam_le
    rw [hβ0, hL0, zero_mul, add_zero, mul_zero] at hle
    linarith
  have hguess_pos : ∀ {A : ℝ}, 0 < A →
      0 < 2 * c * β + c * (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) := by
    intro A hA
    rcases hβL_pos with hβ_pos | hL_pos
    · have hnn : 0 ≤ c * (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) :=
        mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)
      linarith [show 0 < 2 * c * β by positivity]
    · have hbase_pos : 0 < D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2) :=
        div_pos (mul_pos hD₀ (sq_pos_of_pos hL_pos)) (Real.rpow_pos_of_pos hA _)
      have hterm_pos : 0 < c * (D₀ * L ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) :=
        mul_pos hc (Real.rpow_pos_of_pos hbase_pos _)
      linarith [show 0 ≤ 2 * c * β by positivity]
  intro j
  induction j with
  | zero =>
    refine ⟨le_rfl, fun h ↦ by omega, by simpa using hlam0_pos, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega⟩
  | succ k ih =>
    rcases ih with ⟨hAk_nn, hAk_pos, hlam'_k, hlamAnc_k, hAAnc_nn_k, hAAnc_pos_k⟩
    have hstep_k : (aineRun F oracle D₀ β L c x₀ k).step = k :=
      aineRun_step_eq F oracle D₀ β L c x₀ k
    set s := aineRun F oracle D₀ β L c x₀ k
    let lam' := if k = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
    have hlam'_pos : 0 < lam' := by
      rcases eq_or_ne k 0 with rfl | hk
      · simpa [lam'] using hlam0_pos
      · simpa [lam', hk] using hlam'_k
    let z := aineQuery s lam'
    have hA_succ_gt : s.A < (aineRun F oracle D₀ β L c x₀ (k + 1)).A := by
      rw [aineRun_succ, aineNextStep_def]
      dsimp only
      rw [hstep_k]
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [↓reduceIte]
        have ha' : 0 < aineStepSizePrime (oracle s.x).2 s.A :=
          aineStepSizePrime_pos (by simpa [s] using hlam0_pos) hAk_nn
        have hθ : 0 < min 1 ((oracle s.x).2 / (oracle s.x).2) := by
          rw [div_self (by simpa [s] using hlam0_pos.ne')]; norm_num
        linarith [mul_pos hθ ha']
      · simp only [hk, ↓reduceIte]
        have hlam'g : 0 < aineGuess D₀ β L c s := by simpa [lam', hk] using hlam'_pos
        have ha' : 0 < aineStepSizePrime (aineGuess D₀ β L c s) s.A :=
          aineStepSizePrime_pos hlam'g hAk_nn
        have hz_eq : z = aineQuery s (aineGuess D₀ β L c s) := by simp [z, lam', hk]
        have hθ : 0 < min 1 (aineGuess D₀ β L c s /
            (oracle (aineQuery s (aineGuess D₀ β L c s))).2) :=
          lt_min zero_lt_one (div_pos hlam'g (horacle _).lam_pos)
        exact lt_add_of_pos_right s.A (mul_pos hθ ha')
    have hAk1_pos : 0 < (aineRun F oracle D₀ β L c x₀ (k + 1)).A := lt_of_le_of_lt hAk_nn hA_succ_gt
    have hlam'_k1 : 0 < aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ (k + 1)) := by
      rw [aineGuess_def, aineRun_step_eq]
      split_ifs with hnew
      · exact hguess_pos hAk1_pos
      · have hk_ge1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hnew
        rw [aineRun_succ, aineNextStep_def]
        dsimp only
        rw [hstep_k]
        rcases eq_or_ne k 0 with rfl | hk
        · omega
        · simp only [hk, ↓reduceIte]
          by_cases htr : k = 1 ∨
              (aineRun F oracle D₀ β L c x₀ k).A >
                2 * (aineRun F oracle D₀ β L c x₀ k).AAnchor
          · simp only [htr, ↓reduceIte]
            rw [aineGuess_def, hstep_k]
            split_ifs
            exact hguess_pos (hAk_pos hk_ge1)
          · simp only [htr, ↓reduceIte]
            exact hlamAnc_k hk_ge1
    refine ⟨hAk1_pos.le, fun _ ↦ hAk1_pos, ?_, ?_, ?_, ?_⟩
    · simpa using hlam'_k1
    · intro _
      rw [aineRun_succ, aineNextStep_def]
      dsimp only
      rw [hstep_k]
      rcases eq_or_ne k 0 with rfl | hk
      · simpa [s] using hlam0_pos
      · simp only [hk, ↓reduceIte]
        split_ifs
        · simpa [lam', hk] using hlam'_pos
        · exact hlamAnc_k (Nat.pos_of_ne_zero hk)
    · intro _
      rw [aineRun_succ, aineNextStep_def]
      dsimp only
      rw [hstep_k]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp only [hk, ↓reduceIte]
        split_ifs
        · exact hAk_nn
        · exact hAAnc_nn_k (Nat.pos_of_ne_zero hk)
    · intro hk2
      have hk1 : 1 ≤ k := by omega
      rw [aineRun_succ, aineNextStep_def]
      dsimp only
      rw [hstep_k]
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      split_ifs with htr
      · exact hAk_pos hk1
      · have hk_ne1 : k ≠ 1 := fun h1 ↦ htr (Or.inl h1)
        exact hAAnc_pos_k (by omega)

/-- Monotonicity of cumulative weights `(aineRun ... j).A ≤ (aineRun ... k).A` for `j ≤ k`. -/
theorem aineRun_A_mono {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ}
    (hD₀ : 0 < D₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    (x₀ : E) {j k : ℕ} (hjk : j ≤ k) :
    (aineRun F oracle D₀ β L c x₀ j).A ≤ (aineRun F oracle D₀ β L c x₀ k).A := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hle := ih (Nat.le_of_lt_succ hlt)
      have hinv := aineRun_state_invariants hD₀ hβ hL hc horacle x₀ m
      have hstep : (aineRun F oracle D₀ β L c x₀ m).step = m :=
        aineRun_step_eq F oracle D₀ β L c x₀ m
      have hstep_le : (aineRun F oracle D₀ β L c x₀ m).A ≤
          (aineRun F oracle D₀ β L c x₀ (m + 1)).A := by
        rw [aineRun_succ, aineNextStep_def]
        dsimp only
        rw [hstep]
        rcases eq_or_ne m 0 with rfl | hm
        · simp only [↓reduceIte, aineRun_zero, aineInit_x]
          have hlam0 := (horacle x₀).lam_pos
          have ha' := aineStepSizePrime_pos hlam0 hinv.1
          have hθ : 0 ≤ min 1 ((oracle x₀).2 / (oracle x₀).2) :=
            le_min zero_le_one (div_nonneg hlam0.le hlam0.le)
          exact le_add_of_nonneg_right (mul_nonneg hθ ha'.le)
        · simp only [hm, ↓reduceIte]
          have hlam' : 0 < aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ m) := by
            simpa [hm] using hinv.2.2.1
          have ha' := aineStepSizePrime_pos hlam' hinv.1
          have hθ : 0 ≤ min 1 (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ m) /
              (oracle (aineQuery (aineRun F oracle D₀ β L c x₀ m)
                (aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ m)))).2) :=
            le_min zero_le_one (div_nonneg hlam'.le (horacle _).lam_pos.le)
          linarith [mul_nonneg hθ ha'.le]
      exact hle.trans hstep_le

/-- **One-step AINE Lyapunov inequality**: for
`Φ j := A_j * (F x_j - F xStar) + (1 / 2) * ‖v_j - xStar‖ ^ 2`, every iteration `j` satisfies
`Φ (j + 1) + (3 / 8) * A'_{j + 1} * min lam_j lam'_j * ‖y_j - z_j‖ ^ 2 ≤ Φ j`. -/
theorem aine_lyapunov_step_le {F : E → ℝ} {oracle : E → E × ℝ} {D₀ β L c : ℝ} {x₀ xStar : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hD₀ : 0 < D₀) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    (j : ℕ) :
    let s := aineRun F oracle D₀ β L c x₀ j
    let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
    let A' := aineAPrime lam' s.A
    let z := aineQuery s lam'
    let (y, lam) := oracle z
    ainePot F xStar (aineRun F oracle D₀ β L c x₀ (j + 1)) +
        (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2 ≤
      ainePot F xStar s := by
  have hinv := aineRun_state_invariants hD₀ hβ hL hc horacle x₀ j
  have hA_nn : 0 ≤ (aineRun F oracle D₀ β L c x₀ j).A := hinv.1
  have hlam'_pos : 0 < (if j = 0 then (oracle x₀).2 else
      aineGuess D₀ β L c (aineRun F oracle D₀ β L c x₀ j)) := hinv.2.2.1
  have hstep : (aineRun F oracle D₀ β L c x₀ j).step = j :=
    aineRun_step_eq F oracle D₀ β L c x₀ j
  rcases eq_or_ne j 0 with rfl | hj
  · have hz0 : aineQuery (aineInit x₀) (oracle x₀).2 = x₀ :=
      aineQuery_zero (aineInit x₀) rfl rfl (horacle x₀).lam_pos
    have hlyap := aine_lyapunov_one_step hF hdF (le_rfl) (horacle x₀).lam_pos
      (horacle x₀).lam_pos (by rw [hz0]; exact (horacle x₀).grad_norm_le) xStar
    simpa [aineRun_succ, aineNextStep_def, ainePot_def, hz0] using hlyap
  · set s := aineRun F oracle D₀ β L c x₀ j
    set lam' := aineGuess D₀ β L c s
    set z := aineQuery s lam'
    have hlyap := aine_lyapunov_one_step hF hdF hA_nn (by simpa [lam', hj] using hlam'_pos)
      (horacle z).lam_pos (horacle z).grad_norm_le xStar
    simpa [aineRun_succ, aineNextStep_def, ainePot_def, hstep, hj, s, lam', z] using hlyap

/-- Telescoping Lyapunov bound over `t` iterations of AINE from
`(1 / 2) * ‖x₀ - xStar‖ ^ 2 ≤ D₀`. -/
theorem aine_lyapunov_telescope_subset {F : E → ℝ} {oracle : E → E × ℝ}
    {D₀ β L c : ℝ} {x₀ xStar : E}
    (hF : ConvexOn ℝ univ F) (hdF : Differentiable ℝ F)
    (hD₀ : 0 < D₀) (hx₀ : (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 ≤ D₀)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hc : 0 < c)
    (horacle : ∀ z : E, let (y, lam) := oracle z; IsInexactMSOracle F β L c z y lam)
    (t : ℕ) :
    ainePot F xStar (aineRun F oracle D₀ β L c x₀ t) +
        ∑ j ∈ Finset.range t,
          (let s := aineRun F oracle D₀ β L c x₀ j
           let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
           let A' := aineAPrime lam' s.A
           let z := aineQuery s lam'
           let (y, lam) := oracle z
           (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2) ≤
      D₀ := by
  have hsum :
      ∑ j ∈ Finset.range t,
        ((ainePot F xStar (aineRun F oracle D₀ β L c x₀ (j + 1)) -
            ainePot F xStar (aineRun F oracle D₀ β L c x₀ j)) +
          (let s := aineRun F oracle D₀ β L c x₀ j
           let lam' := if j = 0 then (oracle x₀).2 else aineGuess D₀ β L c s
           let A' := aineAPrime lam' s.A
           let z := aineQuery s lam'
           let (y, lam) := oracle z
           (3 / 8) * A' * min lam lam' * ‖y - z‖ ^ 2)) ≤
        ∑ _j ∈ Finset.range t, (0 : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    linarith [aine_lyapunov_step_le (F := F) (oracle := oracle) (D₀ := D₀) (β := β) (L := L)
      (c := c) (x₀ := x₀) (xStar := xStar) hF hdF hD₀ hβ hL hc horacle j]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_sub (fun j ↦ ainePot F xStar (aineRun F oracle D₀ β L c x₀ j)) t,
    Finset.sum_const_zero, aineRun_zero, ainePot_aineInit] at hsum
  linarith

end AineAlgorithm

end Optimization
