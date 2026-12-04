module

public import PaperLib.Probability.MarkovProcess.PathLawFamily

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonlinear FKPP Feynman–Kac and Screened Duhamel Operators and Variation of Constants

Building on `PaperLib.Probability.MarkovProcess.PathLawFamily`, this module develops the
nonlinear Fisher–Kolmogorov–Petrovskii–Piskunov (FKPP) Feynman–Kac operator, the screened Duhamel
mild operator, their fixed-point solution predicates, the screened variation-of-constants identity,
equivalence between generalized FKPP solutions and screened Duhamel mild solutions, and the
short-time Lipschitz estimate on `[0, T]`:

1. **Operators and pathwise bounds**: `ProbabilityTheory.fkppFeynmanKacOp`,
   `ProbabilityTheory.fkppDuhamelOp`, `ProbabilityTheory.shift_intervalIntegral_fkpp`,
   `ProbabilityTheory.abs_intervalIntegral_one_sub_fkpp_le`, and
   `ProbabilityTheory.abs_fkppPathPayoff_le`.
2. **Solution predicates, canonical selector, and witnesses**:
   `ProbabilityTheory.IsFKPPGeneralizedSolution`, `ProbabilityTheory.IsFKPPDuhamelSolution`,
   `ProbabilityTheory.fkppGeneralizedSolution`, initial-value lemmas, and equilibrium/non-solution
   witnesses on `ℝ`.
3. **Variation of constants, Duhamel equivalence, and short-time Lipschitz continuity**:
   joint measurability and integrability of path payoffs and operators, the screened
   variation-of-constants identity (`ProbabilityTheory.fkppFeynmanKacOp_eq_duhamel`), equivalence
   of generalized and Duhamel solutions
   (`ProbabilityTheory.isFKPPGeneralizedSolution_iff_isFKPPDuhamelSolution`), and the short-time
   Lipschitz estimate (`ProbabilityTheory.abs_fkppFeynmanKacOp_sub_le`).

## Main declarations

* `ProbabilityTheory.fkppFeynmanKacOp`, `ProbabilityTheory.fkppDuhamelOp`,
  `ProbabilityTheory.shift_intervalIntegral_fkpp`,
  `ProbabilityTheory.abs_intervalIntegral_one_sub_fkpp_le`,
  `ProbabilityTheory.abs_fkppPathPayoff_le`.
* `ProbabilityTheory.IsFKPPGeneralizedSolution`, `ProbabilityTheory.isFKPPGeneralizedSolution_iff`,
  `ProbabilityTheory.IsFKPPDuhamelSolution`, `ProbabilityTheory.isFKPPDuhamelSolution_iff`,
  `ProbabilityTheory.fkppFeynmanKacOp_zero`, `ProbabilityTheory.fkppDuhamelOp_zero`,
  `ProbabilityTheory.fkppGeneralizedSolution`, `ProbabilityTheory.fkppGeneralizedSolution_zero`,
  `ProbabilityTheory.isFKPPGeneralizedSolution_const_one`,
  `ProbabilityTheory.isFKPPDuhamelSolution_const_one`,
  `ProbabilityTheory.exists_not_isFKPPGeneralizedSolution_real`,
  `ProbabilityTheory.exists_not_isFKPPDuhamelSolution_real`.
* `ProbabilityTheory.integral_exp_linear_sub`,
  `ProbabilityTheory.intervalIntegrable_one_sub_fkpp`,
  `ProbabilityTheory.measurable_fkppPathPayoff`, `ProbabilityTheory.integrable_fkppPathPayoff`,
  `ProbabilityTheory.measurable_fkppFeynmanKacOp`, `ProbabilityTheory.measurable_fkppDuhamelOp`,
  `ProbabilityTheory.integrable_path_mul_two_sub`,
  `ProbabilityTheory.intervalIntegrable_duhamel_term`.
* `ProbabilityTheory.fkppFeynmanKacOp_eq_duhamel`,
  `ProbabilityTheory.isFKPPGeneralizedSolution_iff_isFKPPDuhamelSolution`,
  `ProbabilityTheory.abs_fkppFeynmanKacOp_sub_le`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### FKPP Feynman–Kac and screened Duhamel operators and pathwise bounds -/

section FKPPFeynmanKacAndDuhamelOperators

variable {S : Type*} [TopologicalSpace S]

/-- Given a continuous-path measure family `P` on `S`, reaction rate `β : ℝ`, and initial data
`u₀ : S → ℝ`, the nonlinear FKPP Feynman–Kac operator maps `u : ℝ≥0 → S → ℝ` to
`(t, x) ↦ ∫ ω, u₀ (ω t) * exp (β * ∫ s in 0..t, (1 - u (t - s.toNNReal) (ω s.toNNReal))) ∂P x`. -/
noncomputable def fkppFeynmanKacOp (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) : ℝ :=
  ∫ ω, u₀ (ω t) * Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
    (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x

/-- Definitional equality for `ProbabilityTheory.fkppFeynmanKacOp`. -/
theorem fkppFeynmanKacOp_def (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ)
    (u : ℝ≥0 → S → ℝ) :
    fkppFeynmanKacOp P β u₀ u = fun t x ↦
      ∫ ω, u₀ (ω t) * Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
        (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fkppFeynmanKacOp`. -/
@[simp, grind =]
theorem fkppFeynmanKacOp_apply (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ)
    (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    fkppFeynmanKacOp P β u₀ u t x = ∫ ω, u₀ (ω t) * Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) ∂P x := rfl

/-- Given a continuous-path measure family `P` on `S`, reaction rate `β : ℝ`, and initial data
`u₀ : S → ℝ`, the screened FKPP Duhamel operator maps `u : ℝ≥0 → S → ℝ` to
`e^{-β t} ∫ u₀ (ω t) ∂P x + ∫_0^t β e^{-β s} (∫ u (t - s, ω s) (2 - u (t - s, ω s)) ∂P x) ds`. -/
noncomputable def fkppDuhamelOp (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) : ℝ :=
  Real.exp (-β * (t : ℝ)) * (∫ ω, u₀ (ω t) ∂P x) +
    ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
      (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x)

/-- Definitional equality for `ProbabilityTheory.fkppDuhamelOp`. -/
theorem fkppDuhamelOp_def (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ)
    (u : ℝ≥0 → S → ℝ) :
    fkppDuhamelOp P β u₀ u = fun (t : ℝ≥0) (x : S) ↦
      Real.exp (-β * (t : ℝ)) * (∫ ω, u₀ (ω t) ∂P x) +
        ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
          (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
            (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.fkppDuhamelOp`. -/
@[simp, grind =]
theorem fkppDuhamelOp_apply (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ)
    (u : ℝ≥0 → S → ℝ) (t : ℝ≥0) (x : S) :
    fkppDuhamelOp P β u₀ u t x = Real.exp (-β * (t : ℝ)) * (∫ ω, u₀ (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
        (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := rfl

/-- For `s ≤ t`, reindexing the FKPP path integral over `[s, t]` by `r = τ + s` expresses it as
an integral over `[0, t - s]` along `pathShift s ω`. -/
theorem shift_intervalIntegral_fkpp (u : ℝ≥0 → S → ℝ) (ω : C(ℝ≥0, S))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ r in (s : ℝ)..(t : ℝ), (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r))) =
      ∫ τ in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        (1 - u (t - s - Real.toNNReal τ) (pathShift s ω (Real.toNNReal τ))) := by
  have h0s : (0 : ℝ) + (s : ℝ) = (s : ℝ) := zero_add _
  have hsub : ((t - s : ℝ≥0) : ℝ) + (s : ℝ) = (t : ℝ) := by rw [NNReal.coe_sub hst, sub_add_cancel]
  rw [← h0s, ← hsub, ← intervalIntegral.integral_comp_add_right
    (fun r ↦ 1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r))) (s : ℝ)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hτ
  have htoNN : Real.toNNReal (τ + (s : ℝ)) = s + Real.toNNReal τ := by
    rw [Real.toNNReal_add hτ.1.le (NNReal.coe_nonneg s), Real.toNNReal_coe, add_comm]
  rw [htoNN, tsub_add_eq_tsub_tsub, add_comm s, pathShift_apply]

/-- When `0 ≤ u ≤ 1` everywhere, the pathwise FKPP occupation integral over `[0, b]` has absolute
value at most `b`. -/
theorem abs_intervalIntegral_one_sub_fkpp_le {u : ℝ≥0 → S → ℝ}
    (hu_mem : ∀ s y, 0 ≤ u s y ∧ u s y ≤ 1) (t b : ℝ≥0) (ω : C(ℝ≥0, S)) :
    |∫ s in (0 : ℝ)..(b : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))| ≤ (b : ℝ) := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := (b : ℝ)) fun s _ ↦ by
      rcases hu_mem (t - Real.toNNReal s) (ω (Real.toNNReal s)) with ⟨h0, h1⟩
      have h1u : 0 ≤ 1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg h1u]; linarith
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg b), one_mul] at hle
  exact hle

/-- Pointwise bound `|u₀ (ω t) * exp (β * ∫_0^t (1 - u))| ≤ M₀ * exp (|β| * t)` when `|u₀| ≤ M₀`
and `0 ≤ u ≤ 1`. -/
theorem abs_fkppPathPayoff_le (β : ℝ) {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀) {u : ℝ≥0 → S → ℝ}
    (hu_mem : ∀ t y, 0 ≤ u t y ∧ u t y ≤ 1) (t : ℝ≥0) (ω : C(ℝ≥0, S)) :
    |u₀ (ω t) * Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))))| ≤
      M₀ * Real.exp (|β| * (t : ℝ)) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hu₀_bdd (ω t)) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    ((abs_nonneg _).trans (hu₀_bdd (ω t)))
  calc β * ∫ s in (0 : ℝ)..(t : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))
      ≤ |β| * |∫ s in (0 : ℝ)..(t : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |β| * (t : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_intervalIntegral_one_sub_fkpp_le hu_mem t t ω)
          (abs_nonneg β)

end FKPPFeynmanKacAndDuhamelOperators

/-! ### Generalized and Duhamel FKPP solution predicates, canonical selector, and witnesses -/

section FKPPSolutionPredicates

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- A function `u : ℝ≥0 → S → ℝ` is a generalized FKPP solution for `(P, β, u₀)` if it is jointly
measurable on `ℝ≥0 × S`, takes values in `[0, 1]`, and satisfies `u = fkppFeynmanKacOp P β u₀ u`
everywhere on `ℝ≥0 × S`. -/
def IsFKPPGeneralizedSolution (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ (∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1) ∧
    ∀ (t : ℝ≥0) (x : S), u t x = fkppFeynmanKacOp P β u₀ u t x

/-- Unfolding equivalence for `ProbabilityTheory.IsFKPPGeneralizedSolution`. -/
@[simp, grind =]
theorem isFKPPGeneralizedSolution_iff (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) :
    IsFKPPGeneralizedSolution P β u₀ u ↔
      Measurable (Function.uncurry u) ∧ (∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1) ∧
        ∀ (t : ℝ≥0) (x : S), u t x = fkppFeynmanKacOp P β u₀ u t x := Iff.rfl

/-- Constructor for `ProbabilityTheory.IsFKPPGeneralizedSolution`. -/
theorem IsFKPPGeneralizedSolution.mk {P : S → Measure C(ℝ≥0, S)} {β : ℝ}
    {u₀ : S → ℝ} {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1)
    (hu_fix : ∀ (t : ℝ≥0) (x : S), u t x = fkppFeynmanKacOp P β u₀ u t x) :
    IsFKPPGeneralizedSolution P β u₀ u := ⟨hu_meas, hu_mem, hu_fix⟩

/-- Joint measurability of a generalized FKPP solution. -/
theorem IsFKPPGeneralizedSolution.measurable {P : S → Measure C(ℝ≥0, S)} {β : ℝ}
    {u₀ : S → ℝ} {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) :
    Measurable (Function.uncurry u) := hu.1

/-- Pointwise $[0, 1]$-bounds for a generalized FKPP solution. -/
theorem IsFKPPGeneralizedSolution.bounds {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    0 ≤ u t x ∧ u t x ≤ 1 := hu.2.1 t x

/-- Pointwise nonnegativity of a generalized FKPP solution. -/
theorem IsFKPPGeneralizedSolution.nonneg {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    0 ≤ u t x := (hu.2.1 t x).1

/-- Pointwise upper bound by $1$ for a generalized FKPP solution. -/
theorem IsFKPPGeneralizedSolution.le_one {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x ≤ 1 := (hu.2.1 t x).2

/-- Pointwise membership in `Set.Icc 0 1` for a generalized FKPP solution. -/
theorem IsFKPPGeneralizedSolution.mem_Icc {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x ∈ Icc (0 : ℝ) 1 := hu.2.1 t x

/-- Fixed-point identity for a generalized FKPP solution under
`ProbabilityTheory.fkppFeynmanKacOp`. -/
theorem IsFKPPGeneralizedSolution.fixed_eq {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPGeneralizedSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x = fkppFeynmanKacOp P β u₀ u t x := hu.2.2 t x

/-- A function `u : ℝ≥0 → S → ℝ` is a screened Duhamel FKPP solution for `(P, β, u₀)` if it is
jointly measurable on `ℝ≥0 × S`, takes values in `[0, 1]`, and satisfies
`u = fkppDuhamelOp P β u₀ u` everywhere on `ℝ≥0 × S`. -/
def IsFKPPDuhamelSolution (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ (∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1) ∧
    ∀ (t : ℝ≥0) (x : S), u t x = fkppDuhamelOp P β u₀ u t x

/-- Unfolding equivalence for `ProbabilityTheory.IsFKPPDuhamelSolution`. -/
@[simp, grind =]
theorem isFKPPDuhamelSolution_iff (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) :
    IsFKPPDuhamelSolution P β u₀ u ↔
      Measurable (Function.uncurry u) ∧ (∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1) ∧
        ∀ (t : ℝ≥0) (x : S), u t x = fkppDuhamelOp P β u₀ u t x := Iff.rfl

/-- Constructor for `ProbabilityTheory.IsFKPPDuhamelSolution`. -/
theorem IsFKPPDuhamelSolution.mk {P : S → Measure C(ℝ≥0, S)} {β : ℝ}
    {u₀ : S → ℝ} {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ (t : ℝ≥0) (x : S), 0 ≤ u t x ∧ u t x ≤ 1)
    (hu_fix : ∀ (t : ℝ≥0) (x : S), u t x = fkppDuhamelOp P β u₀ u t x) :
    IsFKPPDuhamelSolution P β u₀ u := ⟨hu_meas, hu_mem, hu_fix⟩

/-- Joint measurability of a screened Duhamel FKPP solution. -/
theorem IsFKPPDuhamelSolution.measurable {P : S → Measure C(ℝ≥0, S)} {β : ℝ}
    {u₀ : S → ℝ} {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) :
    Measurable (Function.uncurry u) := hu.1

/-- Pointwise $[0, 1]$-bounds for a screened Duhamel FKPP solution. -/
theorem IsFKPPDuhamelSolution.bounds {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    0 ≤ u t x ∧ u t x ≤ 1 := hu.2.1 t x

/-- Pointwise nonnegativity of a screened Duhamel FKPP solution. -/
theorem IsFKPPDuhamelSolution.nonneg {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    0 ≤ u t x := (hu.2.1 t x).1

/-- Pointwise upper bound by $1$ for a screened Duhamel FKPP solution. -/
theorem IsFKPPDuhamelSolution.le_one {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x ≤ 1 := (hu.2.1 t x).2

/-- Pointwise membership in `Set.Icc 0 1` for a screened Duhamel FKPP solution. -/
theorem IsFKPPDuhamelSolution.mem_Icc {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x ∈ Icc (0 : ℝ) 1 := hu.2.1 t x

/-- Fixed-point identity for a screened Duhamel FKPP solution under
`ProbabilityTheory.fkppDuhamelOp`. -/
theorem IsFKPPDuhamelSolution.fixed_eq {P : S → Measure C(ℝ≥0, S)} {β : ℝ} {u₀ : S → ℝ}
    {u : ℝ≥0 → S → ℝ} (hu : IsFKPPDuhamelSolution P β u₀ u) (t : ℝ≥0) (x : S) :
    u t x = fkppDuhamelOp P β u₀ u t x := hu.2.2 t x

/-- Under `IsMarkovPathLawFamily P`, `fkppFeynmanKacOp P β u₀ u 0 x` recovers `u₀ x`. -/
theorem fkppFeynmanKacOp_zero {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) (x : S) :
    fkppFeynmanKacOp P β u₀ u 0 x = u₀ x := by
  have := hP.isProbabilityMeasure x
  rw [fkppFeynmanKacOp_apply]
  have hae : (fun ω : C(ℝ≥0, S) ↦ u₀ (ω 0) * Real.exp (β * ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ),
      (1 - u (0 - Real.toNNReal s) (ω (Real.toNNReal s))))) =ᵐ[P x] fun _ ↦ u₀ x := by
    filter_upwards [hP.ae_eval_zero_eq x] with ω hω; simp [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Under `IsMarkovPathLawFamily P`, `fkppDuhamelOp P β u₀ u 0 x` recovers `u₀ x`. -/
theorem fkppDuhamelOp_zero {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (β : ℝ) (u₀ : S → ℝ) (u : ℝ≥0 → S → ℝ) (x : S) :
    fkppDuhamelOp P β u₀ u 0 x = u₀ x := by
  have := hP.isProbabilityMeasure x
  rw [fkppDuhamelOp_apply]
  have hae : (fun ω : C(ℝ≥0, S) ↦ u₀ (ω 0)) =ᵐ[P x] fun _ ↦ u₀ x := by
    filter_upwards [hP.ae_eval_zero_eq x] with ω hω; simp [hω]
  simp [integral_congr_ae hae]

/-- Canonical generalized FKPP solution `(t, x) ↦ fkppGeneralizedSolution P β u₀ t x`, equal to
`u₀ x` at `t = 0` and selected from `IsFKPPGeneralizedSolution P β u₀` for `t > 0` when a
generalized FKPP solution exists (defaulting to `u₀ x` otherwise). -/
noncomputable def fkppGeneralizedSolution (P : S → Measure C(ℝ≥0, S)) (β : ℝ)
    (u₀ : S → ℝ) (t : ℝ≥0) (x : S) : ℝ := by
  classical exact (if t = 0 then u₀ x else
    if h : ∃ u : ℝ≥0 → S → ℝ, IsFKPPGeneralizedSolution P β u₀ u then Classical.choose h t x
    else u₀ x)

/-- Definitional equality for `ProbabilityTheory.fkppGeneralizedSolution`. -/
theorem fkppGeneralizedSolution_def (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ)
    (t : ℝ≥0) (x : S) :
    fkppGeneralizedSolution P β u₀ t x = (by
      classical exact (if t = 0 then u₀ x else
        if h : ∃ u : ℝ≥0 → S → ℝ, IsFKPPGeneralizedSolution P β u₀ u then Classical.choose h t x
        else u₀ x)) := rfl

/-- At initial time `t = 0`, `ProbabilityTheory.fkppGeneralizedSolution` evaluates to `u₀ x`. -/
@[simp, grind =]
theorem fkppGeneralizedSolution_zero (P : S → Measure C(ℝ≥0, S)) (β : ℝ) (u₀ : S → ℝ) (x : S) :
    fkppGeneralizedSolution P β u₀ 0 x = u₀ x := by
  rw [fkppGeneralizedSolution_def]; simp

/-- For any family of probability measures `P : S → Measure C(ℝ≥0, S)` and any `β : ℝ`, the
constant equilibrium `u ≡ 1` is a generalized FKPP solution for unit initial data `u₀ ≡ 1`. -/
theorem isFKPPGeneralizedSolution_const_one {P : S → Measure C(ℝ≥0, S)}
    (hprob : ∀ x : S, IsProbabilityMeasure (P x)) (β : ℝ) :
    IsFKPPGeneralizedSolution P β (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  refine ⟨measurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun t x ↦ ?_⟩
  have := hprob x
  simp [fkppFeynmanKacOp_apply]

/-- For any family of probability measures `P : S → Measure C(ℝ≥0, S)` and any `β : ℝ`, the
constant equilibrium `u ≡ 1` is a screened Duhamel FKPP solution for unit initial data `u₀ ≡ 1`. -/
theorem isFKPPDuhamelSolution_const_one {P : S → Measure C(ℝ≥0, S)}
    (hprob : ∀ x : S, IsProbabilityMeasure (P x)) (β : ℝ) :
    IsFKPPDuhamelSolution P β (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  refine ⟨measurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun t x ↦ ?_⟩
  have := hprob x
  have hexp : ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) =
      1 - Real.exp (-β * (t : ℝ)) := by
    have hd : ∀ s ∈ uIcc 0 (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-β * s)) (β * Real.exp (-β * s)) s := fun s _ ↦ by
      convert ((hasDerivAt_id' s).const_mul (-β)).exp.neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
    simp; ring
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [fkppDuhamelOp_apply]
  simp only [h21, mul_one, integral_const, probReal_univ, one_smul]
  rw [hexp]; ring

end FKPPSolutionPredicates

section FKPPWitnessesReal

/-- Negative witness on `ℝ`: for `wienerPathLaw` and `u₀ ≡ 1`, there exists a jointly measurable
`[0, 1]`-valued function `u : ℝ≥0 → ℝ → ℝ` that is not a generalized FKPP solution. -/
theorem exists_not_isFKPPGeneralizedSolution_real (β : ℝ) :
    ∃ u : ℝ≥0 → ℝ → ℝ, Measurable (Function.uncurry u) ∧
      (∀ t x, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      ¬ IsFKPPGeneralizedSolution wienerPathLaw β (fun _ ↦ 1) u := by
  refine ⟨fun _ _ ↦ 0, measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun hu ↦ ?_⟩
  have h0 := hu.fixed_eq 0 0
  rw [fkppFeynmanKacOp_zero isMarkovPathLawFamily_wienerPathLaw] at h0
  exact zero_ne_one h0

/-- Negative witness on `ℝ`: for `wienerPathLaw` and `u₀ ≡ 1`, there exists a jointly measurable
`[0, 1]`-valued function `u : ℝ≥0 → ℝ → ℝ` that is not a screened Duhamel FKPP solution. -/
theorem exists_not_isFKPPDuhamelSolution_real (β : ℝ) :
    ∃ u : ℝ≥0 → ℝ → ℝ, Measurable (Function.uncurry u) ∧
      (∀ t x, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      ¬ IsFKPPDuhamelSolution wienerPathLaw β (fun _ ↦ 1) u := by
  refine ⟨fun _ _ ↦ 0, measurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun hu ↦ ?_⟩
  have h0 := hu.fixed_eq 0 0
  rw [fkppDuhamelOp_zero isMarkovPathLawFamily_wienerPathLaw] at h0
  exact zero_ne_one h0

end FKPPWitnessesReal

/-! ### Analytical helpers, measurability, variation of constants, and short-time Lipschitz -/

section PureAnalyticalHelpers

private lemma exp_intervalIntegral_sub_exp {a : ℝ → ℝ} {t : ℝ}
    (β : ℝ) (ha : IntervalIntegrable a volume 0 t) :
    Real.exp (∫ r in (0 : ℝ)..t, a r) - Real.exp (-β * t) =
      ∫ s in (0 : ℝ)..t, (β + a s) * Real.exp (-β * s + ∫ r in s..t, a r) := by
  let F : ℝ → ℝ := fun s ↦ -β * s + ((∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s, a r)
  have hF_eq : ∀ s ∈ uIcc 0 t, F s = -β * s + ∫ r in s..t, a r := fun s hs ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (ha.mono_set (uIcc_subset_uIcc_left hs)) (ha.mono_set (uIcc_subset_uIcc_right hs))]
  have hlin_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ -β * s) 0 t :=
    ((contDiff_const.mul contDiff_id).contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ∫ r in (0 : ℝ)..t, a r) 0 t :=
    (contDiff_const.contDiffOn (s := uIcc 0 t)).absolutelyContinuousOnInterval
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t :=
    hlin_ac.add (hconst_ac.sub (ha.absolutelyContinuousOnInterval_intervalIntegral (by simp)))
  have hV : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt F (-(β + a s)) s := by
    filter_upwards [ha.ae_hasDerivAt_integral] with s hs hmem
    have hd : HasDerivAt F (-β * 1 + (0 - a s)) s :=
      ((hasDerivAt_id s).const_mul (-β)).add
        ((hasDerivAt_const s (∫ r in (0 : ℝ)..t, a r)).sub (hs (uIoc_subset_uIcc hmem) 0 (by simp)))
    convert hd using 1; ring
  have hftc := hF_ac.integral_fderiv_apply_eq_sub hV (Real.contDiff_exp.of_le le_top)
  have hae : ∀ᵐ s, s ∈ uIoc 0 t →
      fderiv ℝ Real.exp (F s) (-(β + a s)) =
        -((β + a s) * Real.exp (-β * s + ∫ r in s..t, a r)) := by
    refine Filter.Eventually.of_forall fun s hmem ↦ ?_
    rw [(Real.hasDerivAt_exp (F s)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, hF_eq s (uIoc_subset_uIcc hmem)]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg] at hftc
  simp only [F, mul_zero, intervalIntegral.integral_same, sub_zero, zero_add, sub_self,
    add_zero] at hftc
  linarith

/-- For `L ≠ 0`, `∫ s in 0..t, exp (L * (t - s)) = (exp (L * t) - 1) / L`. -/
theorem integral_exp_linear_sub (L t : ℝ) (hL : L ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (L * (t - s)) = (Real.exp (L * t) - 1) / L := by
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun s : ℝ ↦ -(Real.exp (L * (t - s)) / L)) (Real.exp (L * (t - s))) s := by
    intro s _
    have hd1 : HasDerivAt (fun s : ℝ ↦ L * (t - s)) (L * (0 - 1)) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul L
    convert (hd1.exp.div_const L).neg using 1
    field_simp [hL]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp; ring

end PureAnalyticalHelpers

section FKPPMeasurabilityAndIntegrability

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- For jointly measurable `[0, 1]`-valued `u : ℝ≥0 → S → ℝ` and any continuous path `ω`,
`r ↦ 1 - u (t - r.toNNReal) (ω r.toNNReal)` is interval integrable on `a..b`. -/
theorem intervalIntegrable_one_sub_fkpp {u : ℝ≥0 → S → ℝ}
    (hu_meas : Measurable (Function.uncurry u)) (hu_mem : ∀ s y, 0 ≤ u s y ∧ u s y ≤ 1)
    (t : ℝ≥0) (ω : C(ℝ≥0, S)) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ 1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r))) volume a b := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable
    (Integrable.mono' (integrableOn_const (C := 1) (hs := by simp)) ?_ ?_)
  · have hm : Measurable (fun r : ℝ ↦ (t - Real.toNNReal r, ω (Real.toNNReal r))) :=
      (measurable_const.sub measurable_real_toNNReal).prodMk
        (ω.continuous.measurable.comp measurable_real_toNNReal)
    exact (measurable_const.sub (hu_meas.comp hm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun r ↦ ?_
    rcases hu_mem (t - Real.toNNReal r) (ω (Real.toNNReal r)) with ⟨h0, h1⟩
    have h1u : 0 ≤ 1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg h1u]; linarith

/-- Joint measurability on `ℝ≥0 × C(ℝ≥0, S)` of the nonlinear FKPP Feynman–Kac path payoff. -/
theorem measurable_fkppPathPayoff (β : ℝ) {u₀ : S → ℝ} (hu₀ : Measurable u₀)
    {u : ℝ≥0 → S → ℝ} (hu : Measurable (Function.uncurry u)) :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, S) ↦ u₀ (p.2 p.1) * Real.exp (β * ∫ s in (0 : ℝ)..(p.1 : ℝ),
      (1 - u (p.1 - Real.toNNReal s) (p.2 (Real.toNNReal s))))) := by
  have hInt : Measurable (fun p : ℝ≥0 × C(ℝ≥0, S) ↦
      ∫ s in (0 : ℝ)..(p.1 : ℝ), (1 - u (p.1 - Real.toNNReal s) (p.2 (Real.toNNReal s)))) := by
    refine measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × C(ℝ≥0, S) ↦ (p.1 : ℝ))
      (NNReal.continuous_coe.measurable.comp measurable_fst) (fun p ↦ NNReal.coe_nonneg p.1) ?_
    have h1 : Measurable (fun q : (ℝ≥0 × C(ℝ≥0, S)) × ℝ ↦ q.1.1 - Real.toNNReal q.2) :=
      measurable_fst.fst.sub (measurable_real_toNNReal.comp measurable_snd)
    have h2 : Measurable (fun q : (ℝ≥0 × C(ℝ≥0, S)) × ℝ ↦ q.1.2 (Real.toNNReal q.2)) :=
      (continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)
    exact measurable_const.sub (hu.comp (h1.prodMk h2))
  exact (hu₀.comp (continuous_eval.comp continuous_swap).measurable).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul hInt))

/-- Bochner integrability under `P x` of the nonlinear FKPP Feynman–Kac path payoff for bounded
measurable `u₀` and jointly measurable `[0, 1]`-valued `u`. -/
theorem integrable_fkppPathPayoff {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ s y, 0 ≤ u s y ∧ u s y ≤ 1) (t : ℝ≥0) (x : S) :
    Integrable (fun ω ↦ u₀ (ω t) * Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
      (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))))) (P x) := by
  have := hP.isProbabilityMeasure x
  exact Integrable.mono' (integrable_const (M₀ * Real.exp (|β| * (t : ℝ))))
    (((measurable_fkppPathPayoff β hu₀_meas hu_meas).comp
      (measurable_prodMk_left (m := inferInstance))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ abs_fkppPathPayoff_le β hu₀_bdd hu_mem t ω)

/-- Joint measurability of `fkppFeynmanKacOp P β u₀ u` on `ℝ≥0 × S`. -/
theorem measurable_fkppFeynmanKacOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {u₀ : S → ℝ} (hu₀ : Measurable u₀)
    {u : ℝ≥0 → S → ℝ} (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (fkppFeynmanKacOp P β u₀ u)) :=
  measurable_integral_pathLaw hP
    ((measurable_fkppPathPayoff β hu₀ hu).comp (measurable_fst.prodMk measurable_snd.snd))

/-- Joint measurability of `fkppDuhamelOp P β u₀ u` on `ℝ≥0 × S`. -/
theorem measurable_fkppDuhamelOp {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {u₀ : S → ℝ} (hu₀ : Measurable u₀)
    {u : ℝ≥0 → S → ℝ} (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (fkppDuhamelOp P β u₀ u)) := by
  have hterm1 : Measurable (fun p : ℝ≥0 × S ↦
      Real.exp (-β * (p.1 : ℝ)) * ∫ ω, u₀ (ω p.1) ∂P p.2) := by
    have hexp : Measurable (fun p : ℝ≥0 × S ↦ Real.exp (-β * (p.1 : ℝ))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))
    have hint : Measurable (fun p : ℝ≥0 × S ↦ ∫ ω, u₀ (ω p.1) ∂P p.2) :=
      measurable_integral_pathLaw (F := fun q : ℝ≥0 × S × C(ℝ≥0, S) ↦ u₀ (q.2.2 q.1)) hP
        (hu₀.comp ((continuous_eval.comp continuous_swap).measurable.comp
          (measurable_fst.prodMk measurable_snd.snd)))
    exact hexp.mul hint
  have hinner : Measurable (fun q : (ℝ≥0 × ℝ≥0) × S ↦
      ∫ ω, u q.1.1 (ω q.1.2) * (2 - u q.1.1 (ω q.1.2)) ∂P q.2) := by
    have hval : Measurable (fun r : (ℝ≥0 × ℝ≥0) × S × C(ℝ≥0, S) ↦ u r.1.1 (r.2.2 r.1.2)) :=
      hu.comp (measurable_fst.fst.prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          (measurable_fst.snd.prodMk measurable_snd.snd)))
    exact measurable_integral_pathLaw hP (F := fun r : (ℝ≥0 × ℝ≥0) × S × C(ℝ≥0, S) ↦
        u r.1.1 (r.2.2 r.1.2) * (2 - u r.1.1 (r.2.2 r.1.2)))
      (hval.mul (measurable_const.sub hval))
  have hterm2 : Measurable (fun p : ℝ≥0 × S ↦ ∫ s in (0 : ℝ)..(p.1 : ℝ), β * Real.exp (-β * s) *
        (∫ ω, u (p.1 - Real.toNNReal s) (ω (Real.toNNReal s)) *
          (2 - u (p.1 - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P p.2)) := by
    refine measurable_intervalIntegral_zero (g := fun p : ℝ≥0 × S ↦ (p.1 : ℝ))
      (NNReal.continuous_coe.measurable.comp measurable_fst) (fun p ↦ NNReal.coe_nonneg p.1) ?_
    have hcoef : Measurable (fun q : (ℝ≥0 × S) × ℝ ↦ β * Real.exp (-β * q.2)) :=
      measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
    have hsub : Measurable (fun q : (ℝ≥0 × S) × ℝ ↦
        ((q.1.1 - Real.toNNReal q.2, Real.toNNReal q.2), q.1.2)) :=
      ((measurable_fst.fst.sub (measurable_real_toNNReal.comp measurable_snd)).prodMk
        (measurable_real_toNNReal.comp measurable_snd)).prodMk measurable_fst.snd
    exact hcoef.mul (hinner.comp hsub)
  exact hterm1.add hterm2

/-- Bochner integrability under `P x` of `ω ↦ v r (ω s) * (2 - u r (ω s))` when `|v r| ≤ B` and
`0 ≤ u r ≤ 1`. -/
theorem integrable_path_mul_two_sub {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {v u : ℝ≥0 → S → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hu_meas : Measurable (Function.uncurry u))
    {r s : ℝ≥0} {B : ℝ} (hv_bdd : ∀ y, |v r y| ≤ B)
    (hu_mem : ∀ y, 0 ≤ u r y ∧ u r y ≤ 1) (x : S) :
    Integrable (fun ω ↦ v r (ω s) * (2 - u r (ω s))) (P x) := by
  have := hP.isProbabilityMeasure x
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv_bdd x)
  refine Integrable.mono' (integrable_const (2 * B)) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hm1 : Measurable (fun ω : C(ℝ≥0, S) ↦ v r (ω s)) :=
      (hv_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
        (ContinuousMap.measurable_eval s)
    have hm2 : Measurable (fun ω : C(ℝ≥0, S) ↦ 2 - u r (ω s)) :=
      measurable_const.sub ((hu_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
        (ContinuousMap.measurable_eval s))
    exact (hm1.mul hm2).aestronglyMeasurable
  · rcases hu_mem (ω s) with ⟨h0, h1⟩
    have h2u : 0 ≤ 2 - u r (ω s) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2u]
    linarith [mul_le_mul (hv_bdd (ω s)) (by linarith : 2 - u r (ω s) ≤ 2) h2u hB]

/-- Interval integrability on `0..t` of the screened Duhamel reaction integrand. -/
theorem intervalIntegrable_duhamel_term {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {v u : ℝ≥0 → S → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hu_meas : Measurable (Function.uncurry u))
    {t : ℝ≥0} {B : ℝ} (hv_bdd : ∀ r, r ≤ t → ∀ y, |v r y| ≤ B)
    (hu_mem' : ∀ r y, 0 ≤ u r y ∧ u r y ≤ 1) (x : S) :
    IntervalIntegrable (fun s ↦ β * Real.exp (-β * s) *
      ∫ ω, v (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) volume 0 (t : ℝ) := by
  have := hP.isProbabilityMeasure x
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv_bdd 0 zero_le x)
  refine MeasureTheory.IntegrableOn.intervalIntegrable (Integrable.mono'
    (integrableOn_const (C := |β| * Real.exp (|β| * (t : ℝ)) * (2 * B)) (hs := by simp)) ?_ ?_)
  · have hm1 : Measurable (fun s : ℝ ↦ β * Real.exp (-β * s)) := by fun_prop
    have ha1 : Measurable (fun q : ℝ × S × C(ℝ≥0, S) ↦
        (t - Real.toNNReal q.1, q.2.2 (Real.toNNReal q.1))) :=
      (measurable_const.sub (measurable_real_toNNReal.comp measurable_fst)).prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp
          ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.snd))
    have hm2 : Measurable (fun q : ℝ × S × C(ℝ≥0, S) ↦
        v (t - Real.toNNReal q.1) (q.2.2 (Real.toNNReal q.1)) *
          (2 - u (t - Real.toNNReal q.1) (q.2.2 (Real.toNNReal q.1)))) :=
      (hv_meas.comp ha1).mul (measurable_const.sub (hu_meas.comp ha1))
    exact (hm1.mul ((measurable_integral_pathLaw hP hm2).comp
      (measurable_prodMk_right (m := inferInstance)))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIcc]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t), mem_Icc] at hs
    have hexp_le : |β * Real.exp (-β * s)| ≤ |β| * Real.exp (|β| * (t : ℝ)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (neg_le_abs β) hs.1).trans
          (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg β)))) (abs_nonneg β)
    have hint_le : |∫ ω, v (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
        (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x| ≤ 2 * B := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 2 * B)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      rcases hu_mem' (t - Real.toNNReal s) (ω (Real.toNNReal s)) with ⟨h0, h1⟩
      have h2u : 0 ≤ 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2u]
      linarith [mul_le_mul (hv_bdd (t - Real.toNNReal s) tsub_le_self (ω (Real.toNNReal s)))
        (by linarith : 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) ≤ 2) h2u hB]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hexp_le hint_le (abs_nonneg _) (by positivity)

end FKPPMeasurabilityAndIntegrability

/-! ### Screened variation of constants, Duhamel equivalence, and short-time Lipschitz bound -/

section FKPPVariationOfConstantsAndEquivalence

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- On a Borel space `S` equipped with a Markov path law family `P`, for any `β : ℝ`, bounded
Borel measurable `u₀ : S → ℝ`, and jointly measurable `[0, 1]`-valued `u : ℝ≥0 → S → ℝ`,
`fkppFeynmanKacOp P β u₀ u` satisfies the screened variation-of-constants Duhamel identity. -/
theorem fkppFeynmanKacOp_eq_duhamel {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (β : ℝ) {u₀ : S → ℝ} {M₀ : ℝ}
    (hu₀_meas : Measurable u₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    {u : ℝ≥0 → S → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_mem : ∀ t y, 0 ≤ u t y ∧ u t y ≤ 1) (t : ℝ≥0) (x : S) :
    fkppFeynmanKacOp P β u₀ u t x = Real.exp (-β * (t : ℝ)) * (∫ ω, u₀ (ω t) ∂P x) +
      ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
        (∫ ω, fkppFeynmanKacOp P β u₀ u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
          (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) := by
  have := hP.isProbabilityMeasure x
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd x)
  have hpay_meas := measurable_fkppPathPayoff β hu₀_meas hu_meas
  let K : ℝ × C(ℝ≥0, S) → ℝ := fun p ↦ let s' : ℝ≥0 := Real.toNNReal p.1
    β * Real.exp (-β * p.1) * ((2 - u (t - s') (p.2 s')) *
      (u₀ (pathShift s' p.2 (t - s')) * Real.exp (β * ∫ τ in (0 : ℝ)..((t - s' : ℝ≥0) : ℝ),
        (1 - u (t - s' - Real.toNNReal τ) (pathShift s' p.2 (Real.toNNReal τ))))))
  have hK_meas : Measurable K := by
    have hs' : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦ Real.toNNReal p.1) :=
      measurable_real_toNNReal.comp measurable_fst
    have hcoef : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦ β * Real.exp (-β * p.1)) := by fun_prop
    have hpre : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦
        2 - u (t - Real.toNNReal p.1) (p.2 (Real.toNNReal p.1))) :=
      measurable_const.sub (hu_meas.comp ((measurable_const.sub hs').prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp (hs'.prodMk measurable_snd))))
    have hpost : Measurable (fun p : ℝ × C(ℝ≥0, S) ↦
        u₀ (pathShift (Real.toNNReal p.1) p.2 (t - Real.toNNReal p.1)) *
          Real.exp (β * ∫ τ in (0 : ℝ)..((t - Real.toNNReal p.1 : ℝ≥0) : ℝ),
            (1 - u (t - Real.toNNReal p.1 - Real.toNNReal τ)
              (pathShift (Real.toNNReal p.1) p.2 (Real.toNNReal τ))))) :=
      hpay_meas.comp ((measurable_const.sub hs').prodMk
        (measurable_uncurry_pathShift.comp (hs'.prodMk measurable_snd)))
    exact hcoef.mul (hpre.mul hpost)
  have hK_bdd : ∀ p : ℝ × C(ℝ≥0, S), p.1 ∈ Ioc (0 : ℝ) (t : ℝ) →
      ‖K p‖ ≤ 2 * |β| * M₀ * Real.exp (2 * |β| * (t : ℝ)) := by
    rintro ⟨s, ω⟩ ⟨hs0, hst⟩
    rcases hu_mem (t - Real.toNNReal s) (ω (Real.toNNReal s)) with ⟨hu0, hu1⟩
    have h2u : 0 ≤ 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) := by linarith
    have h2u_le : 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) ≤ 2 := by linarith
    have hexp1 : Real.exp (-β * s) ≤ Real.exp (|β| * (t : ℝ)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs β) hs0.le).trans
        (mul_le_mul_of_nonneg_left hst (abs_nonneg β)))
    have hexp2 : Real.exp (|β| * ((t - Real.toNNReal s : ℝ≥0) : ℝ)) ≤ Real.exp (|β| * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr tsub_le_self)
        (abs_nonneg β))
    have hpay' := (abs_fkppPathPayoff_le β hu₀_bdd hu_mem (t - Real.toNNReal s)
      (pathShift (Real.toNNReal s) ω)).trans (mul_le_mul_of_nonneg_left hexp2 hM₀)
    have hfac1 : |β * Real.exp (-β * s)| ≤ |β| * Real.exp (|β| * (t : ℝ)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp1 (abs_nonneg β)
    have hfac2 : |(2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) *
        (u₀ (pathShift (Real.toNNReal s) ω (t - Real.toNNReal s)) *
          Real.exp (β * ∫ τ in (0 : ℝ)..((t - Real.toNNReal s : ℝ≥0) : ℝ),
            (1 - u (t - Real.toNNReal s - Real.toNNReal τ)
              (pathShift (Real.toNNReal s) ω (Real.toNNReal τ)))))| ≤
        2 * (M₀ * Real.exp (|β| * (t : ℝ))) := by
      rw [abs_mul, abs_of_nonneg h2u]
      exact mul_le_mul h2u_le hpay' (abs_nonneg _) (by positivity)
    have htwo_add : 2 * |β| * (t : ℝ) = |β| * (t : ℝ) + |β| * (t : ℝ) := by ring
    dsimp only [K]; rw [Real.norm_eq_abs, abs_mul]
    calc |β * Real.exp (-β * s)| * _
        ≤ (|β| * Real.exp (|β| * (t : ℝ))) * (2 * (M₀ * Real.exp (|β| * (t : ℝ)))) :=
          mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
      _ = 2 * |β| * M₀ * Real.exp (2 * |β| * (t : ℝ)) := by rw [htwo_add, Real.exp_add]; ring
  have hpath : ∀ ω : C(ℝ≥0, S), u₀ (ω t) * Real.exp (β * ∫ r in (0 : ℝ)..(t : ℝ),
      (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) =
      Real.exp (-β * (t : ℝ)) * u₀ (ω t) + ∫ s in Ioc (0 : ℝ) (t : ℝ), K (s, ω) := by
    intro ω
    have ha_int := (intervalIntegrable_one_sub_fkpp hu_meas hu_mem t ω 0 (t : ℝ)).const_mul β
    have hftc := exp_intervalIntegral_sub_exp β ha_int
    rw [intervalIntegral.integral_const_mul] at hftc
    have hmul : u₀ (ω t) * Real.exp (β * ∫ r in (0 : ℝ)..(t : ℝ),
        (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) -
        Real.exp (-β * (t : ℝ)) * u₀ (ω t) =
      u₀ (ω t) * ∫ s in (0 : ℝ)..(t : ℝ),
        (β + β * (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) *
          Real.exp (-β * s + ∫ r in s..(t : ℝ),
            β * (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r)))) := by
      linear_combination u₀ (ω t) * hftc
    have hcongr : u₀ (ω t) * (∫ s in (0 : ℝ)..(t : ℝ),
        (β + β * (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)))) *
          Real.exp (-β * s + ∫ r in s..(t : ℝ),
            β * (1 - u (t - Real.toNNReal r) (ω (Real.toNNReal r))))) =
        ∫ s in Ioc (0 : ℝ) (t : ℝ), K (s, ω) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hst : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hsh := shift_intervalIntegral_fkpp u ω hst
      rw [Real.coe_toNNReal s hs.1.le] at hsh; dsimp only [K]
      rw [pathShift_apply, tsub_add_cancel_of_le hst, ← hsh,
        ← intervalIntegral.integral_const_mul, Real.exp_add]; ring
    linarith
  have hu₀_int : Integrable (fun ω : C(ℝ≥0, S) ↦ Real.exp (-β * (t : ℝ)) * u₀ (ω t)) (P x) :=
    (Integrable.mono' (integrable_const M₀)
      (hu₀_meas.comp (ContinuousMap.measurable_eval t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hu₀_bdd (ω t))).const_mul _
  have hK_prod_int : Integrable K ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) := by
    have : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (P x)) := inferInstance
    refine Integrable.mono' (integrable_const (2 * |β| * M₀ * Real.exp (2 * |β| * (t : ℝ))))
      hK_meas.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        Filter.Eventually.of_forall fun ω ↦ hK_bdd (s, ω) hs
    · exact measurableSet_le hK_meas.norm measurable_const
  rw [fkppFeynmanKacOp_apply]; simp_rw [hpath]
  rw [integral_add hu₀_int hK_prod_int.integral_prod_right, integral_const_mul,
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_integral_swap hK_prod_int]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  let s' : ℝ≥0 := Real.toNNReal s
  let G : C(ℝ≥0, S) → ℝ := fun ω ↦ 2 - u (t - s') (ω s')
  let H : C(ℝ≥0, S) → ℝ := fun ω' ↦ u₀ (ω' (t - s')) *
    Real.exp (β * ∫ τ in (0 : ℝ)..((t - s' : ℝ≥0) : ℝ),
      (1 - u (t - s' - Real.toNNReal τ) (ω' (Real.toNNReal τ))))
  have hG_meas : Measurable G := measurable_const.sub
    ((hu_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
      (ContinuousMap.measurable_eval s'))
  have hH_meas : Measurable H := hpay_meas.comp (measurable_prodMk_left (m := inferInstance))
  have hG_bdd : ∀ ω, |G ω| ≤ 2 := fun ω ↦
    abs_le.mpr ⟨by linarith [(hu_mem (t - s') (ω s')).2], by linarith [(hu_mem (t - s') (ω s')).1]⟩
  have hH_bdd := abs_fkppPathPayoff_le β hu₀_bdd hu_mem (t - s')
  have hK_eq : (fun ω ↦ K (s, ω)) =
      fun ω ↦ β * Real.exp (-β * s) * (G (pathStop s' ω) * H (pathShift s' ω)) := by
    ext ω; simp [K, G, H, s']
  rw [hK_eq, integral_const_mul, hP.markov_integral s' x hG_meas hH_meas hG_bdd hH_bdd]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hH_fk : ∫ ω', H ω' ∂P (ω s') = fkppFeynmanKacOp P β u₀ u (t - s') (ω s') := by
    rw [fkppFeynmanKacOp_apply]
  dsimp only [G, s'] at hH_fk ⊢
  rw [hH_fk, pathStop_apply, min_self]; ring

/-- On a Borel space `S` equipped with a Markov path law family `P`, for any `β : ℝ` and bounded
Borel measurable initial data `u₀ : S → ℝ`, `u : ℝ≥0 → S → ℝ` satisfies `IsFKPPGeneralizedSolution`
if and only if `u` satisfies `IsFKPPDuhamelSolution`. -/
theorem isFKPPGeneralizedSolution_iff_isFKPPDuhamelSolution
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P) (β : ℝ)
    {u₀ : S → ℝ} {M₀ : ℝ} (hu₀_meas : Measurable u₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ M₀)
    (u : ℝ≥0 → S → ℝ) :
    IsFKPPGeneralizedSolution P β u₀ u ↔ IsFKPPDuhamelSolution P β u₀ u := by
  constructor
  · intro hu
    refine IsFKPPDuhamelSolution.mk hu.measurable hu.bounds fun t x ↦ ?_
    rw [hu.fixed_eq t x, fkppFeynmanKacOp_eq_duhamel hP β hu₀_meas hu₀_bdd hu.measurable
      hu.bounds t x, fkppDuhamelOp_apply]
    congr 1; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← hu.fixed_eq]
  · intro hu
    refine IsFKPPGeneralizedSolution.mk hu.measurable hu.bounds fun T x₀ ↦ ?_
    have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bdd x₀)
    let B₀ : ℝ := M₀ * Real.exp (|β| * (T : ℝ))
    let C : ℝ := B₀ + 1
    let M : ℝ := 2 * |β| * Real.exp (|β| * (T : ℝ))
    let L : ℝ := 3 * M + 1
    have hM_nn : 0 ≤ M := by positivity
    have hL_pos : 0 < L := by positivity
    have hfk_meas := measurable_fkppFeynmanKacOp hP β hu₀_meas hu.measurable
    have hfk_bdd : ∀ (t : ℝ≥0), t ≤ T → ∀ y : S, |fkppFeynmanKacOp P β u₀ u t y| ≤ B₀ := by
      intro t ht y; have := hP.isProbabilityMeasure y
      rw [fkppFeynmanKacOp_apply, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B₀)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      exact (abs_fkppPathPayoff_le β hu₀_bdd hu.bounds t ω).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg β))) hM₀)
    have hu_bdd : ∀ (t : ℝ≥0) (y : S), |u t y| ≤ 1 := fun t y ↦
      abs_le.mpr ⟨by linarith [hu.nonneg t y], hu.le_one t y⟩
    let w : ℝ≥0 → S → ℝ := fun r z ↦ fkppFeynmanKacOp P β u₀ u r z - u r z
    have hw_meas : Measurable (Function.uncurry w) := hfk_meas.sub hu.measurable
    have hbase : ∀ (t : ℝ≥0), t ≤ T → ∀ y : S, |w t y| ≤ C := fun t ht y ↦
      (abs_sub _ _).trans (add_le_add (hfk_bdd t ht y) (hu_bdd t y))
    let Sset : Set ℝ :=
      Set.range (fun p : Set.Iic T × S ↦ Real.exp (-L * (p.1.1 : ℝ)) * |w p.1.1 p.2|)
    have hS_ne : Sset.Nonempty := ⟨_, ⟨(⟨T, le_rfl⟩, x₀), rfl⟩⟩
    have hS_bdd : BddAbove Sset := ⟨C, by
      rintro _ ⟨⟨⟨t, ht⟩, y⟩, rfl⟩
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t]))).trans (hbase t ht y)⟩
    let D : ℝ := sSup Sset
    have hD_nonneg : 0 ≤ D := (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans
      (le_csSup hS_bdd ⟨(⟨T, le_rfl⟩, x₀), rfl⟩)
    have hw_le_D : ∀ (r : ℝ≥0), r ≤ T → ∀ z : S, |w r z| ≤ Real.exp (L * (r : ℝ)) * D := by
      intro r hr z
      have hmem : Real.exp (-L * (r : ℝ)) * |w r z| ≤ D := le_csSup hS_bdd ⟨(⟨r, hr⟩, z), rfl⟩
      calc |w r z| = Real.exp (L * (r : ℝ)) * (Real.exp (-L * (r : ℝ)) * |w r z|) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : L * (r : ℝ) + -L * (r : ℝ) = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
        _ ≤ Real.exp (L * (r : ℝ)) * D := mul_le_mul_of_nonneg_left hmem (Real.exp_nonneg _)
    have hD_contr : D ≤ (2 / 3 : ℝ) * D := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨⟨⟨t, ht⟩, y⟩, rfl⟩
      have := hP.isProbabilityMeasure y
      have hintA := intervalIntegrable_duhamel_term hP β hfk_meas hu.measurable (t := t) (B := B₀)
        (fun r hr z ↦ hfk_bdd r (hr.trans ht) z) hu.bounds y
      have hintB := intervalIntegrable_duhamel_term hP β hu.measurable hu.measurable (t := t)
        (B := 1) (fun r _ z ↦ hu_bdd r z) hu.bounds y
      have hrel : w t y = ∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
          (∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
            (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y) := by
        have h1 := fkppFeynmanKacOp_eq_duhamel hP β hu₀_meas hu₀_bdd hu.measurable hu.bounds t y
        have h2 := hu.fixed_eq t y; rw [fkppDuhamelOp_apply] at h2
        have hdiff : w t y = (∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
            (∫ ω, fkppFeynmanKacOp P β u₀ u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
              (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y)) -
          (∫ s in (0 : ℝ)..(t : ℝ), β * Real.exp (-β * s) *
            (∫ ω, u (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
              (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y)) := by
          dsimp only [w]; linarith
        rw [hdiff, ← intervalIntegral.integral_sub hintA hintB]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
        have hi1 := integrable_path_mul_two_sub hP hfk_meas hu.measurable
          (r := t - Real.toNNReal s) (s := Real.toNNReal s) (B := B₀)
          (hfk_bdd _ (tsub_le_self.trans ht)) (hu.bounds _) y
        have hi2 := integrable_path_mul_two_sub hP hu.measurable hu.measurable
          (r := t - Real.toNNReal s) (s := Real.toNNReal s) (B := 1) (hu_bdd _) (hu.bounds _) y
        rw [← mul_sub, ← integral_sub hi1 hi2]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
        dsimp only [w]; ring
      have hint_le : |w t y| ≤
          (M * D) * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (L * ((t : ℝ) - s)) := by
        rw [hrel, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_nonneg t)).trans ?_
        refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg t)
          (intervalIntegrable_duhamel_term hP β hw_meas hu.measurable (t := t) (B := C)
            (fun r hr z ↦ hbase r (hr.trans ht) z) hu.bounds y).norm
          (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) fun s ⟨hs0, hst⟩ ↦ ?_
        have hst_nn : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hst
        have hcoe_sub : ((t - Real.toNNReal s : ℝ≥0) : ℝ) = (t : ℝ) - s := by
          rw [NNReal.coe_sub hst_nn, Real.coe_toNNReal s hs0]
        have hexp_s : Real.exp (-β * s) ≤ Real.exp (|β| * (T : ℝ)) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs β) hs0).trans
            (mul_le_mul_of_nonneg_left (hst.trans (NNReal.coe_le_coe.mpr ht)) (abs_nonneg β)))
        have hi_le : |∫ ω, w (t - Real.toNNReal s) (ω (Real.toNNReal s)) *
            (2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y| ≤
            2 * (Real.exp (L * ((t : ℝ) - s)) * D) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := 2 * (Real.exp (L * ((t : ℝ) - s)) * D))
            (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
          rcases hu.bounds (t - Real.toNNReal s) (ω (Real.toNNReal s)) with ⟨h0, h1⟩
          have h2u : 0 ≤ 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2u]
          have hw_b := hw_le_D (t - Real.toNNReal s) (tsub_le_self.trans ht) (ω (Real.toNNReal s))
          rw [hcoe_sub] at hw_b
          linarith [mul_le_mul hw_b
            (by linarith : 2 - u (t - Real.toNNReal s) (ω (Real.toNNReal s)) ≤ 2) h2u
            (by positivity)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |β| * Real.exp (-β * s) * _
            ≤ |β| * Real.exp (|β| * (T : ℝ)) * (2 * (Real.exp (L * ((t : ℝ) - s)) * D)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_s (abs_nonneg β)) hi_le
                (abs_nonneg _) (by positivity)
          _ = M * D * Real.exp (L * ((t : ℝ) - s)) := by dsimp only [M]; ring
      rw [integral_exp_linear_sub L (t : ℝ) hL_pos.ne'] at hint_le
      have he_sub : Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L) ≤ 1 / L := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hL_pos, mul_sub, ← Real.exp_add, mul_one,
          neg_mul, neg_add_cancel, Real.exp_zero]
        linarith [Real.exp_pos (-(L * (t : ℝ)))]
      have hML : M / L ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]; dsimp only [L]; linarith
      calc Real.exp (-L * (t : ℝ)) * |w t y|
          ≤ Real.exp (-L * (t : ℝ)) * (M * D * ((Real.exp (L * (t : ℝ)) - 1) / L)) :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg _)
        _ = M * D * (Real.exp (-L * (t : ℝ)) * ((Real.exp (L * (t : ℝ)) - 1) / L)) := by ring
        _ ≤ M * D * (1 / L) := mul_le_mul_of_nonneg_left he_sub (by positivity)
        _ = (M / L) * D := by ring
        _ ≤ (2 / 3 : ℝ) * D := mul_le_mul_of_nonneg_right hML hD_nonneg
    have hD0 : D = 0 := by linarith
    have hw0 := hw_le_D T le_rfl x₀; rw [hD0, mul_zero] at hw0
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hw0)).symm

/-- Short-time Lipschitz bound for `fkppFeynmanKacOp`: for a Markov path law family `P` on a Borel
space `S`, `β ≥ 0`, `[0, 1]`-valued Borel measurable `u₀`, and jointly measurable `[0, 1]`-valued
`u₁, u₂` satisfying `|u₁ s y - u₂ s y| ≤ M` on `[0, T] × S`, one has
`|fkppFeynmanKacOp P β u₀ u₁ t x - fkppFeynmanKacOp P β u₀ u₂ t x| ≤ β * t * exp (β * t) * M`
for all `t ≤ T` and `x : S`. -/
theorem abs_fkppFeynmanKacOp_sub_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {β : ℝ} (hβ : 0 ≤ β)
    {u₀ : S → ℝ} (hu₀_meas : Measurable u₀) (hu₀_mem : ∀ y, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {u₁ u₂ : ℝ≥0 → S → ℝ} (hu₁_meas : Measurable (Function.uncurry u₁))
    (hu₂_meas : Measurable (Function.uncurry u₂))
    (hu₁_mem : ∀ s y, 0 ≤ u₁ s y ∧ u₁ s y ≤ 1) (hu₂_mem : ∀ s y, 0 ≤ u₂ s y ∧ u₂ s y ≤ 1)
    {T : ℝ≥0} {M : ℝ} (hdiff : ∀ s, s ≤ T → ∀ y, |u₁ s y - u₂ s y| ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    |fkppFeynmanKacOp P β u₀ u₁ t x - fkppFeynmanKacOp P β u₀ u₂ t x| ≤
      β * (t : ℝ) * Real.exp (β * (t : ℝ)) * M := by
  have := hP.isProbabilityMeasure x
  have hu₀_bdd : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_mem y).1], (hu₀_mem y).2⟩
  rw [fkppFeynmanKacOp_apply, fkppFeynmanKacOp_apply, ← Real.norm_eq_abs,
    ← integral_sub (integrable_fkppPathPayoff hP β hu₀_meas hu₀_bdd hu₁_meas hu₁_mem t x)
      (integrable_fkppPathPayoff hP β hu₀_meas hu₀_bdd hu₂_meas hu₂_mem t x)]
  refine (norm_integral_le_of_norm_le_const (C := β * (t : ℝ) * Real.exp (β * (t : ℝ)) * M)
    (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
  have hA_le (u : ℝ≥0 → S → ℝ) (hu_b : ∀ s y, 0 ≤ u s y ∧ u s y ≤ 1) :
      β * ∫ s in (0 : ℝ)..(t : ℝ), (1 - u (t - Real.toNNReal s) (ω (Real.toNNReal s))) ≤
        β * (t : ℝ) :=
    mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_intervalIntegral_one_sub_fkpp_le hu_b t t ω)) hβ
  have hexp_diff : |Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
        (1 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)))) -
      Real.exp (β * ∫ s in (0 : ℝ)..(t : ℝ),
        (1 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))))| ≤
      Real.exp (β * (t : ℝ)) *
        |β * (∫ s in (0 : ℝ)..(t : ℝ), (1 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)))) -
          β * (∫ s in (0 : ℝ)..(t : ℝ),
            (1 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))))| := by
    simpa [Real.norm_eq_abs] using (convex_Iic (β * (t : ℝ))).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ Real.differentiableAt_exp)
      (fun r hr ↦ by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hr)
      (hA_le u₂ hu₂_mem) (hA_le u₁ hu₁_mem)
  have hA_diff : |β * (∫ s in (0 : ℝ)..(t : ℝ),
        (1 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)))) -
      β * (∫ s in (0 : ℝ)..(t : ℝ),
        (1 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))))| ≤ β * ((t : ℝ) * M) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ, ← intervalIntegral.integral_sub
      (intervalIntegrable_one_sub_fkpp hu₁_meas hu₁_mem t ω 0 (t : ℝ))
      (intervalIntegrable_one_sub_fkpp hu₂_meas hu₂_mem t ω 0 (t : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ (1 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s))) -
        (1 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))))
      (C := M) (a := (0 : ℝ)) (b := (t : ℝ)) fun s _ ↦ by
        have hsub_eq : (1 - u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s))) -
            (1 - u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))) =
            -(u₁ (t - Real.toNNReal s) (ω (Real.toNNReal s)) -
              u₂ (t - Real.toNNReal s) (ω (Real.toNNReal s))) := by ring
        rw [hsub_eq, Real.norm_eq_abs, abs_neg]
        exact hdiff (t - Real.toNNReal s) (tsub_le_self.trans ht) (ω (Real.toNNReal s))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hle; linarith
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  calc |u₀ (ω t)| * _
      ≤ 1 * (Real.exp (β * (t : ℝ)) * (β * ((t : ℝ) * M))) := mul_le_mul (hu₀_bdd (ω t))
          (hexp_diff.trans (mul_le_mul_of_nonneg_left hA_diff (Real.exp_nonneg _)))
          (abs_nonneg _) zero_le_one
    _ = β * (t : ℝ) * Real.exp (β * (t : ℝ)) * M := by ring

end FKPPVariationOfConstantsAndEquivalence

end ProbabilityTheory
