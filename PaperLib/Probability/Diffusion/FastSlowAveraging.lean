/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Diffusion.EllipticMartingaleUniqueness
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import PaperLib.Probability.Diffusion.AveragingConvergence
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.MarkovProcess.PathLawFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Fast–Slow Diffusion Averaging on Reflecting Intervals

This module formalizes the multiscale diffusion averaging framework for a slow `d`-dimensional
diffusion coupled to a fast one-dimensional reflected Brownian motion on `[0, τ]` with diffusivity
`a → +∞` (Pavliotis–Stuart 2008, Ch. 10 & §17.4):

1. **Symmetric interval folding and reflected Brownian motion on `[0, τ]`**:
   `ProbabilityTheory.intervalFold`, `ProbabilityTheory.EvenPeriodicC2Domain`,
   `ProbabilityTheory.IsReflectedIntervalBrownianMotion`, and the constructive under standard Lean
   axioms
   proof `isReflectedIntervalBrownianMotion_intervalFold_brownian` showing that folding `θ₀ + a W_t`
   into `[0, τ]` solves the Neumann martingale problem on `EvenPeriodicC2Domain τ`.
2. **Joint fast–slow diffusion generator, averaging coefficients, and averaged diffusion**:
   `ProbabilityTheory.fastSlowDiffusionGenerator`, `ProbabilityTheory.FastSlowTestDomain`,
   `ProbabilityTheory.IsFastSlowJointMartingaleProblemSolution`,
   `ProbabilityTheory.IsFastSlowDiffusionAveragingCoeffs`, `ProbabilityTheory.averagedDrift`,
   `ProbabilityTheory.averagedCovariance`, and the proof (under standard Lean axioms)
   `isFastSlowDiffusionAveragingCoeffs_isUniformlyEllipticBoundedDiffusion` showing that the uniform
   `[0, τ]`-averaged coefficients preserve uniform ellipticity and boundedness.
3. **Base cases and sharpness (standard Lean axioms)**:
   zero-dimensional weak convergence (`pavliotis_stuart_fast_slow_diffusion_averaging_fin_zero`) and
   a concrete `d = 1` counterexample (`exists_not_averaging_without_fast_diffusion`) showing that
   freezing `a = 0` prevents convergence to the averaged law.
4. **Pavliotis–Stuart averaging theorem and `@[megatheorem_corollary]` consequences**:
   `ProbabilityTheory.pavliotis_stuart_fast_slow_diffusion_averaging` (proved from
   `stroock_varadhan_martingale_problem_uniqueness`) for weak convergence in `C(ℝ≥0, Fin d → ℝ)`
   together with marginal, finite-dimensional, `EuclideanSpace`, and generator corollaries.

## Main declarations

* `ProbabilityTheory.intervalFold`, `ProbabilityTheory.EvenPeriodicC2Domain`,
  `ProbabilityTheory.IsReflectedIntervalBrownianMotion`,
  `ProbabilityTheory.isReflectedIntervalBrownianMotion_intervalFold_brownian`.
* `ProbabilityTheory.fastSlowDiffusionGenerator`, `ProbabilityTheory.FastSlowTestDomain`,
  `ProbabilityTheory.IsFastSlowJointMartingaleProblemSolution`,
  `ProbabilityTheory.IsFastSlowDiffusionAveragingCoeffs`, `ProbabilityTheory.averagedDrift`,
  `ProbabilityTheory.averagedCovariance`,
  `ProbabilityTheory.isFastSlowDiffusionAveragingCoeffs_isUniformlyEllipticBoundedDiffusion`.
* `ProbabilityTheory.pavliotis_stuart_fast_slow_diffusion_averaging_fin_zero`,
  `ProbabilityTheory.exists_not_averaging_without_fast_diffusion`.
* `ProbabilityTheory.pavliotis_stuart_fast_slow_diffusion_averaging`,
  `ProbabilityTheory.tendsto_eval_of_pavliotis_stuart_fast_slow_diffusion_averaging`,
  `ProbabilityTheory.tendsto_evalFinset_of_pavliotis_stuart_fast_slow_diffusion_averaging`,
  `ProbabilityTheory.tendsto_euclidean_of_pavliotis_stuart_fast_slow_diffusion_averaging`,
  `ProbabilityTheory.tendsto_euclidean_of_generator_eq_averaged`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Interval Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Symmetric Interval Folding and Reflected Brownian Motion on `[0, τ]` -/

section ReflectedInterval

/-- Symmetric `2 * τ`-periodic triangle-wave folding map sending `ℝ` onto `[0, τ]` (when `0 < τ`;
defaulting to `0` if `τ ≤ 0`). -/
def intervalFold (τ u : ℝ) : ℝ :=
  if 0 < τ then (2 * τ) * |u / (2 * τ) - (round (u / (2 * τ)) : ℝ)| else 0

/-- Definitional unfolding of `ProbabilityTheory.intervalFold`. -/
theorem intervalFold_def (τ u : ℝ) :
    intervalFold τ u =
      if 0 < τ then (2 * τ) * |u / (2 * τ) - (round (u / (2 * τ)) : ℝ)| else 0 := by rfl

/-- When `0 < τ`, `intervalFold τ u` always belongs to `[0, τ]`. -/
theorem intervalFold_mem_Icc {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    intervalFold τ u ∈ Icc 0 τ := by
  simp only [intervalFold_def, hτ, ↓reduceIte]
  refine ⟨mul_nonneg (by positivity) (abs_nonneg _), ?_⟩
  have hle : |u / (2 * τ) - (round (u / (2 * τ)) : ℝ)| ≤ 1 / 2 := abs_sub_round _
  nlinarith

/-- For `u ∈ [0, τ]` (`0 < τ`), `intervalFold τ u = u`. -/
theorem intervalFold_eq_self {τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Icc 0 τ) :
    intervalFold τ u = u := by
  simp only [intervalFold_def, hτ, ↓reduceIte]
  rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
  · rw [hu_eq]
    have hdiv : τ / (2 * τ) = 1 / 2 := by field_simp [hτ.ne']
    rw [hdiv]
    set k : ℤ := round (1 / 2 : ℝ)
    have hle : |(1 / 2 : ℝ) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hodd : (1 : ℝ) ≤ |(1 - 2 * (k : ℝ))| := by
      have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |1 - 2 * k| := Int.one_le_abs hne
      exact_mod_cast h1
    have hge : 1 / 2 ≤ |(1 / 2 : ℝ) - (k : ℝ)| := by
      have heq : (1 / 2 : ℝ) - (k : ℝ) = (1 - 2 * (k : ℝ)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    rw [le_antisymm hle hge]
    ring
  · have hge0 : 0 ≤ u / (2 * τ) + 1 / 2 := by
      have : 0 ≤ u / (2 * τ) := div_nonneg hu.1 (by positivity)
      linarith
    have hlt1 : u / (2 * τ) + 1 / 2 < 1 := by
      have : u / (2 * τ) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        linarith
      linarith
    have hfloor : Int.floor (u / (2 * τ) + 1 / 2) = 0 := Int.floor_eq_zero_iff.mpr ⟨hge0, hlt1⟩
    have hround : round (u / (2 * τ)) = 0 := by
      rw [round_eq, hfloor]
    rw [hround, Int.cast_zero, sub_zero, abs_of_nonneg (div_nonneg hu.1 (by positivity))]
    field_simp [hτ.ne']

private lemma abs_sub_round_le_abs_sub_int (x : ℝ) (n : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (n : ℝ)| := by
  have hr := abs_sub_round x
  by_cases h : n = round x
  · subst h; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (n : ℝ)| := by
      have hne : round x - n ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      exact_mod_cast Int.one_le_abs hne
    have htri : |(round x : ℝ) - (n : ℝ)| ≤ |(round x : ℝ) - x| + |x - (n : ℝ)| :=
      abs_sub_le _ x _
    rw [abs_sub_comm (round x : ℝ) x] at htri
    linarith

/-- Global `1`-Lipschitz property of `intervalFold τ` for any `τ : ℝ`. -/
theorem abs_intervalFold_sub_le (τ u v : ℝ) :
    |intervalFold τ u - intervalFold τ v| ≤ |u - v| := by
  by_cases hτ : 0 < τ
  · simp only [intervalFold_def, hτ, ↓reduceIte]
    set x : ℝ := u / (2 * τ)
    set y : ℝ := v / (2 * τ)
    have hxy1 : |x - (round x : ℝ)| - |y - (round y : ℝ)| ≤ |x - y| := by
      have h1 : |x - (round x : ℝ)| ≤ |x - (round y : ℝ)| := abs_sub_round_le_abs_sub_int x _
      have h2 : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := abs_sub_le x y _
      linarith
    have hxy2 : |y - (round y : ℝ)| - |x - (round x : ℝ)| ≤ |x - y| := by
      have h1 : |y - (round y : ℝ)| ≤ |y - (round x : ℝ)| := abs_sub_round_le_abs_sub_int y _
      have h2 : |y - (round x : ℝ)| ≤ |y - x| + |x - (round x : ℝ)| := abs_sub_le y x _
      rw [abs_sub_comm y x] at h2
      linarith
    have habs : abs (|x - (round x : ℝ)| - |y - (round y : ℝ)|) ≤ |x - y| :=
      abs_le.mpr ⟨by linarith [hxy2], hxy1⟩
    have h2τ : 0 < 2 * τ := mul_pos two_pos hτ
    calc
      abs (2 * τ * |x - (round x : ℝ)| - 2 * τ * |y - (round y : ℝ)|)
          = (2 * τ) * abs (|x - (round x : ℝ)| - |y - (round y : ℝ)|) := by
            rw [← mul_sub, abs_mul, abs_of_pos h2τ]
      _ ≤ (2 * τ) * |x - y| := mul_le_mul_of_nonneg_left habs h2τ.le
      _ = |u - v| := by
            dsimp [x, y]
            rw [← sub_div, abs_div, abs_of_pos h2τ]
            field_simp [hτ.ne']
  · simp [intervalFold_def, hτ]

/-- Continuity of `intervalFold τ` for every `τ : ℝ`. -/
@[fun_prop]
theorem continuous_intervalFold (τ : ℝ) : Continuous (intervalFold τ) :=
  Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε, hε, fun v hv ↦ (abs_intervalFold_sub_le τ v u).trans_lt hv⟩

/-- Borel measurability of `intervalFold τ` for every `τ : ℝ`. -/
@[fun_prop]
theorem measurable_intervalFold (τ : ℝ) : Measurable (intervalFold τ) :=
  (continuous_intervalFold τ).measurable

/-- Even, `2 * τ`-periodic `C^2` test functions on `ℝ`, forming a natural homogeneous Neumann
core on `[0, τ]`. -/
def EvenPeriodicC2Domain (τ : ℝ) : Set (ℝ → ℝ) :=
  {φ | ContDiff ℝ 2 φ ∧ (∀ x, φ (-x) = φ x) ∧ (∀ x, φ (x + 2 * τ) = φ x)}

/-- Definitional unfolding of `ProbabilityTheory.EvenPeriodicC2Domain`. -/
theorem evenPeriodicC2Domain_def (τ : ℝ) :
    EvenPeriodicC2Domain τ =
      {φ | ContDiff ℝ 2 φ ∧ (∀ x, φ (-x) = φ x) ∧ (∀ x, φ (x + 2 * τ) = φ x)} := by rfl

/-- Membership characterization for `ProbabilityTheory.EvenPeriodicC2Domain`. -/
@[simp, grind =]
theorem mem_evenPeriodicC2Domain_iff {τ : ℝ} {φ : ℝ → ℝ} :
    φ ∈ EvenPeriodicC2Domain τ ↔
      ContDiff ℝ 2 φ ∧ (∀ x, φ (-x) = φ x) ∧ (∀ x, φ (x + 2 * τ) = φ x) := Iff.rfl

private lemma periodic_add_zsmul {T : ℝ} {φ : ℝ → ℝ}
    (hper : ∀ x, φ (x + T) = φ x) (k : ℤ) (x : ℝ) :
    φ (x + (k : ℝ) * T) = φ x := by
  have hsub (y : ℝ) : φ (y - T) = φ y := by simpa [sub_add_cancel] using (hper (y - T)).symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
    rw [show x + ((n : ℝ) + 1) * T = (x + (n : ℝ) * T) + T by ring, hper, ih]
  | pred n ih =>
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one] at ih ⊢
    rw [show x + (-((n : ℝ)) - 1) * T = (x + (-(n : ℝ)) * T) - T by ring, hsub, ih]

/-- Every constant function belongs to `EvenPeriodicC2Domain τ`. -/
theorem const_mem_evenPeriodicC2Domain (τ c : ℝ) :
    (fun _ : ℝ ↦ c) ∈ EvenPeriodicC2Domain τ :=
  ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every Fourier cosine mode `x ↦ Real.cos (k * π * x / τ)` belongs to `EvenPeriodicC2Domain τ`
for `τ ≠ 0` and `k : ℕ`. -/
theorem cos_mode_mem_evenPeriodicC2Domain {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ) :
    (fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * x / τ)) ∈ EvenPeriodicC2Domain τ := by
  refine ⟨Real.contDiff_cos.comp (by fun_prop), fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [show (k : ℝ) * Real.pi * (-x) / τ = -((k : ℝ) * Real.pi * x / τ) by ring, Real.cos_neg]
  · dsimp only
    have harg : (k : ℝ) * Real.pi * (x + 2 * τ) / τ =
        (k : ℝ) * Real.pi * x / τ + (k : ℝ) * (2 * Real.pi) := by field_simp [hτ]
    rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Homogeneous Neumann condition at `0`: every `φ ∈ EvenPeriodicC2Domain τ` satisfies
`deriv φ 0 = 0`. -/
theorem EvenPeriodicC2Domain.deriv_zero_eq_zero {τ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ EvenPeriodicC2Domain τ) : deriv φ 0 = 0 := by
  have hd : DifferentiableAt ℝ φ 0 := (hφ.1.differentiable two_ne_zero) 0
  have h1 : HasDerivAt (fun x ↦ φ (-x)) (-deriv φ 0) 0 := by
    have hd0 : DifferentiableAt ℝ φ (-0) := by simpa [neg_zero] using hd
    have hcomp := hd0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg 0)
    change HasDerivAt (fun x ↦ φ (-x)) (deriv φ (-0) * -1) 0 at hcomp
    simpa [neg_zero] using hcomp
  have heq : (fun x ↦ φ (-x)) = φ := funext hφ.2.1
  rw [heq] at h1
  have h2 : deriv φ 0 = -deriv φ 0 := h1.unique hd.hasDerivAt |>.symm
  linarith

/-- Homogeneous Neumann condition at `τ`: every `φ ∈ EvenPeriodicC2Domain τ` satisfies
`deriv φ τ = 0`. -/
theorem EvenPeriodicC2Domain.deriv_tau_eq_zero {τ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ EvenPeriodicC2Domain τ) : deriv φ τ = 0 := by
  have hd : DifferentiableAt ℝ φ τ := (hφ.1.differentiable two_ne_zero) τ
  have hsym (x : ℝ) : φ (2 * τ - x) = φ x := by
    calc
      φ (2 * τ - x) = φ ((-x) + 2 * τ) := by ring_nf
      _ = φ (-x) := hφ.2.2 _
      _ = φ x := hφ.2.1 _
  have h1 : HasDerivAt (fun x ↦ φ (2 * τ - x)) (-deriv φ τ) τ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 2 * τ - x) (-1) τ := by
      have h0 := (hasDerivAt_const τ (2 * τ)).sub (hasDerivAt_id τ)
      change HasDerivAt (fun x : ℝ ↦ 2 * τ - x) (0 - 1) τ at h0
      simpa using h0
    have hd2 : DifferentiableAt ℝ φ (2 * τ - τ) := by
      simpa [show 2 * τ - τ = τ by ring] using hd
    have hcomp := hd2.hasDerivAt.comp τ hsub
    change HasDerivAt (fun x ↦ φ (2 * τ - x)) (deriv φ (2 * τ - τ) * -1) τ at hcomp
    simpa [show 2 * τ - τ = τ by ring] using hcomp
  have heq : (fun x ↦ φ (2 * τ - x)) = φ := funext hsym
  rw [heq] at h1
  have h2 : deriv φ τ = -deriv φ τ := h1.unique hd.hasDerivAt |>.symm
  linarith

/-- Invariance of `φ ∈ EvenPeriodicC2Domain τ` under `intervalFold τ` (`0 < τ`). -/
theorem EvenPeriodicC2Domain.comp_intervalFold {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ}
    (hφ : φ ∈ EvenPeriodicC2Domain τ) (u : ℝ) :
    φ (intervalFold τ u) = φ u := by
  simp only [intervalFold_def, hτ, ↓reduceIte]
  set k : ℤ := round (u / (2 * τ))
  have hr : 2 * τ * |u / (2 * τ) - (k : ℝ)| = |u - (k : ℝ) * (2 * τ)| := by
    have hdiv : u / (2 * τ) - (k : ℝ) = (u - (k : ℝ) * (2 * τ)) / (2 * τ) := by
      field_simp [hτ.ne']
    rw [hdiv, abs_div, abs_of_pos (mul_pos two_pos hτ)]
    field_simp [hτ.ne']
  rw [hr]
  have habs_inv : ∀ y, φ |y| = φ y := fun y ↦ by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg hy, hφ.2.1]
  rw [habs_inv]
  simpa [sub_eq_add_neg, neg_mul] using periodic_add_zsmul hφ.2.2 (-k) u

/-- Invariance of `deriv (deriv φ)` under `intervalFold τ` for `φ ∈ EvenPeriodicC2Domain τ`
(`0 < τ`). -/
theorem EvenPeriodicC2Domain.secondDeriv_comp_intervalFold {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ}
    (hφ : φ ∈ EvenPeriodicC2Domain τ) (u : ℝ) :
    deriv (deriv φ) (intervalFold τ u) = deriv (deriv φ) u := by
  have hd1 : Differentiable ℝ φ := hφ.1.differentiable two_ne_zero
  have hcd1 : ContDiff ℝ 1 (deriv φ) := by
    have heq : deriv φ = fun y ↦ fderiv ℝ φ y 1 := funext fun y ↦ by
      rw [(hd1 y).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [heq]
    exact (hφ.1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd2 : Differentiable ℝ (deriv φ) := hcd1.differentiable one_ne_zero
  have heven1 : ∀ x, deriv φ (-x) = -deriv φ x := fun x ↦ by
    have hcomp := (hd1 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    change HasDerivAt (fun y ↦ φ (-y)) (deriv φ (-x) * -1) x at hcomp
    have heq : (fun y ↦ φ (-y)) = φ := funext hφ.2.1
    rw [heq] at hcomp
    have := (hcomp.unique (hd1 x).hasDerivAt).symm
    linarith
  have hper1 : ∀ x, deriv φ (x + 2 * τ) = deriv φ x := fun x ↦ by
    have hcomp := (hd1 (x + 2 * τ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2 * τ))
    change HasDerivAt (fun y ↦ φ (y + 2 * τ)) (deriv φ (x + 2 * τ) * 1) x at hcomp
    have heq : (fun y ↦ φ (y + 2 * τ)) = φ := funext hφ.2.2
    rw [heq] at hcomp
    simpa using hcomp.unique (hd1 x).hasDerivAt
  have heven2 : ∀ x, deriv (deriv φ) (-x) = deriv (deriv φ) x := fun x ↦ by
    have hcomp := (hd2 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    change HasDerivAt (fun y ↦ deriv φ (-y)) (deriv (deriv φ) (-x) * -1) x at hcomp
    have heq : (fun y ↦ deriv φ (-y)) = fun y ↦ -deriv φ y := funext heven1
    rw [heq] at hcomp
    have hneg := (hd2 x).hasDerivAt.neg
    have := hcomp.unique hneg
    linarith
  have hper2 : ∀ x, deriv (deriv φ) (x + 2 * τ) = deriv (deriv φ) x := fun x ↦ by
    have hcomp := (hd2 (x + 2 * τ)).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2 * τ))
    change HasDerivAt (fun y ↦ deriv φ (y + 2 * τ)) (deriv (deriv φ) (x + 2 * τ) * 1) x at hcomp
    have heq : (fun y ↦ deriv φ (y + 2 * τ)) = deriv φ := funext hper1
    rw [heq] at hcomp
    simpa using hcomp.unique (hd2 x).hasDerivAt
  simp only [intervalFold_def, hτ, ↓reduceIte]
  set k : ℤ := round (u / (2 * τ))
  have hr : 2 * τ * |u / (2 * τ) - (k : ℝ)| = |u - (k : ℝ) * (2 * τ)| := by
    have hdiv : u / (2 * τ) - (k : ℝ) = (u - (k : ℝ) * (2 * τ)) / (2 * τ) := by
      field_simp [hτ.ne']
    rw [hdiv, abs_div, abs_of_pos (mul_pos two_pos hτ)]
    field_simp [hτ.ne']
  rw [hr]
  have habs_inv : ∀ y, deriv (deriv φ) |y| = deriv (deriv φ) y := fun y ↦ by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg hy, heven2]
  rw [habs_inv]
  simpa [sub_eq_add_neg, neg_mul] using periodic_add_zsmul hper2 (-k) u

/-- Every `φ ∈ EvenPeriodicC2Domain τ` (`0 < τ`) belongs to `IsContDiffTwoBounded`. -/
theorem EvenPeriodicC2Domain.isContDiffTwoBounded {τ : ℝ} (hτ : 0 < τ) {φ : ℝ → ℝ}
    (hφ : φ ∈ EvenPeriodicC2Domain τ) :
    IsContDiffTwoBounded φ := by
  have hd1 : Differentiable ℝ φ := hφ.1.differentiable two_ne_zero
  have hcd1 : ContDiff ℝ 1 (deriv φ) := by
    have heq : deriv φ = fun y ↦ fderiv ℝ φ y 1 := funext fun y ↦ by
      rw [(hd1 y).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [heq]
    exact (hφ.1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcd2 : Continuous (deriv (deriv φ)) := by
    have hd2 : Differentiable ℝ (deriv φ) := hcd1.differentiable one_ne_zero
    have heq : deriv (deriv φ) = fun y ↦ fderiv ℝ (deriv φ) y 1 := funext fun y ↦ by
      rw [(hd2 y).hasDerivAt.hasFDerivAt.fderiv]; simp
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp (hcd1.continuous_fderiv one_ne_zero)
  have hbdd_on (g : ℝ → ℝ) (hg : Continuous g) :
      ∃ M : ℝ, ∀ x ∈ Icc 0 τ, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg.abs.continuousOn
    exact ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩
  obtain ⟨M₀, hM₀⟩ := hbdd_on φ hφ.1.continuous
  obtain ⟨M₁, hM₁⟩ := hbdd_on (deriv φ) hcd1.continuous
  obtain ⟨M₂, hM₂⟩ := hbdd_on (deriv (deriv φ)) hcd2
  have hfold_deriv (x : ℝ) : |deriv φ x| = |deriv φ (intervalFold τ x)| := by
    have heven1 : ∀ y, deriv φ (-y) = -deriv φ y := fun y ↦ by
      have hcomp := (hd1 (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
      change HasDerivAt (fun z ↦ φ (-z)) (deriv φ (-y) * -1) y at hcomp
      have heq : (fun z ↦ φ (-z)) = φ := funext hφ.2.1
      rw [heq] at hcomp
      have := (hcomp.unique (hd1 y).hasDerivAt).symm
      linarith
    have hper1 : ∀ y, deriv φ (y + 2 * τ) = deriv φ y := fun y ↦ by
      have hcomp := (hd1 (y + 2 * τ)).hasDerivAt.comp y ((hasDerivAt_id y).add_const (2 * τ))
      change HasDerivAt (fun z ↦ φ (z + 2 * τ)) (deriv φ (y + 2 * τ) * 1) y at hcomp
      have heq : (fun z ↦ φ (z + 2 * τ)) = φ := funext hφ.2.2
      rw [heq] at hcomp
      simpa using hcomp.unique (hd1 y).hasDerivAt
    simp only [intervalFold_def, hτ, ↓reduceIte]
    set k : ℤ := round (x / (2 * τ))
    have hr : 2 * τ * |x / (2 * τ) - (k : ℝ)| = |x - (k : ℝ) * (2 * τ)| := by
      have hdiv : x / (2 * τ) - (k : ℝ) = (x - (k : ℝ) * (2 * τ)) / (2 * τ) := by
        field_simp [hτ.ne']
      rw [hdiv, abs_div, abs_of_pos (mul_pos two_pos hτ)]
      field_simp [hτ.ne']
    rw [hr]
    rcases le_or_gt 0 (x - (k : ℝ) * (2 * τ)) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]
      simpa [sub_eq_add_neg, neg_mul] using congrArg abs (periodic_add_zsmul hper1 (-k) x).symm
    · rw [abs_of_neg hneg, heven1, abs_neg]
      simpa [sub_eq_add_neg, neg_mul] using congrArg abs (periodic_add_zsmul hper1 (-k) x).symm
  refine isContDiffTwoBounded_iff.mpr ⟨hφ.1, ⟨M₀, fun x ↦ ?_⟩, ⟨M₁, fun x ↦ ?_⟩, ⟨M₂, fun x ↦ ?_⟩⟩
  · rw [← EvenPeriodicC2Domain.comp_intervalFold hτ hφ x]
    exact hM₀ _ (intervalFold_mem_Icc hτ x)
  · rw [hfold_deriv x]
    exact hM₁ _ (intervalFold_mem_Icc hτ x)
  · rw [← EvenPeriodicC2Domain.secondDeriv_comp_intervalFold hτ hφ x]
    exact hM₂ _ (intervalFold_mem_Icc hτ x)

/-- **Standard reflected Brownian motion on the interval `[0, τ]` with diffusivity `a`**:
`P` is a probability measure, `θ` is `ℱ`-adapted, a.s. continuous, takes values in `Icc 0 τ`
a.s. for all times, and solves the Stroock–Varadhan martingale problem for `(a^2 / 2) ∂_θ^2` over
the homogeneous Neumann core `EvenPeriodicC2Domain τ`. -/
def IsReflectedIntervalBrownianMotion (τ a : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (θ : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    Adapted ℱ θ ∧
    (∀ᵐ om ∂P, Continuous (fun t ↦ θ t om)) ∧
    (∀ᵐ om ∂P, ∀ t : ℝ≥0, θ t om ∈ Icc 0 τ) ∧
    IsMartingaleProblemSolution (diffusionGenerator 0 (fun _ ↦ a ^ 2))
      (EvenPeriodicC2Domain τ) ℱ θ P

/-- Logical characterization of `ProbabilityTheory.IsReflectedIntervalBrownianMotion`. -/
@[simp, grind =]
theorem isReflectedIntervalBrownianMotion_iff (τ a : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (θ : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsReflectedIntervalBrownianMotion τ a ℱ θ P ↔
      IsProbabilityMeasure P ∧
        Adapted ℱ θ ∧
        (∀ᵐ om ∂P, Continuous (fun t ↦ θ t om)) ∧
        (∀ᵐ om ∂P, ∀ t : ℝ≥0, θ t om ∈ Icc 0 τ) ∧
        IsMartingaleProblemSolution (diffusionGenerator 0 (fun _ ↦ a ^ 2))
          (EvenPeriodicC2Domain τ) ℱ θ P := Iff.rfl

/-- **Constructive realization of `IsReflectedIntervalBrownianMotion` (standard Lean axioms)**:
for any continuous filtered pre-Brownian motion `W`, `0 < τ`, initial point `θ₀ : ℝ`, and
amplitude `a : ℝ`, the folded Brownian process `θ t om = intervalFold τ (θ₀ + a * W t om)` is a
reflected Brownian motion on `[0, τ]` with diffusivity `a`. -/
theorem isReflectedIntervalBrownianMotion_intervalFold_brownian
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ om, Continuous (fun t ↦ W t om))
    {τ : ℝ} (hτ : 0 < τ) (θ₀ a : ℝ) :
    IsReflectedIntervalBrownianMotion τ a ℱ
      (fun t om ↦ intervalFold τ (θ₀ + a * W t om)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun t om ↦ θ₀ + a * W t om
  let θ : ℝ≥0 → Ω → ℝ := fun t om ↦ intervalFold τ (Y t om)
  have hprog : IsStronglyProgressive ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hW_cont
  have haff := isMartingaleProblemSolution_affine_preBrownian hW hprog θ₀ 0 a
  have hY_eq : (fun (t : ℝ≥0) om ↦ θ₀ + 0 * (t : ℝ) + a * W t om) = Y := by
    ext t om; simp [Y]
  rw [hY_eq] at haff
  have had_θ : Adapted ℱ θ := fun t ↦
    (measurable_intervalFold τ).comp (measurable_const.add ((hW.adapted t).const_mul a))
  refine ⟨inferInstance, had_θ,
    ae_of_all _ fun om ↦ (continuous_intervalFold τ).comp
      (continuous_const.add (continuous_const.mul (hW_cont om))),
    ae_of_all _ fun om t ↦ intervalFold_mem_Icc hτ _, ?_⟩
  intro φ hφ
  have hsol := haff (EvenPeriodicC2Domain.isContDiffTwoBounded hτ hφ)
  have hL_eq : ∀ u : ℝ,
      diffusionGenerator 0 (fun _ ↦ a ^ 2) φ (intervalFold τ u) =
        itoGenerator (fun _ ↦ 0) (fun _ ↦ a) φ u := fun u ↦ by
    simp only [diffusionGenerator_apply, itoGenerator_apply, Pi.zero_apply, zero_mul, zero_add]
    rw [EvenPeriodicC2Domain.secondDeriv_comp_intervalFold hτ hφ u]
  have hdyn_eq : dynkinProcess (diffusionGenerator 0 (fun _ ↦ a ^ 2)) θ φ =
      dynkinProcess (itoGenerator (fun _ ↦ 0) (fun _ ↦ a)) Y φ := by
    ext t om
    simp only [dynkinProcess_apply, θ, EvenPeriodicC2Domain.comp_intervalFold hτ hφ, hL_eq]
  refine ⟨fun t ↦ ?_, ?_⟩
  · filter_upwards [hsol.1 t] with om hom
    simpa only [θ, hL_eq] using hom
  · rw [hdyn_eq]
    exact hsol.2

end ReflectedInterval

/-! ### 2. Fast–Slow Diffusion Averaging Generator, Coefficients, and Elliptic Preservation -/

section AveragingCoeffs

/-- Joint fast–slow second-order diffusion generator
`(L_a F)(u, y) = (1 / 2) a^2 ∂_u^2 F(u, y) + ∑_i b_i(u, y) ∂_{y_i} F +`
`(1 / 2) ∑_{ij} A_{ij}(u, y) ∂_{y_i} ∂_{y_j} F` with uncorrelated fast and slow noise. -/
def fastSlowDiffusionGenerator {d : ℕ} (a : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (F : ℝ × (Fin d → ℝ) → ℝ) (p : ℝ × (Fin d → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * a ^ 2 * deriv (deriv (fun u ↦ F (u, p.2))) p.1 +
    multivariateDiffusionGenerator (b p.1) (A p.1) (fun y ↦ F (p.1, y)) p.2

/-- Product Neumann-smooth test-function class `(φ, f) ↦ φ(u) * f(y)` on `ℝ × (Fin d → ℝ)` for
`φ ∈ EvenPeriodicC2Domain τ` and `f ∈ CompactSupportC2Domain (Fin d → ℝ)`. -/
def FastSlowTestDomain (τ : ℝ) (d : ℕ) : Set (ℝ × (Fin d → ℝ) → ℝ) :=
  {F | ∃ φ ∈ EvenPeriodicC2Domain τ, ∃ f ∈ CompactSupportC2Domain (Fin d → ℝ),
    F = fun p ↦ φ p.1 * f p.2}

/-- Membership characterization for `ProbabilityTheory.FastSlowTestDomain`. -/
@[simp, grind =]
theorem mem_fastSlowTestDomain_iff {τ : ℝ} {d : ℕ} {F : ℝ × (Fin d → ℝ) → ℝ} :
    F ∈ FastSlowTestDomain τ d ↔
      ∃ φ ∈ EvenPeriodicC2Domain τ, ∃ f ∈ CompactSupportC2Domain (Fin d → ℝ),
        F = fun p ↦ φ p.1 * f p.2 := Iff.rfl

/-- Action of `fastSlowDiffusionGenerator` on a product observable `p ↦ φ p.1 * f p.2`. -/
theorem fastSlowDiffusionGenerator_prod {d : ℕ} (a : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (u : ℝ) (y : Fin d → ℝ) :
    fastSlowDiffusionGenerator a b A (fun p ↦ φ p.1 * f p.2) (u, y) =
      (1 / 2 : ℝ) * a ^ 2 * deriv (deriv φ) u * f y +
        φ u * multivariateDiffusionGenerator (b u) (A u) f y := by
  rw [fastSlowDiffusionGenerator]
  dsimp only
  have hd1 : deriv (fun w ↦ φ w * f y) = fun v ↦ deriv φ v * f y :=
    funext fun v ↦ deriv_mul_const_field (f y)
  have hd2 : deriv (deriv (fun w ↦ φ w * f y)) u = deriv (deriv φ) u * f y := by
    rw [hd1, deriv_mul_const_field (f y)]
  have hcp1 (j : Fin d) : coordPartial j (fun z ↦ φ u * f z) = fun z ↦ φ u * coordPartial j f z :=
    funext fun z ↦ by rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update,
      deriv_const_mul_field]
  have hcp2' (i j : Fin d) :
      coordPartial i (fun z ↦ φ u * coordPartial j f z) y =
        φ u * coordPartial i (coordPartial j f) y := by
    rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, deriv_const_mul_field]
  rw [hd2, multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  simp_rw [hcp1]
  have hterm1 :
      ∑ i : Fin d, b u y i * (φ u * coordPartial i f y) =
        φ u * ∑ i : Fin d, b u y i * coordPartial i f y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm2 :
      ∑ i : Fin d, ∑ j : Fin d,
          A u y i j * coordPartial i (fun z ↦ φ u * coordPartial j f z) y =
        φ u * ∑ i : Fin d, ∑ j : Fin d, A u y i j * coordPartial i (coordPartial j f) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcp2']
    ring
  rw [hterm1, hterm2]
  ring

/-- Joint martingale problem predicate for a fast–slow process `(θ, Y)` solving the Stroock–Varadhan
martingale problem for `fastSlowDiffusionGenerator a b A` over `FastSlowTestDomain τ d`. -/
def IsFastSlowJointMartingaleProblemSolution {d : ℕ} (τ a : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (θ : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → (Fin d → ℝ)) (P : Measure Ω) : Prop :=
  IsMartingaleProblemSolution (fastSlowDiffusionGenerator a b A)
    (FastSlowTestDomain τ d) ℱ (fun t om ↦ (θ t om, Y t om)) P

/-- Logical characterization of `IsFastSlowJointMartingaleProblemSolution`. -/
@[simp, grind =]
theorem isFastSlowJointMartingaleProblemSolution_iff {d : ℕ} (τ a : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (θ : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → (Fin d → ℝ)) (P : Measure Ω) :
    IsFastSlowJointMartingaleProblemSolution τ a b A ℱ θ Y P ↔
      IsMartingaleProblemSolution (fastSlowDiffusionGenerator a b A)
        (FastSlowTestDomain τ d) ℱ (fun t om ↦ (θ t om, Y t om)) P := Iff.rfl

/-- Regularity, uniform `C^2_b` spatial bounds, symmetry, and uniform ellipticity conditions on
the fast–slow diffusion coefficients `(b, A)` over `[0, τ] × ℝ^d` for Pavliotis–Stuart averaging. -/
def IsFastSlowDiffusionAveragingCoeffs {d : ℕ} (τ : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < τ ∧
    (∀ i, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i) (Icc 0 τ ×ˢ Set.univ)) ∧
    (∀ i j, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j) (Icc 0 τ ×ˢ Set.univ)) ∧
    (∀ u ∈ Icc 0 τ, ∀ i, ContDiff ℝ 2 (fun y ↦ b u y i)) ∧
    (∀ u ∈ Icc 0 τ, ∀ i j, ContDiff ℝ 2 (fun y ↦ A u y i j)) ∧
    (∃ C_b : ℝ, ∀ u ∈ Icc 0 τ, ∀ y i,
      |b u y i| ≤ C_b ∧ ‖fderiv ℝ (fun z ↦ b u z i) y‖ ≤ C_b ∧
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ b u z i)) y‖ ≤ C_b) ∧
    (∃ C_A : ℝ, ∀ u ∈ Icc 0 τ, ∀ y i j,
      |A u y i j| ≤ C_A ∧ ‖fderiv ℝ (fun z ↦ A u z i j) y‖ ≤ C_A ∧
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ A u z i j)) y‖ ≤ C_A) ∧
    (∀ u ∈ Icc 0 τ, ∀ y, (A u y).IsSymm) ∧
    ∃ lam : ℝ, 0 < lam ∧
      ∀ u ∈ Icc 0 τ, ∀ y (ξ : Fin d → ℝ),
        lam * ∑ i : Fin d, (ξ i) ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, A u y i j * ξ i * ξ j

/-- Equivalence unfolding `ProbabilityTheory.IsFastSlowDiffusionAveragingCoeffs`. -/
theorem isFastSlowDiffusionAveragingCoeffs_iff {d : ℕ} (τ : ℝ)
    (b : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsFastSlowDiffusionAveragingCoeffs τ b A ↔
      0 < τ ∧
        (∀ i, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i) (Icc 0 τ ×ˢ Set.univ)) ∧
        (∀ i j, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j) (Icc 0 τ ×ˢ Set.univ)) ∧
        (∀ u ∈ Icc 0 τ, ∀ i, ContDiff ℝ 2 (fun y ↦ b u y i)) ∧
        (∀ u ∈ Icc 0 τ, ∀ i j, ContDiff ℝ 2 (fun y ↦ A u y i j)) ∧
        (∃ C_b : ℝ, ∀ u ∈ Icc 0 τ, ∀ y i,
          |b u y i| ≤ C_b ∧ ‖fderiv ℝ (fun z ↦ b u z i) y‖ ≤ C_b ∧
            ‖fderiv ℝ (fderiv ℝ (fun z ↦ b u z i)) y‖ ≤ C_b) ∧
        (∃ C_A : ℝ, ∀ u ∈ Icc 0 τ, ∀ y i j,
          |A u y i j| ≤ C_A ∧ ‖fderiv ℝ (fun z ↦ A u z i j) y‖ ≤ C_A ∧
            ‖fderiv ℝ (fderiv ℝ (fun z ↦ A u z i j)) y‖ ≤ C_A) ∧
        (∀ u ∈ Icc 0 τ, ∀ y, (A u y).IsSymm) ∧
        ∃ lam : ℝ, 0 < lam ∧
          ∀ u ∈ Icc 0 τ, ∀ y (ξ : Fin d → ℝ),
            lam * ∑ i : Fin d, (ξ i) ^ 2 ≤
              ∑ i : Fin d, ∑ j : Fin d, A u y i j * ξ i * ξ j :=
  Iff.rfl

/-- Uniform `[0, τ]`-averaged slow drift `b̄(y)_i = τ⁻¹ ∫_0^τ b(θ, y)_i dθ`. -/
def averagedDrift {d : ℕ} (τ : ℝ) (b : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  τ⁻¹ * ∫ u in (0 : ℝ)..τ, b u y i

/-- Definitional unfolding of `ProbabilityTheory.averagedDrift`. -/
theorem averagedDrift_def {d : ℕ} (τ : ℝ) (b : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (y : Fin d → ℝ) (i : Fin d) :
    averagedDrift τ b y i = τ⁻¹ * ∫ u in (0 : ℝ)..τ, b u y i := by rfl

/-- Uniform `[0, τ]`-averaged slow covariance `Ā(y)_{ij} = τ⁻¹ ∫_0^τ A(θ, y)_{ij} dθ`. -/
def averagedCovariance {d : ℕ} (τ : ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j

/-- Definitional unfolding of `ProbabilityTheory.averagedCovariance`. -/
theorem averagedCovariance_def {d : ℕ} (τ : ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) :
    averagedCovariance τ A y = Matrix.of fun i j ↦ τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.averagedCovariance`. -/
@[simp, grind =]
theorem averagedCovariance_apply {d : ℕ} (τ : ℝ) (A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) (i j : Fin d) :
    averagedCovariance τ A y i j = τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j := by rfl

private lemma continuous_parametric_intervalIntegral {E : Type*} [PseudoMetricSpace E]
    [ProperSpace E] {τ : ℝ} (hτ : 0 < τ) {F : ℝ × E → ℝ}
    (hF : ContinuousOn F (Icc 0 τ ×ˢ Set.univ)) :
    Continuous (fun y : E ↦ τ⁻¹ * ∫ u in (0 : ℝ)..τ, F (u, y)) := by
  refine continuous_const.mul (Metric.continuous_iff.mpr fun y₀ ε hε ↦ ?_)
  have hcomp : IsCompact (Icc (0 : ℝ) τ ×ˢ Metric.closedBall y₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall y₀ 1)
  have huc : UniformContinuousOn F (Icc (0 : ℝ) τ ×ˢ Metric.closedBall y₀ 1) :=
    hcomp.uniformContinuousOn_of_continuous (hF.mono (Set.prod_mono_right (Set.subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * τ)) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun y hy ↦ ?_⟩
  have hy_ball : y ∈ Metric.closedBall y₀ 1 :=
    (Metric.mem_closedBall).mpr (hy.trans_le (min_le_right _ _)).le
  have hy₀_ball : y₀ ∈ Metric.closedBall y₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hint_y : IntervalIntegrable (fun u ↦ F (u, y)) volume 0 τ :=
    (hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu ↦ ⟨hu, trivial⟩).intervalIntegrable_of_Icc hτ.le
  have hint_y₀ : IntervalIntegrable (fun u ↦ F (u, y₀)) volume 0 τ :=
    (hF.comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu ↦ ⟨hu, trivial⟩).intervalIntegrable_of_Icc hτ.le
  have hbound : ∀ u ∈ Ioc 0 τ, ‖F (u, y) - F (u, y₀)‖ ≤ ε / (2 * τ) := fun u hu ↦ by
    have hdist : dist (u, y) (u, y₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hy.trans_le (min_le_left _ _)
    exact (hδ (u, y) ⟨Ioc_subset_Icc_self hu, hy_ball⟩
      (u, y₀) ⟨Ioc_subset_Icc_self hu, hy₀_ball⟩ hdist).le
  have hsub := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
    (f := fun u ↦ F (u, y) - F (u, y₀))
    fun u hu ↦ hbound u (uIoc_of_le hτ.le ▸ hu)
  rw [intervalIntegral.integral_sub hint_y hint_y₀, sub_zero, abs_of_pos hτ] at hsub
  have heps : ε / (2 * τ) * τ = ε / 2 := by field_simp [hτ.ne']
  rw [heps] at hsub
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  exact hsub.trans_lt (by linarith)

/-- **Uniform ellipticity and boundedness preservation under averaging (standard Lean axioms)**:
if `(b, A)` satisfies `IsFastSlowDiffusionAveragingCoeffs τ b A`, then the averaged coefficient pair
`(averagedDrift τ b, averagedCovariance τ A)` satisfies `IsUniformlyEllipticBoundedDiffusion`. -/
theorem isFastSlowDiffusionAveragingCoeffs_isUniformlyEllipticBoundedDiffusion {d : ℕ} {τ : ℝ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ} {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A) :
    IsUniformlyEllipticBoundedDiffusion (averagedDrift τ b) (averagedCovariance τ A) := by
  rcases hcoeff with ⟨hτ, hb_cont, hA_cont, _, _, ⟨C_b, hCb⟩, ⟨C_A, hCA⟩, hsym, lam, hlam, hell⟩
  have hb_meas : Measurable (averagedDrift τ b) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (continuous_parametric_intervalIntegral hτ (hb_cont i)).measurable
  have hb_bdd : ∃ C_b' : ℝ, ∀ y i, |averagedDrift τ b y i| ≤ C_b' := by
    refine ⟨max C_b 0, fun y i ↦ ?_⟩
    rw [averagedDrift_def, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    have hint : |∫ u in (0 : ℝ)..τ, b u y i| ≤ max C_b 0 * τ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (f := fun u ↦ b u y i) (C := max C_b 0) fun u hu ↦ by
        rw [uIoc_of_le hτ.le] at hu
        exact ((hCb u (Ioc_subset_Icc_self hu) y i).1).trans (le_max_left _ _)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at h1
    calc
      τ⁻¹ * |∫ u in (0 : ℝ)..τ, b u y i| ≤ τ⁻¹ * (max C_b 0 * τ) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hτ.le)
      _ = max C_b 0 := by field_simp [hτ.ne']
  have hA_c : ∀ i j, Continuous (fun y ↦ averagedCovariance τ A y i j) := fun i j ↦ by
    simpa [averagedCovariance_apply] using continuous_parametric_intervalIntegral hτ (hA_cont i j)
  have hA_symm : ∀ y, (averagedCovariance τ A y).IsSymm := fun y ↦ by
    ext i j
    simp only [Matrix.transpose_apply, averagedCovariance_apply]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hτ.le] at hu
    exact congrFun (congrFun (hsym u hu y) i) j
  have hA_bdd : ∃ C_A' : ℝ, ∀ y i j, |averagedCovariance τ A y i j| ≤ C_A' := by
    refine ⟨max C_A 0, fun y i j ↦ ?_⟩
    rw [averagedCovariance_apply, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    have hint : |∫ u in (0 : ℝ)..τ, A u y i j| ≤ max C_A 0 * τ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (f := fun u ↦ A u y i j) (C := max C_A 0) fun u hu ↦ by
        rw [uIoc_of_le hτ.le] at hu
        exact ((hCA u (Ioc_subset_Icc_self hu) y i j).1).trans (le_max_left _ _)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at h1
    calc
      τ⁻¹ * |∫ u in (0 : ℝ)..τ, A u y i j| ≤ τ⁻¹ * (max C_A 0 * τ) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hτ.le)
      _ = max C_A 0 := by field_simp [hτ.ne']
  have hA_ell : ∃ lam' : ℝ, 0 < lam' ∧
      ∀ y (ξ : Fin d → ℝ), lam' * ∑ i : Fin d, (ξ i) ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d, averagedCovariance τ A y i j * ξ i * ξ j := by
    refine ⟨lam, hlam, fun y ξ ↦ ?_⟩
    have hA_int (i j : Fin d) : IntervalIntegrable (fun u ↦ A u y i j) volume 0 τ :=
      ((hA_cont i j).comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu ↦ ⟨hu, trivial⟩).intervalIntegrable_of_Icc hτ.le
    have h1 (i : Fin d) : IntervalIntegrable
        (fun u ↦ ∑ j : Fin d, A u y i j * ξ i * ξ j) volume 0 τ := by
      have heq : (fun u ↦ ∑ j : Fin d, A u y i j * ξ i * ξ j) =
          ∑ j : Fin d, fun u ↦ A u y i j * ξ i * ξ j := by
        ext u; simp
      rw [heq]
      exact IntervalIntegrable.sum _ fun j _ ↦ ((hA_int i j).mul_const (ξ i)).mul_const (ξ j)
    have hsum_int : IntervalIntegrable
        (fun u ↦ ∑ i : Fin d, ∑ j : Fin d, A u y i j * ξ i * ξ j) volume 0 τ := by
      have heq : (fun u ↦ ∑ i : Fin d, ∑ j : Fin d, A u y i j * ξ i * ξ j) =
          ∑ i : Fin d, fun u ↦ ∑ j : Fin d, A u y i j * ξ i * ξ j := by
        ext u; simp
      rw [heq]
      exact IntervalIntegrable.sum _ fun i _ ↦ h1 i
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := τ) hτ.le
      intervalIntegrable_const hsum_int fun u hu ↦ hell u hu y ξ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hpull : (∫ u in (0 : ℝ)..τ, ∑ i : Fin d, ∑ j : Fin d, A u y i j * ξ i * ξ j) =
        ∑ i : Fin d, ∑ j : Fin d, (∫ u in (0 : ℝ)..τ, A u y i j) * ξ i * ξ j := by
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ h1 i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        ((hA_int i j).mul_const (ξ i)).mul_const (ξ j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    rw [hpull] at hmono
    have hscaled := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ.le)
    have hlhs : τ⁻¹ * (τ * (lam * ∑ i : Fin d, (ξ i) ^ 2)) = lam * ∑ i : Fin d, (ξ i) ^ 2 := by
      field_simp [hτ.ne']
    have hrhs : τ⁻¹ * ∑ i : Fin d, ∑ j : Fin d, (∫ u in (0 : ℝ)..τ, A u y i j) * ξ i * ξ j =
        ∑ i : Fin d, ∑ j : Fin d, averagedCovariance τ A y i j * ξ i * ξ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [averagedCovariance_apply]; ring
    linarith
  rw [isUniformlyEllipticBoundedDiffusion_iff]
  exact ⟨hb_meas, hb_bdd, hA_c, hA_symm, hA_bdd, hA_ell⟩

end AveragingCoeffs

/-! ### 3. Base Cases and Sharpness of Fast–Slow Diffusion Averaging (Standard Lean Axioms) -/

section BaseCasesAndSharpness

private lemma map_continuousPathOf_fin_zero' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → (Fin 0 → ℝ)) :
    P.map (continuousPathOf X) = Measure.dirac (ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ)) := by
  have hconst : continuousPathOf X = fun _ ↦ ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ) := by
    ext om t i; exact Fin.elim0 i
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- **Base case (`d = 0`, standard Lean axioms)**: in zero spatial dimensions, every continuous
process on `Fin 0 → ℝ` has the constant-zero Dirac path law, so convergence holds trivially as
`a → +∞`. -/
theorem pavliotis_stuart_fast_slow_diffusion_averaging_fin_zero
    {τ : ℝ}
    {b : ℝ → (Fin 0 → ℝ) → Fin 0 → ℝ}
    {A : ℝ → (Fin 0 → ℝ) → Matrix (Fin 0) (Fin 0) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A)
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {Y : ∀ a, ℝ≥0 → Ω a → (Fin 0 → ℝ)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {Ybar : ℝ≥0 → Ωbar → (Fin 0 → ℝ)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar] :
    IsUniformlyEllipticBoundedDiffusion (averagedDrift τ b) (averagedCovariance τ A) ∧
      TendstoInDistribution (fun a ↦ continuousPathOf (Y a)) atTop (continuousPathOf Ybar)
        P Pbar := by
  refine ⟨isFastSlowDiffusionAveragingCoeffs_isUniformlyEllipticBoundedDiffusion hcoeff, ?_⟩
  have hconst_a (a : ℝ) :
      continuousPathOf (Y a) = fun _ ↦ ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ) := by
    ext om t i; exact Fin.elim0 i
  have hconst_bar :
      continuousPathOf Ybar = fun _ ↦ ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ) := by
    ext om t i; exact Fin.elim0 i
  have hmeas_a (a : ℝ) : Measurable (continuousPathOf (Y a)) := by
    rw [hconst_a a]; exact measurable_const
  have hmeas_bar : Measurable (continuousPathOf Ybar) := by
    rw [hconst_bar]; exact measurable_const
  refine ⟨fun a ↦ (hmeas_a a).aemeasurable, hmeas_bar.aemeasurable, ?_⟩
  have heq_a (a : ℝ) :
      ((P a).map (continuousPathOf (Y a))).toProbabilityMeasure =
        (Measure.dirac (ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ))).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [map_continuousPathOf_fin_zero']
  have heq_bar :
      (Pbar.map (continuousPathOf Ybar)).toProbabilityMeasure =
        (Measure.dirac (ContinuousMap.const ℝ≥0 (0 : Fin 0 → ℝ))).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [map_continuousPathOf_fin_zero']
  change Tendsto (fun a : ℝ ↦ ((P a).map (continuousPathOf (Y a))).toProbabilityMeasure)
    atTop (𝓝 ((Pbar.map (continuousPathOf Ybar)).toProbabilityMeasure))
  simp_rw [heq_a, heq_bar]
  exact tendsto_const_nhds

/-- **Sharpness counterexample (`d = 1, a = 0`, standard Lean axioms)**: dropping the fast
diffusion limit `a → +∞` breaks convergence to the averaged law. On `[0, 2]` with drift
`b(θ, y) = cos (π θ / 2)` (so `averagedDrift 2 b = 0`) and `A = 1`, taking `a = 0` (`θ ≡ 0`)
and `Y_t = t + W_t`, `Ybar_t = W_t` gives valid martingale-problem solutions matching at `t = 0`
whose path laws differ (`P.map (continuousPathOf Y) ≠ P.map (continuousPathOf Ybar)`). -/
theorem exists_not_averaging_without_fast_diffusion :
    let τ : ℝ := 2
    let b : ℝ → (Fin 1 → ℝ) → Fin 1 → ℝ :=
      fun θ _ _ ↦ Real.cos (Real.pi * θ / 2)
    let A : ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let Ω : Type := C(ℝ≥0, ℝ)
    let P : Measure Ω := canonicalWienerMeasure
    let W : ℝ≥0 → Ω → ℝ := fun t om ↦ om t
    let ℱ : Filtration ℝ≥0 ContinuousMap.measurableSpace :=
      Filtration.natural W (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable)
    let θ : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let Y : ℝ≥0 → Ω → (Fin 1 → ℝ) := fun t om _ ↦ (t : ℝ) + W t om
    let Ybar : ℝ≥0 → Ω → (Fin 1 → ℝ) := fun t om _ ↦ W t om
    IsFastSlowDiffusionAveragingCoeffs τ b A ∧
      (∀ y i, averagedDrift τ b y i = 0) ∧
      (∀ y, averagedCovariance τ A y = 1) ∧
      IsReflectedIntervalBrownianMotion τ 0 ℱ θ P ∧
      Adapted ℱ Y ∧ (∀ om, Continuous (fun t ↦ Y t om)) ∧
      Adapted ℱ Ybar ∧ (∀ om, Continuous (fun t ↦ Ybar t om)) ∧
      P.map (Y 0) = P.map (Ybar 0) ∧
      IsFastSlowJointMartingaleProblemSolution τ 0 b A ℱ θ Y P ∧
      IsMartingaleProblemSolution
        (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A))
        (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ Ybar P ∧
      P.map (continuousPathOf Y) ≠ P.map (continuousPathOf Ybar) := by
  intro τ b A Ω P W ℱ θ Y Ybar
  have hW_pre : IsPreBrownianReal W P := isPreBrownianReal_eval_canonicalWienerMeasure
  have hW_filt : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P :=
    hW_pre.isFilteredPreBrownianReal_natural
      (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable)
  have hW_cont : ∀ om : Ω, Continuous (fun t ↦ W t om) := fun om ↦ om.continuous
  have hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A := by
    refine ⟨by norm_num, fun _ ↦ ?_, fun _ _ ↦ continuousOn_const, fun _ _ _ ↦ contDiff_const,
      fun _ _ _ _ ↦ contDiff_const, ⟨1, fun u _ y i ↦ ?_⟩, ⟨1, fun _ _ _ i j ↦ ?_⟩,
      fun _ _ _ ↦ Matrix.isSymm_one, 1, zero_lt_one, fun _ _ _ ξ ↦ ?_⟩
    · exact (Real.continuous_cos.comp (by fun_prop)).continuousOn
    · dsimp only [b]
      exact ⟨Real.abs_cos_le_one _, by simp, by simp⟩
    · dsimp only [A]
      refine ⟨?_, by simp, by simp⟩
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · simp [A, sq]
  have havg_b (y : Fin 1 → ℝ) (i : Fin 1) : averagedDrift τ b y i = 0 := by
    rw [averagedDrift_def]
    have hc : ∫ u in (0 : ℝ)..2, Real.cos (Real.pi * u / 2) = 0 := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) 2,
          HasDerivAt (fun u : ℝ ↦ (2 / Real.pi) * Real.sin (Real.pi * u / 2))
            (Real.cos (Real.pi * x / 2)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ Real.pi * u / 2) (Real.pi / 2) x := by
          simpa [mul_one, mul_div_assoc] using
            ((hasDerivAt_id x).const_mul Real.pi).div_const 2
        have hs := (HasDerivAt.sin hlin).const_mul (2 / Real.pi)
        convert hs using 1
        field_simp [Real.pi_ne_zero]
      have hcont_cos : Continuous (fun u : ℝ ↦ Real.cos (Real.pi * u / 2)) :=
        Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_cos.intervalIntegrable 0 2)
      rw [hint]
      simp [Real.sin_pi, Real.sin_zero]
    simp [b, τ, hc]
  have havg_A (y : Fin 1 → ℝ) : averagedCovariance τ A y = 1 := by
    ext i j
    rw [averagedCovariance_apply]
    fin_cases i; fin_cases j
    simp [τ, A]
  have hfast : IsReflectedIntervalBrownianMotion τ 0 ℱ θ P := by
    have hr := isReflectedIntervalBrownianMotion_intervalFold_brownian hW_filt hW_cont
      (by norm_num : (0 : ℝ) < τ) 0 0
    have hfold0 : (fun t om ↦ intervalFold τ (0 + 0 * W t om)) = θ := by
      ext t om; simp [θ, intervalFold_eq_self (by norm_num : (0 : ℝ) < τ)
        ⟨le_rfl, by norm_num⟩]
    rwa [hfold0] at hr
  have hY_adp : Adapted ℱ Y := fun t ↦
    (@measurable_pi_iff Ω (Fin 1) (fun _ ↦ ℝ) (ℱ t) _ _).mpr fun _ ↦
      measurable_const.add (hW_filt.adapted t)
  have hY_cont : ∀ om : Ω, Continuous (fun t ↦ Y t om) := fun om ↦
    continuous_pi fun _ ↦ NNReal.continuous_coe.add (hW_cont om)
  have hYbar_adp : Adapted ℱ Ybar := fun t ↦
    (@measurable_pi_iff Ω (Fin 1) (fun _ ↦ ℝ) (ℱ t) _ _).mpr fun _ ↦ hW_filt.adapted t
  have hYbar_cont : ∀ om : Ω, Continuous (fun t ↦ Ybar t om) := fun om ↦
    continuous_pi fun _ ↦ hW_cont om
  have hinit : P.map (Y 0) = P.map (Ybar 0) := by
    congr 1; ext om i; simp [Y, Ybar]
  have hprog : IsStronglyProgressive ℱ W :=
    hW_filt.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hW_cont
  have hto1D_c2b {f : (Fin 1 → ℝ) → ℝ} (hf : f ∈ CompactSupportC2Domain (Fin 1 → ℝ)) :
      IsContDiffTwoBounded (fun x : ℝ ↦ f (fun _ ↦ x)) := by
    rw [mem_compactSupportC2Domain_iff] at hf
    let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
    have hg_eq : (fun x : ℝ ↦ f (fun _ ↦ x)) = f ∘ e.symm := by
      ext x; rfl
    have hg_cd : ContDiff ℝ 2 (f ∘ e.symm) := hf.1.comp e.symm.contDiff
    have hg_supp : HasCompactSupport (f ∘ e.symm) :=
      hf.2.comp_homeomorph e.symm.toHomeomorph
    have hbnd := mem_boundedC2Domain_iff.mp
      (compactSupportC2Domain_subset_boundedC2Domain ℝ
        (mem_compactSupportC2Domain_iff.mpr ⟨hg_cd, hg_supp⟩))
    obtain ⟨_, ⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := hbnd
    rw [hg_eq]
    refine ⟨hg_cd, ⟨M₀, hM₀⟩, ⟨M₁, fun x ↦ ?_⟩, ⟨M₂, fun x ↦ ?_⟩⟩
    · rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
      exact hM₁ x
    · have hdf1 : ContDiff ℝ 1 (fderiv ℝ (f ∘ e.symm)) :=
        hg_cd.fderiv_right (m := 1) (by norm_num)
      have heq_d : deriv (f ∘ e.symm) = fun y ↦
          ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ (f ∘ e.symm) y) :=
        funext fun y ↦ by
          rw [ContinuousLinearMap.apply_apply,
            (hg_cd.differentiable two_ne_zero y).hasDerivAt.hasFDerivAt.fderiv]
          simp
      have hfd_d : fderiv ℝ (deriv (f ∘ e.symm)) x =
          (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
            (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) x) := by
        rw [heq_d]
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
          ((hdf1.differentiable one_ne_zero x).hasFDerivAt)).fderiv
      have hop : ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ ≤ (1 : ℝ) :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by simpa using L.le_opNorm 1
      rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, hfd_d]
      calc ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
              (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) x)‖
          ≤ ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ *
              ‖fderiv ℝ (fderiv ℝ (f ∘ e.symm)) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * M₂ := mul_le_mul hop (hM₂ x) (norm_nonneg _) zero_le_one
        _ = M₂ := one_mul M₂
  have hcp_1d (g : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
      coordPartial 0 g x = deriv (fun r : ℝ ↦ g (fun _ ↦ r)) (x 0) := by
    rw [coordPartial_eq_deriv_update]
    congr 1
    ext r
    congr 1
    ext i
    rw [Fin.eq_zero i]
    simp
  have hcp2_1d (g : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
      coordPartial 0 (coordPartial 0 g) x =
        deriv (deriv (fun r : ℝ ↦ g (fun _ ↦ r))) (x 0) := by
    rw [hcp_1d]
    have hfun : (fun r : ℝ ↦ coordPartial 0 g (fun _ ↦ r)) =
        deriv (fun s : ℝ ↦ g (fun _ ↦ s)) := funext fun r ↦ by
      rw [hcp_1d]
    rw [hfun]
  have hsol_joint : IsFastSlowJointMartingaleProblemSolution τ 0 b A ℱ θ Y P := by
    intro F hF
    rw [mem_fastSlowTestDomain_iff] at hF
    rcases hF with ⟨φ, _, f, hf, rfl⟩
    let g : ℝ → ℝ := fun r ↦ f (fun _ ↦ r)
    let Z : ℝ≥0 → Ω → ℝ := fun t om ↦ (t : ℝ) + W t om
    have haff := isMartingaleProblemSolution_affine_preBrownian hW_filt hprog 0 1 1 (hto1D_c2b hf)
    have hZ_eq : (fun (t : ℝ≥0) om ↦ 0 + 1 * (t : ℝ) + 1 * W t om) = Z := by
      ext t om; simp [Z]
    rw [hZ_eq] at haff
    have hgen_pt (y : Fin 1 → ℝ) :
        multivariateDiffusionGenerator (b 0) (A 0) f y =
          itoGenerator (fun _ ↦ 1) (fun _ ↦ 1) g (y 0) := by
      rw [multivariateDiffusionGenerator_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, itoGenerator_apply, hcp_1d, hcp2_1d]
      simp [b, A, g]
    have hL_pt (s : ℝ) (om : Ω) :
        fastSlowDiffusionGenerator 0 b A (fun p ↦ φ p.1 * f p.2)
            (θ s.toNNReal om, Y s.toNNReal om) =
          φ 0 * itoGenerator (fun _ ↦ 1) (fun _ ↦ 1) g (Z s.toNNReal om) := by
      rw [fastSlowDiffusionGenerator_prod]
      simp only [θ, sq, mul_zero, zero_mul, zero_add]
      rw [hgen_pt]
    have hdyn_eq :
        dynkinProcess (fastSlowDiffusionGenerator 0 b A) (fun t om ↦ (θ t om, Y t om))
            (fun p ↦ φ p.1 * f p.2) =
          (φ 0) • dynkinProcess (itoGenerator (fun _ ↦ 1) (fun _ ↦ 1)) Z g := by
      ext t om
      simp only [dynkinProcess_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hL_pt, intervalIntegral.integral_const_mul]
      simp only [θ, Y, Z, g]
      ring
    refine ⟨fun t ↦ ?_, ?_⟩
    · filter_upwards [haff.1 t] with om hom
      simpa only [hL_pt] using hom.const_mul (φ 0)
    · rw [hdyn_eq]
      exact haff.2.smul (φ 0)
  have hsol_bar :
      IsMartingaleProblemSolution
        (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A))
        (CompactSupportC2Domain (Fin 1 → ℝ)) ℱ Ybar P := by
    intro f hf
    let g : ℝ → ℝ := fun r ↦ f (fun _ ↦ r)
    let Zbar : ℝ≥0 → Ω → ℝ := fun t om ↦ W t om
    have haff := isMartingaleProblemSolution_affine_preBrownian hW_filt hprog 0 0 1 (hto1D_c2b hf)
    have hZb_eq : (fun (t : ℝ≥0) om ↦ 0 + 0 * (t : ℝ) + 1 * W t om) = Zbar := by
      ext t om; simp [Zbar]
    rw [hZb_eq] at haff
    have hL_pt (s : ℝ) (om : Ω) :
        multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A)
            f (Ybar s.toNNReal om) =
          itoGenerator (fun _ ↦ 0) (fun _ ↦ 1) g (Zbar s.toNNReal om) := by
      rw [multivariateDiffusionGenerator_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, itoGenerator_apply, hcp_1d, hcp2_1d, havg_A]
      simp [havg_b, Ybar, Zbar, g]
    have hdyn_eq :
        dynkinProcess
            (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A)) Ybar f =
          dynkinProcess (itoGenerator (fun _ ↦ 0) (fun _ ↦ 1)) Zbar g := by
      ext t om
      simp only [dynkinProcess_apply]
      simp_rw [hL_pt]
      simp [Ybar, Zbar, g]
    refine ⟨fun t ↦ ?_, ?_⟩
    · filter_upwards [haff.1 t] with om hom
      simpa only [hL_pt] using hom
    · rw [hdyn_eq]
      exact haff.2
  have hne_law : P.map (continuousPathOf Y) ≠ P.map (continuousPathOf Ybar) := by
    intro heq
    let ev : C(ℝ≥0, Fin 1 → ℝ) → ℝ := fun γ ↦ γ 1 0
    have hev_meas : Measurable ev := by
      change Measurable ((fun p : Fin 1 → ℝ ↦ p 0) ∘ fun γ : C(ℝ≥0, Fin 1 → ℝ) ↦ γ 1)
      exact (continuous_apply (0 : Fin 1)).measurable.comp
        (continuous_eval_const (1 : ℝ≥0) : Continuous fun γ : C(ℝ≥0, Fin 1 → ℝ) ↦ γ 1).measurable
    have hY_meas (t : ℝ≥0) : Measurable (Y t) := (hY_adp t).mono (ℱ.le t) le_rfl
    have hYb_meas (t : ℝ≥0) : Measurable (Ybar t) := (hYbar_adp t).mono (ℱ.le t) le_rfl
    have hmap1 : (P.map (continuousPathOf Y)).map ev = P.map (fun om ↦ (1 : ℝ) + W 1 om) := by
      rw [Measure.map_map hev_meas (measurable_continuousPathOf hY_meas hY_cont)]
      congr 1
      ext om
      simp [ev, continuousPathOf_apply_of_continuous (hY_cont om), Y]
    have hmap2 : (P.map (continuousPathOf Ybar)).map ev = P.map (W 1) := by
      rw [Measure.map_map hev_meas (measurable_continuousPathOf hYb_meas hYbar_cont)]
      congr 1
      ext om
      simp [ev, continuousPathOf_apply_of_continuous (hYbar_cont om), Ybar]
    have hlaw_W1 : P.map (W 1) = gaussianReal 0 1 := (hW_pre.hasLaw_eval 1).map_eq
    have hlaw_add : P.map (fun om ↦ (1 : ℝ) + W 1 om) = gaussianReal 1 1 := by
      have hcomp : (fun om ↦ (1 : ℝ) + W 1 om) = (fun x : ℝ ↦ 1 + x) ∘ W 1 := rfl
      have hmeas_add : Measurable fun x : ℝ ↦ 1 + x := measurable_const.add measurable_id
      rw [hcomp, ← Measure.map_map hmeas_add ((hW_filt.adapted 1).mono (ℱ.le 1) le_rfl),
        hlaw_W1, gaussianReal_map_const_add, zero_add]
    have hpush := congrArg (fun ν : Measure C(ℝ≥0, Fin 1 → ℝ) ↦ ν.map ev) heq
    rw [hmap1, hmap2, hlaw_add, hlaw_W1] at hpush
    have hint := congrArg (fun ν : Measure ℝ ↦ ∫ x : ℝ, x ∂ν) hpush
    rw [integral_id_gaussianReal, integral_id_gaussianReal] at hint
    exact one_ne_zero hint
  exact ⟨hcoeff, havg_b, havg_A, hfast, hY_adp, hY_cont, hYbar_adp,
    hYbar_cont, hinit, hsol_joint, hsol_bar, hne_law⟩

end BaseCasesAndSharpness

/-! ### 4. Pavliotis–Stuart Fast–Slow Diffusion Averaging Theorem -/

section CanonicalAveragingTheorem

/-- **Pavliotis–Stuart Multiscale Diffusion Averaging Theorem on a Reflecting Interval**:
suppose `0 < τ` and `(b, A)` satisfies `IsFastSlowDiffusionAveragingCoeffs τ b A` (joint
continuity on `[0, τ] × ℝ^d`, uniform `C^2_b` spatial regularity and bounds, symmetry, and uniform
ellipticity). For `a → +∞`, let `(θ_a, Y_a)` solve the joint fast–slow martingale problem on
`FastSlowTestDomain τ d` where `θ_a` is a reflected Brownian motion on `[0, τ]` with diffusivity `a`
(`IsReflectedIntervalBrownianMotion τ a`), and suppose `Y_a 0` converges in distribution to `Ybar 0`
for a solution `Ybar` of the averaged martingale problem with coefficients
`(averagedDrift τ b, averagedCovariance τ A)`. Then `continuousPathOf (Y a)` converges in
distribution on `C(ℝ≥0, Fin d → ℝ)` to `continuousPathOf Ybar`.

References:
* G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*,
  Texts in Applied Mathematics **53**, Springer, New York, 2008, Remark 10.2, §10.7, and §17.4. -/
@[megatheorem_corollary]
theorem pavliotis_stuart_fast_slow_diffusion_averaging
    {d : ℕ} {τ : ℝ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A)
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ}
    {Y : ∀ a, ℝ≥0 → Ω a → (Fin d → ℝ)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    (hfast : ∀ᶠ a in atTop, IsReflectedIntervalBrownianMotion τ a (ℱ a) (θ a) (P a))
    (had : ∀ a, Adapted (ℱ a) (Y a))
    (hcont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hjoint : ∀ᶠ a in atTop,
      IsFastSlowJointMartingaleProblemSolution τ a b A (ℱ a) (θ a) (Y a) (P a))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {Ybar : ℝ≥0 → Ωbar → (Fin d → ℝ)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hsol_bar : IsMartingaleProblemSolution
      (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A))
      (CompactSupportC2Domain (Fin d → ℝ)) ℱbar Ybar Pbar)
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar) :
    TendstoInDistribution (fun a ↦ continuousPathOf (Y a)) atTop (continuousPathOf Ybar) P Pbar :=
  by
  have ⟨hτ, hb_c, hA_c, _, _, ⟨Cb, hCb⟩, ⟨CA, hCA⟩, _⟩ := hcoeff
  refine PaperLib.ProbabilityTheory.tendstoInDistribution_averaged_of_fast_slow hτ hb_c hA_c
    (le_max_left 0 Cb) (le_max_left 0 CA) (fun u hu y i ↦ (hCb u hu y i).1.trans (le_max_right _ _))
    (fun u hu y i j ↦ (hCA u hu y i j).1.trans (le_max_right _ _)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (hfast.mono fun _ h ↦ h.2.1) (hfast.mono fun _ h ↦ h.2.2.1) (hfast.mono fun _ h ↦ h.2.2.2.1)
    had hcont (hjoint.mono fun a ha k c hc ↦ ?_) had_bar hcont_bar hinit fun Q _ hQ0 hQsol ↦ ?_
  · let φ u := Real.cos ((k : ℝ) * Real.pi * u / τ); set w := (k : ℝ) * Real.pi / τ
    have hl x : HasDerivAt (fun z ↦ (k : ℝ) * Real.pi * z / τ) w x := by
      simpa [w] using ((hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)).div_const τ
    have h1 : deriv φ = fun x ↦ -Real.sin ((k : ℝ) * Real.pi * x / τ) * w :=
      funext fun x ↦ ((Real.hasDerivAt_cos _).comp x (hl x)).deriv
    have hdd u : deriv (deriv φ) u = -w ^ 2 * φ u := by
      rw [h1, show deriv (fun x ↦ -Real.sin ((k : ℝ) * Real.pi * x / τ) * w) u = _ from
        (((Real.hasDerivAt_sin _).comp u (hl u)).neg.mul_const w).deriv]; ring
    convert (ha ⟨φ, cos_mode_mem_evenPeriodicC2Domain hτ.ne' k, c, hc, rfl⟩).2 using 1; ext t om
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [fastSlowDiffusionGenerator_prod, hdd]; ring
  · have hmap := stroock_varadhan_martingale_problem_uniqueness
      (isFastSlowDiffusionAveragingCoeffs_isUniformlyEllipticBoundedDiffusion hcoeff)
      (fun t ↦ measurable_eval_pathFiltration t) had_bar (ae_of_all _ (·.continuous))
      hcont_bar hQ0 hQsol hsol_bar
    rwa [show continuousPathOf (fun t (γ : C(ℝ≥0, Fin d → ℝ)) ↦ γ t) = id from funext fun γ ↦
      ContinuousMap.ext fun t ↦ continuousPathOf_apply_of_continuous γ.continuous t,
      Measure.map_id] at hmap

end CanonicalAveragingTheorem

/-! ### 5. `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

private lemma tendstoInDistribution_congr_ae {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {mE : MeasurableSpace E}
    [TopologicalSpace E] [OpensMeasurableSpace E]
    {X₁ X₂ : (i : ι) → Ω i → E} {l : Filter ι} {Z₁ Z₂ : Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistribution X₁ l Z₁ μ μ')
    (hX : ∀ i, X₁ i =ᵐ[μ i] X₂ i) (hX_ae : ∀ i, AEMeasurable (X₂ i) (μ i))
    (hZ : Z₁ =ᵐ[μ'] Z₂) (hZ_ae : AEMeasurable Z₂ μ') :
    TendstoInDistribution X₂ l Z₂ μ μ' := by
  refine ⟨hX_ae, hZ_ae, ?_⟩
  have hmaps (i : ι) : Measure.map (X₁ i) (μ i) = Measure.map (X₂ i) (μ i) :=
    Measure.map_congr (hX i)
  have hmap_z : Measure.map Z₁ μ' = Measure.map Z₂ μ' := Measure.map_congr hZ
  have hfun : (fun i ↦ ((μ i).map (X₁ i)).toProbabilityMeasure) =
      fun i ↦ ((μ i).map (X₂ i)).toProbabilityMeasure :=
    funext fun i ↦ ProbabilityMeasure.toMeasure_injective (by simpa using hmaps i)
  have hpt : (μ'.map Z₁).toProbabilityMeasure = (μ'.map Z₂).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by simpa using hmap_z)
  have ht : Tendsto (fun i ↦ ((μ i).map (X₁ i)).toProbabilityMeasure) l
      (𝓝 (μ'.map Z₁).toProbabilityMeasure) := h.tendsto
  rwa [hfun, hpt] at ht

/-- **Fixed-time marginal convergence under Pavliotis–Stuart averaging**: for any fixed time
`t : ℝ≥0`, `Y a t` converges in distribution to `Ybar t`. -/
@[megatheorem_corollary]
theorem tendsto_eval_of_pavliotis_stuart_fast_slow_diffusion_averaging
    {d : ℕ} {τ : ℝ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A)
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ}
    {Y : ∀ a, ℝ≥0 → Ω a → (Fin d → ℝ)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    (hfast : ∀ᶠ a in atTop, IsReflectedIntervalBrownianMotion τ a (ℱ a) (θ a) (P a))
    (had : ∀ a, Adapted (ℱ a) (Y a))
    (hcont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hjoint : ∀ᶠ a in atTop,
      IsFastSlowJointMartingaleProblemSolution τ a b A (ℱ a) (θ a) (Y a) (P a))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {Ybar : ℝ≥0 → Ωbar → (Fin d → ℝ)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hsol_bar : IsMartingaleProblemSolution
      (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A))
      (CompactSupportC2Domain (Fin d → ℝ)) ℱbar Ybar Pbar)
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar)
    (t : ℝ≥0) :
    TendstoInDistribution (fun a ↦ Y a t) atTop (Ybar t) P Pbar := by
  have hpath := pavliotis_stuart_fast_slow_diffusion_averaging hcoeff hfast had hcont hjoint
    had_bar hcont_bar hsol_bar hinit
  have hev : Continuous (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ t) := continuous_eval_const t
  have hcomp := hpath.comp_of_ae_continuousAt hev.measurable
    (ae_of_all _ fun _ ↦ hev.continuousAt)
  refine tendstoInDistribution_congr_ae hcomp
    (fun a ↦ (hcont a).mono fun om hom ↦ continuousPathOf_apply_of_continuous hom t)
    (fun a ↦ ((had a t).mono ((ℱ a).le t) le_rfl).aemeasurable)
    (hcont_bar.mono fun om hom ↦ continuousPathOf_apply_of_continuous hom t)
    ((had_bar t).mono (ℱbar.le t) le_rfl).aemeasurable

/-- **Finite-dimensional distribution convergence under Pavliotis–Stuart averaging**: for every
finite set of times `I : Finset ℝ≥0`, the finite-dimensional marginals `(Y a t)_{t ∈ I}` converge
in distribution to `(Ybar t)_{t ∈ I}`. -/
@[megatheorem_corollary]
theorem tendsto_evalFinset_of_pavliotis_stuart_fast_slow_diffusion_averaging
    {d : ℕ} {τ : ℝ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ b A)
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ}
    {Y : ∀ a, ℝ≥0 → Ω a → (Fin d → ℝ)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    (hfast : ∀ᶠ a in atTop, IsReflectedIntervalBrownianMotion τ a (ℱ a) (θ a) (P a))
    (had : ∀ a, Adapted (ℱ a) (Y a))
    (hcont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hjoint : ∀ᶠ a in atTop,
      IsFastSlowJointMartingaleProblemSolution τ a b A (ℱ a) (θ a) (Y a) (P a))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {Ybar : ℝ≥0 → Ωbar → (Fin d → ℝ)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hsol_bar : IsMartingaleProblemSolution
      (multivariateDiffusionGenerator (averagedDrift τ b) (averagedCovariance τ A))
      (CompactSupportC2Domain (Fin d → ℝ)) ℱbar Ybar Pbar)
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar)
    (I : Finset ℝ≥0) :
    TendstoInDistribution (fun a om (t : I) ↦ Y a t om) atTop
      (fun om (t : I) ↦ Ybar t om) P Pbar := by
  have hpath := pavliotis_stuart_fast_slow_diffusion_averaging hcoeff hfast had hcont hjoint
    had_bar hcont_bar hsol_bar hinit
  have hev : Continuous (ContinuousMap.evalFinset (T := ℝ≥0) (E := Fin d → ℝ) I) :=
    ContinuousMap.continuous_evalFinset I
  have hcomp := hpath.comp_of_ae_continuousAt hev.measurable
    (ae_of_all _ fun _ ↦ hev.continuousAt)
  refine tendstoInDistribution_congr_ae hcomp
    (fun a ↦ (hcont a).mono fun om hom ↦ by
      ext t i; simp [ContinuousMap.evalFinset_apply, continuousPathOf_apply_of_continuous hom])
    (fun a ↦ (measurable_pi_iff.mpr fun t : I ↦
      (had a t).mono ((ℱ a).le t) le_rfl).aemeasurable)
    (hcont_bar.mono fun om hom ↦ by
      ext t i; simp [ContinuousMap.evalFinset_apply, continuousPathOf_apply_of_continuous hom])
    (measurable_pi_iff.mpr fun t : I ↦ (had_bar t).mono (ℱbar.le t) le_rfl).aemeasurable

private def funToEuclideanPath' {d : ℕ} (γ : C(ℝ≥0, Fin d → ℝ)) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ WithLp.toLp 2 (γ t), (PiLp.continuous_toLp 2 _).comp γ.continuous⟩

private lemma continuous_funToEuclideanPath' {d : ℕ} :
    Continuous (funToEuclideanPath' (d := d)) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((PiLp.continuous_toLp 2 _).comp continuous_eval)

private lemma continuousPathOf_toLp_ofLp' {Ω : Type*} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    (fun om ↦ funToEuclideanPath' (continuousPathOf (fun t om ↦ (X t om).ofLp) om)) =
      continuousPathOf X := by
  ext om t i
  by_cases hcont : Continuous (fun s ↦ X s om)
  · have hcont' : Continuous (fun s ↦ (X s om).ofLp) := (PiLp.continuous_ofLp 2 _).comp hcont
    have h1 := continuousPathOf_apply_of_continuous (X := fun t om ↦ (X t om).ofLp) hcont' t
    have h2 := continuousPathOf_apply_of_continuous (X := X) hcont t
    simp [funToEuclideanPath', h1, h2]
  · have hnot : ¬ Continuous (fun s ↦ (X s om).ofLp) := fun hc ↦ hcont <| by
      have heq : (fun s ↦ X s om) = fun s ↦ WithLp.toLp 2 ((X s om).ofLp) :=
        funext fun s ↦ (WithLp.toLp_ofLp 2 (X s om)).symm
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp hc
    have h1 : continuousPathOf (fun t om ↦ (X t om).ofLp) om =
        ContinuousMap.const ℝ≥0 (X 0 om).ofLp := by
      simp [continuousPathOf_def, hnot]
    have h2 : continuousPathOf X om = ContinuousMap.const ℝ≥0 (X 0 om) := by
      simp [continuousPathOf_def, hcont]
    simp [funToEuclideanPath', h1, h2]

private lemma fastSlowTest_comp_toLp {d : ℕ} {τ : ℝ}
    {φ : ℝ → ℝ} (hφ : φ ∈ EvenPeriodicC2Domain τ)
    {g : (Fin d → ℝ) → ℝ} (hg : g ∈ CompactSupportC2Domain (Fin d → ℝ)) :
    (fun z : EuclideanSpace ℝ (Fin d) ↦ g z.ofLp) ∈
        CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)) ∧
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ q.1 * g q.2.ofLp) ∈
        {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
          ∃ ψ ∈ EvenPeriodicC2Domain τ,
          ∃ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)),
            F = fun q ↦ ψ q.1 * f q.2} := by
  rw [mem_compactSupportC2Domain_iff] at hg
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hg_eu : (fun z : EuclideanSpace ℝ (Fin d) ↦ g z.ofLp) ∈
      CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)) :=
    mem_compactSupportC2Domain_iff.mpr ⟨hg.1.comp e.contDiff, hg.2.comp_homeomorph e.toHomeomorph⟩
  exact ⟨hg_eu, φ, hφ, _, hg_eu, rfl⟩

/-- **Pavliotis–Stuart averaging in `EuclideanSpace ℝ (Fin d)`**: lifts
`pavliotis_stuart_fast_slow_diffusion_averaging` from coordinate paths `C(ℝ≥0, Fin d → ℝ)` to
`C(ℝ≥0, EuclideanSpace ℝ (Fin d))` via the `WithLp.toLp 2` linear homeomorphism. -/
@[megatheorem_corollary]
theorem tendsto_euclidean_of_pavliotis_stuart_fast_slow_diffusion_averaging
    {d : ℕ} {τ : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ
      (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i)
      (fun u y ↦ A u (WithLp.toLp 2 y)))
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ}
    {Y : ∀ a, ℝ≥0 → Ω a → EuclideanSpace ℝ (Fin d)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    (hfast : ∀ᶠ a in atTop, IsReflectedIntervalBrownianMotion τ a (ℱ a) (θ a) (P a))
    (had : ∀ a, Adapted (ℱ a) (Y a))
    (hcont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hjoint : ∀ᶠ a in atTop,
      IsFastSlowJointMartingaleProblemSolution τ a
        (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i)
        (fun u y ↦ A u (WithLp.toLp 2 y))
        (ℱ a) (θ a) (fun t om ↦ (Y a t om).ofLp) (P a))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {Ybar : ℝ≥0 → Ωbar → EuclideanSpace ℝ (Fin d)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hsol_bar : IsMartingaleProblemSolution
      (multivariateDiffusionGenerator
        (averagedDrift τ (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i))
        (averagedCovariance τ (fun u y ↦ A u (WithLp.toLp 2 y))))
      (CompactSupportC2Domain (Fin d → ℝ)) ℱbar (fun t om ↦ (Ybar t om).ofLp) Pbar)
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar) :
    TendstoInDistribution (fun a ↦ continuousPathOf (Y a)) atTop
      (continuousPathOf Ybar) P Pbar := by
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun z ↦ z.ofLp
  have hΦ_cont : Continuous Φ := PiLp.continuous_ofLp 2 _
  have had' (a : ℝ) : Adapted (ℱ a) (fun t om ↦ Φ (Y a t om)) := fun t ↦
    hΦ_cont.measurable.comp (had a t)
  have hcont' (a : ℝ) : ∀ᵐ om ∂(P a), Continuous (fun t ↦ Φ (Y a t om)) :=
    (hcont a).mono fun _ hom ↦ hΦ_cont.comp hom
  have had_bar' : Adapted ℱbar (fun t om ↦ Φ (Ybar t om)) := fun t ↦
    hΦ_cont.measurable.comp (had_bar t)
  have hcont_bar' : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Φ (Ybar t om)) :=
    hcont_bar.mono fun _ hom ↦ hΦ_cont.comp hom
  have hinit' : TendstoInDistribution (fun a om ↦ Φ (Y a 0 om)) atTop
      (fun om ↦ Φ (Ybar 0 om)) P Pbar :=
    hinit.comp_of_ae_continuousAt hΦ_cont.measurable (ae_of_all _ fun _ ↦ hΦ_cont.continuousAt)
  have hpath' := pavliotis_stuart_fast_slow_diffusion_averaging hcoeff hfast had' hcont' hjoint
    had_bar' hcont_bar' hsol_bar hinit'
  have heu_cont : Continuous (funToEuclideanPath' (d := d)) := continuous_funToEuclideanPath'
  have hcomp := hpath'.comp_of_ae_continuousAt heu_cont.measurable
    (ae_of_all _ fun _ ↦ heu_cont.continuousAt)
  simpa only [Function.comp_def, continuousPathOf_toLp_ofLp'] using hcomp

/-- **Generator-identified Pavliotis–Stuart averaging in `EuclideanSpace ℝ (Fin d)`**:
if the joint process `(θ_a, Y_a)` solves the martingale problem for an operator family `L_fast a`
matching `fastSlowDiffusionGenerator a b' A'` on product observables `(u, y) ↦ φ u * f (toLp y)`,
and `Ybar` solves the martingale problem for an operator `L_bar` matching
`multivariateDiffusionGenerator (averagedDrift τ b') (averagedCovariance τ A')` on
`CompactSupportC2Domain (EuclideanSpace ℝ (Fin d))`, then `continuousPathOf (Y a)` converges in
distribution on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))` to `continuousPathOf Ybar`. -/
@[megatheorem_corollary]
theorem tendsto_euclidean_of_generator_eq_averaged
    {d : ℕ} {τ : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcoeff : IsFastSlowDiffusionAveragingCoeffs τ
      (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i)
      (fun u y ↦ A u (WithLp.toLp 2 y)))
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ}
    {Y : ∀ a, ℝ≥0 → Ω a → EuclideanSpace ℝ (Fin d)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    {L_fast : ℝ → (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hfast : ∀ᶠ a in atTop, IsReflectedIntervalBrownianMotion τ a (ℱ a) (θ a) (P a))
    (had : ∀ a, Adapted (ℱ a) (Y a))
    (hcont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hsol_fast : ∀ᶠ a in atTop, IsMartingaleProblemSolution (L_fast a)
      {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ φ ∈ EvenPeriodicC2Domain τ,
        ∃ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)),
          F = fun q ↦ φ q.1 * f q.2}
      (ℱ a) (fun t om ↦ (θ a t om, Y a t om)) (P a))
    (hL_fast : ∀ᶠ a in atTop, ∀ φ ∈ EvenPeriodicC2Domain τ,
      ∀ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)), ∀ (u : ℝ) (y : Fin d → ℝ),
        L_fast a (fun q ↦ φ q.1 * f q.2) (u, WithLp.toLp 2 y) =
          fastSlowDiffusionGenerator a
            (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i)
            (fun u y ↦ A u (WithLp.toLp 2 y))
            (fun p ↦ φ p.1 * f (WithLp.toLp 2 p.2)) (u, y))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {L_bar : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Ybar : ℝ≥0 → Ωbar → EuclideanSpace ℝ (Fin d)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hsol_bar : IsMartingaleProblemSolution L_bar
      (CompactSupportC2Domain (EuclideanSpace ℝ (Fin d))) ℱbar Ybar Pbar)
    (hL_bar : ∀ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)), ∀ x : Fin d → ℝ,
      L_bar f (WithLp.toLp 2 x) =
        multivariateDiffusionGenerator
          (averagedDrift τ (fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i))
          (averagedCovariance τ (fun u y ↦ A u (WithLp.toLp 2 y)))
          (fun u ↦ f (WithLp.toLp 2 u)) x)
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar) :
    TendstoInDistribution (fun a ↦ continuousPathOf (Y a)) atTop
      (continuousPathOf Ybar) P Pbar := by
  let b' := fun u y i ↦ (b u (WithLp.toLp 2 y)).ofLp i
  let A' := fun u y ↦ A u (WithLp.toLp 2 y)
  let Ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × (Fin d → ℝ) := fun q ↦ (q.1, q.2.ofLp)
  let Φ : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := fun z ↦ z.ofLp
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hjoint : ∀ᶠ a in atTop,
      IsFastSlowJointMartingaleProblemSolution τ a b' A' (ℱ a) (θ a)
        (fun t om ↦ (Y a t om).ofLp) (P a) := by
    filter_upwards [hsol_fast, hL_fast] with a hsol_a hL_a
    rw [isFastSlowJointMartingaleProblemSolution_iff]
    have hdom_f : ∀ ⦃G : ℝ × (Fin d → ℝ) → ℝ⦄, G ∈ FastSlowTestDomain τ d →
        G ∘ Ψ ∈ {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ |
          ∃ φ ∈ EvenPeriodicC2Domain τ,
          ∃ f ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)),
            F = fun q ↦ φ q.1 * f q.2} := by
      intro G hG
      rw [mem_fastSlowTestDomain_iff] at hG
      rcases hG with ⟨φ, hφ, g, hg, rfl⟩
      exact (fastSlowTest_comp_toLp hφ hg).2
    have hinter_f : ∀ ⦃G : ℝ × (Fin d → ℝ) → ℝ⦄, G ∈ FastSlowTestDomain τ d →
        L_fast a (G ∘ Ψ) = fastSlowDiffusionGenerator a b' A' G ∘ Ψ := by
      intro G hG
      rw [mem_fastSlowTestDomain_iff] at hG
      rcases hG with ⟨φ, hφ, g, hg, rfl⟩
      ext ⟨u, z⟩
      have hcomp := hL_a φ hφ _ (fastSlowTest_comp_toLp hφ hg).1 u z.ofLp
      dsimp only [Function.comp_def, Ψ, b', A'] at hcomp ⊢
      exact hcomp
    simpa [Ψ] using hsol_a.map Ψ hdom_f hinter_f
  have hsol_bar' : IsMartingaleProblemSolution
      (multivariateDiffusionGenerator (averagedDrift τ b') (averagedCovariance τ A'))
      (CompactSupportC2Domain (Fin d → ℝ)) ℱbar (fun t om ↦ (Ybar t om).ofLp) Pbar := by
    have hdom_b : ∀ ⦃g : (Fin d → ℝ) → ℝ⦄, g ∈ CompactSupportC2Domain (Fin d → ℝ) →
        g ∘ Φ ∈ CompactSupportC2Domain (EuclideanSpace ℝ (Fin d)) := fun ⦃g⦄ hg ↦ by
      rw [mem_compactSupportC2Domain_iff] at hg ⊢
      exact ⟨hg.1.comp e.contDiff, hg.2.comp_homeomorph e.toHomeomorph⟩
    have hinter_b : ∀ ⦃g : (Fin d → ℝ) → ℝ⦄, g ∈ CompactSupportC2Domain (Fin d → ℝ) →
        L_bar (g ∘ Φ) =
          multivariateDiffusionGenerator (averagedDrift τ b') (averagedCovariance τ A') g ∘ Φ := by
      intro g hg
      ext z
      have h := hL_bar (g ∘ Φ) (hdom_b hg) z.ofLp
      simpa only [Function.comp_apply, Φ, WithLp.toLp_ofLp, b', A'] using h
    exact hsol_bar.map Φ hdom_b hinter_b
  exact tendsto_euclidean_of_pavliotis_stuart_fast_slow_diffusion_averaging hcoeff
    hfast had hcont hjoint had_bar hcont_bar hsol_bar' hinit

end MegatheoremCorollaries

end ProbabilityTheory
