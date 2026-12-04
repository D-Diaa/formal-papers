/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_1P1.PiecewiseSmooth

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Pointwise Convergence of Periodic Fourier Series for Piecewise `C¹` Functions

This module proves the Dirichlet–Jordan pointwise convergence theorem for `1`-periodic piecewise
`C¹` (and piecewise smooth) complex-valued functions on `ℝ`:

1. **Period-`1` Fourier coefficients, partial sums, and Dirichlet kernel**:
   `MeasureTheory.periodicFourierCoeff`, `MeasureTheory.periodicFourierPartialSum`, and
   `MeasureTheory.dirichletKernel1`, together with trigonometric identities, half-interval mass
   `1 / 2`, and the convolution-integral representation of `periodicFourierPartialSum`.
2. **Integrability of one-sided Dirichlet difference quotients**:
   combining the local one-sided linear bounds for `IsPiecewiseC1Real` with Jordan's sine
   inequality yields `IntegrableOn` bounds on `(0, 1 / 2)` and `(-1 / 2, 0)`.
3. **Pointwise convergence to the symmetric limit average**:
   via the Riemann–Lebesgue lemma (`Real.zero_at_infty_fourier`),
   `MeasureTheory.tendsto_periodicFourierPartialSum_symmLimAvg` proves that the symmetric Fourier
   partial sums of any `1`-periodic piecewise `C¹` function converge at every `x : ℝ` to
   `symmLimAvg α x = (rightLim α x + leftLim α x) / 2`, and hence to `α x` at every point of
   continuity.

## Main declarations

* `MeasureTheory.periodicFourierCoeff`, `MeasureTheory.periodicFourierPartialSum`,
  `MeasureTheory.dirichletKernel1`.
* `MeasureTheory.dirichletKernel1_neg`, `MeasureTheory.dirichletKernel1_eq_one_add_two_sum_cos`,
  `MeasureTheory.sin_mul_dirichletKernel1`, `MeasureTheory.integral_dirichletKernel1_right`,
  `MeasureTheory.integral_dirichletKernel1_left`.
* `MeasureTheory.periodicFourierPartialSum_eq_dirichlet_integral`.
* `MeasureTheory.tendsto_periodicFourierPartialSum_symmLimAvg`,
  `MeasureTheory.tendsto_periodicFourierPartialSum_of_continuousAt`,
  `MeasureTheory.tendsto_periodicFourierPartialSum_of_notMem`,
  `MeasureTheory.tendsto_periodicFourierPartialSum_symmLimAvg_of_piecewiseSmooth`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MeasureTheory

/-! ### 1. Period-`1` Fourier Coefficients, Partial Sums, and Dirichlet Kernel -/

section PeriodicFourierDefs

/-- The `m`-th Fourier coefficient of a `1`-periodic function `α : ℝ → ℂ`,
`a_m = ∫_0^1 α(y) exp(-2π i m y) dy`. -/
def periodicFourierCoeff (α : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ y in (0 : ℝ)..1, α y * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))

/-- Function-level unfolding of `MeasureTheory.periodicFourierCoeff`. -/
theorem periodicFourierCoeff_def (α : ℝ → ℂ) (m : ℤ) :
    periodicFourierCoeff α m =
      ∫ y in (0 : ℝ)..1, α y * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ)) := by
  rfl

/-- The `N`-th symmetric Fourier partial sum of a `1`-periodic function `α : ℝ → ℂ`,
`S_N(α)(x) = ∑_{|m| ≤ N} a_m exp(2π i m x)`. -/
def periodicFourierPartialSum (α : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
    periodicFourierCoeff α m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))

/-- Function-level unfolding of `MeasureTheory.periodicFourierPartialSum`. -/
theorem periodicFourierPartialSum_def (α : ℝ → ℂ) (N : ℕ) :
    periodicFourierPartialSum α N = fun x : ℝ ↦
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        periodicFourierCoeff α m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.periodicFourierPartialSum`. -/
@[simp, grind =]
theorem periodicFourierPartialSum_apply (α : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    periodicFourierPartialSum α N x =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        periodicFourierCoeff α m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := by
  rfl

/-- The period-`1` symmetric Dirichlet kernel
`D_N(u) = ∑_{|m| ≤ N} exp(2π i m u)`. -/
def dirichletKernel1 (N : ℕ) (u : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ))

/-- Function-level unfolding of `MeasureTheory.dirichletKernel1`. -/
theorem dirichletKernel1_def (N : ℕ) :
    dirichletKernel1 N = fun u : ℝ ↦
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.dirichletKernel1`. -/
@[simp, grind =]
theorem dirichletKernel1_apply (N : ℕ) (u : ℝ) :
    dirichletKernel1 N u =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) := by
  rfl

/-- The `0`-th period-`1` Dirichlet kernel is identically `1`. -/
theorem dirichletKernel1_zero (u : ℝ) : dirichletKernel1 0 u = 1 := by
  simp [dirichletKernel1]

/-- Continuity of `dirichletKernel1 N`. -/
@[fun_prop]
theorem continuous_dirichletKernel1 (N : ℕ) : Continuous (dirichletKernel1 N) := by
  unfold dirichletKernel1
  fun_prop

/-- Evenness of `dirichletKernel1 N`: `D_N(-u) = D_N(u)`. -/
theorem dirichletKernel1_neg (N : ℕ) (u : ℝ) : dirichletKernel1 N (-u) = dirichletKernel1 N u := by
  rw [dirichletKernel1_apply, dirichletKernel1_apply]
  refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h; omega
  · intro m hm
    refine ⟨-m, ?_, neg_neg m⟩
    rw [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _
    congr 1
    push_cast
    ring

/-- Periodicity of `dirichletKernel1 N` with period `1`. -/
theorem dirichletKernel1_periodic (N : ℕ) : Function.Periodic (dirichletKernel1 N) 1 := by
  intro u
  rw [dirichletKernel1_apply, dirichletKernel1_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((u + 1 : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma finset_Icc_neg_succ (N : ℕ) :
    Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
      insert (-((N + 1 : ℕ) : ℤ))
        (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Cosine expansion of the period-`1` Dirichlet kernel:
`D_N(u) = 1 + 2 ∑_{k=1}^N cos(2π k u)`. -/
theorem dirichletKernel1_eq_one_add_two_sum_cos (N : ℕ) (u : ℝ) :
    dirichletKernel1 N u =
      1 + 2 * ∑ k ∈ Finset.Icc 1 N, (Real.cos (2 * Real.pi * (k : ℝ) * u) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dirichletKernel1_apply, finset_Icc_neg_succ]
    have hnot1 : -((N + 1 : ℕ) : ℤ) ∉
        insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, ← dirichletKernel1_apply, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot3 : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot3]
    set θ : ℝ := 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * u
    have hpos : 2 * (Real.pi : ℂ) * Complex.I * (((N + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ) =
        (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    have hneg : 2 * (Real.pi : ℂ) * Complex.I * ((-((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (u : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring

/-- Closed-form trigonometric identity for the period-`1` Dirichlet kernel:
`sin(π u) * D_N(u) = sin((2 N + 1) π u)` for all `u : ℝ`. -/
theorem sin_mul_dirichletKernel1 (N : ℕ) (u : ℝ) :
    (Real.sin (Real.pi * u) : ℂ) * dirichletKernel1 N u =
      (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : dirichletKernel1 (N + 1) u =
        dirichletKernel1 N u + 2 * (Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * u) : ℂ) := by
      rw [dirichletKernel1_eq_one_add_two_sum_cos, dirichletKernel1_eq_one_add_two_sum_cos]
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot]
      ring
    rw [hstep, mul_add, ih]
    norm_cast
    have htrig :
        Real.sin (Real.pi * u) * (2 * Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * u)) =
          Real.sin ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * u) -
            Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) := by
      set A : ℝ := 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * u
      set B : ℝ := Real.pi * u
      have h1 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * u = A + B := by
        dsimp only [A, B]; push_cast; ring
      have h2 : (2 * (N : ℝ) + 1) * Real.pi * u = A - B := by
        dsimp only [A, B]; push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    push_cast at htrig ⊢
    linarith

/-- Half-interval integral of the period-`1` Dirichlet kernel on `[0, 1 / 2]` equals `1 / 2`. -/
theorem integral_dirichletKernel1_right (N : ℕ) :
    (∫ u in (0 : ℝ)..(1 / 2), dirichletKernel1 N u) = 1 / 2 := by
  have hfun : (fun u : ℝ ↦ dirichletKernel1 N u) =
      fun u : ℝ ↦ (1 : ℂ) +
        2 * ∑ k ∈ Finset.Icc 1 N, (Real.cos (2 * Real.pi * (k : ℝ) * u) : ℂ) := by
    ext u; exact dirichletKernel1_eq_one_add_two_sum_cos N u
  rw [hfun]
  have hcos_int : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun u : ℝ ↦ (Real.cos (2 * Real.pi * (k : ℝ) * u) : ℂ))
        volume 0 (1 / 2) := fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hsum_int : IntervalIntegrable
      (fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, (Real.cos (2 * Real.pi * (k : ℝ) * u) : ℂ))
      volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsum_int.const_mul 2),
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hcos_int]
  have hzero : ∑ k ∈ Finset.Icc 1 N,
      (∫ u in (0 : ℝ)..(1 / 2), (Real.cos (2 * Real.pi * (k : ℝ) * u) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hω : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk_pos.ne')
    have hreal : (∫ u in (0 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (k : ℝ) * u)) = 0 := by
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
            (Real.cos (2 * Real.pi * (k : ℝ) * u)) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (k : ℝ) * t)
            (2 * Real.pi * (k : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * (k : ℝ))
        exact ((Real.hasDerivAt_sin _).comp u h1 |>.div_const _).congr_deriv (by
          field_simp [hω])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have harg : 2 * Real.pi * (k : ℝ) * (1 / 2) = (k : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_nat_mul_pi, zero_div, mul_zero, Real.sin_zero, zero_div, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hzero, mul_zero, add_zero]
  norm_num

/-- Half-interval integral of the period-`1` Dirichlet kernel on `[-1 / 2, 0]` equals `1 / 2`. -/
theorem integral_dirichletKernel1_left (N : ℕ) :
    (∫ u in (-1 / 2 : ℝ)..0, dirichletKernel1 N u) = 1 / 2 := by
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    (f := dirichletKernel1 N)
  simp only [neg_zero] at h1
  have h2 : (∫ u in (0 : ℝ)..(1 / 2), dirichletKernel1 N (-u)) =
      ∫ u in (0 : ℝ)..(1 / 2), dirichletKernel1 N u :=
    intervalIntegral.integral_congr fun u _ ↦ dirichletKernel1_neg N u
  rw [← show -(1 / 2 : ℝ) = -1 / 2 by ring, ← h1, h2, integral_dirichletKernel1_right]

end PeriodicFourierDefs

/-! ### 2. Dirichlet Integral Representation of Periodic Partial Sums -/

section DirichletIntegral

/-- Convolution-integral representation of the symmetric Fourier partial sum of a `1`-periodic
function:
`periodicFourierPartialSum α N x = ∫ u in (-1 / 2)..(1 / 2), α (x + u) * dirichletKernel1 N u`. -/
theorem periodicFourierPartialSum_eq_dirichlet_integral {α : ℝ → ℂ}
    (hper : Function.Periodic α 1) (hint : ∀ a b : ℝ, IntervalIntegrable α volume a b)
    (N : ℕ) (x : ℝ) :
    periodicFourierPartialSum α N x =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), α (x + u) * dirichletKernel1 N u := by
  rw [periodicFourierPartialSum_apply]
  have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
      periodicFourierCoeff α m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
        ∫ y in (0 : ℝ)..1,
          α y * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x - y : ℝ) : ℂ)) := by
    intro m _
    rw [periodicFourierCoeff_def, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum (fun m _ ↦
    (hint 0 1).mul_continuousOn (Continuous.continuousOn (by fun_prop)))]
  have h :
      (∫ y in (0 : ℝ)..1, ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
        α y * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x - y : ℝ) : ℂ))) =
        ∫ y in (0 : ℝ)..1, α y * dirichletKernel1 N (x - y) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← Finset.mul_sum, dirichletKernel1_apply]
  rw [h]
  have hper_prod : Function.Periodic (fun y : ℝ ↦ α y * dirichletKernel1 N (x - y)) 1 := by
    intro y
    have hsub : x - (y + 1) = (x - y) - 1 := by ring
    have hD : dirichletKernel1 N (x - (y + 1)) = dirichletKernel1 N (x - y) := by
      have h1 := dirichletKernel1_periodic N (x - y - 1)
      rw [sub_add_cancel] at h1
      rw [hsub, h1]
    dsimp only
    rw [hper y, hD]
  have hshift := hper_prod.intervalIntegral_add_eq 0 (x - 1 / 2)
  rw [zero_add] at hshift
  have hend : x - 1 / 2 + 1 = x + 1 / 2 := by ring
  rw [hend] at hshift
  rw [hshift]
  have hcomp := intervalIntegral.integral_comp_add_left
    (f := fun y : ℝ ↦ α y * dirichletKernel1 N (x - y)) x (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  have hlo : x + (-1 / 2 : ℝ) = x - 1 / 2 := by ring
  rw [hlo] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have harg : x - (x + u) = -u := by ring
  rw [harg, dirichletKernel1_neg]

/-- Splitting `periodicFourierPartialSum α N x - symmLimAvg α x` into right and left half-interval
Dirichlet integrals. -/
theorem periodicFourierPartialSum_sub_symmLimAvg_eq {α : ℝ → ℂ}
    (hper : Function.Periodic α 1) (hint : ∀ a b : ℝ, IntervalIntegrable α volume a b)
    (N : ℕ) (x : ℝ) :
    periodicFourierPartialSum α N x - symmLimAvg α x =
      (∫ u in (0 : ℝ)..(1 / 2), (α (x + u) - rightLim α x) * dirichletKernel1 N u) +
        (∫ u in (-1 / 2 : ℝ)..0, (α (x + u) - leftLim α x) * dirichletKernel1 N u) := by
  have hint_shift : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ ↦ α (x + u)) volume a b := fun a b ↦ by
    simpa [add_comm] using (hint (a + x) (b + x)).comp_add_right x
  have hprod_int : ∀ a b : ℝ,
      IntervalIntegrable (fun u : ℝ ↦ α (x + u) * dirichletKernel1 N u) volume a b := fun a b ↦
    (hint_shift a b).mul_continuousOn (continuous_dirichletKernel1 N).continuousOn
  have hconst_int : ∀ (c : ℂ) (a b : ℝ),
      IntervalIntegrable (fun u : ℝ ↦ c * dirichletKernel1 N u) volume a b := fun c a b ↦
    Continuous.intervalIntegrable (continuous_const.mul (continuous_dirichletKernel1 N)) a b
  rw [periodicFourierPartialSum_eq_dirichlet_integral hper hint N x,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hprod_int (-1 / 2) 0) (hprod_int 0 (1 / 2))]
  have havg : symmLimAvg α x =
      (∫ u in (0 : ℝ)..(1 / 2), rightLim α x * dirichletKernel1 N u) +
        (∫ u in (-1 / 2 : ℝ)..0, leftLim α x * dirichletKernel1 N u) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_dirichletKernel1_right, integral_dirichletKernel1_left, symmLimAvg_apply]
    ring
  rw [havg]
  have hR : (∫ u in (0 : ℝ)..(1 / 2), (α (x + u) - rightLim α x) * dirichletKernel1 N u) =
      (∫ u in (0 : ℝ)..(1 / 2), α (x + u) * dirichletKernel1 N u) -
        (∫ u in (0 : ℝ)..(1 / 2), rightLim α x * dirichletKernel1 N u) := by
    rw [← intervalIntegral.integral_sub (hprod_int 0 (1 / 2)) (hconst_int _ 0 (1 / 2))]
    exact intervalIntegral.integral_congr fun u _ ↦ sub_mul _ _ _
  have hL : (∫ u in (-1 / 2 : ℝ)..0, (α (x + u) - leftLim α x) * dirichletKernel1 N u) =
      (∫ u in (-1 / 2 : ℝ)..0, α (x + u) * dirichletKernel1 N u) -
        (∫ u in (-1 / 2 : ℝ)..0, leftLim α x * dirichletKernel1 N u) := by
    rw [← intervalIntegral.integral_sub (hprod_int (-1 / 2) 0) (hconst_int _ (-1 / 2) 0)]
    exact intervalIntegral.integral_congr fun u _ ↦ sub_mul _ _ _
  rw [hR, hL]
  ring

end DirichletIntegral

/-! ### 3. Integrability of One-Sided Difference Quotients & Riemann–Lebesgue Decay -/

section PointwiseConvergence

private lemma two_mul_le_sin_pi_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hu0) (by nlinarith [Real.pi_pos])
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma aestronglyMeasurable_quotient_sin {α : ℝ → ℂ} {E : Set ℝ}
    (hα : IsPiecewiseC1Real α E) (x : ℝ) (c : ℂ) (s : Set ℝ) :
    AEStronglyMeasurable
      (fun u : ℝ ↦ (α (x + u) - c) / (Real.sin (Real.pi * u) : ℂ))
      (volume.restrict s) := by
  have hmeas_shift : AEStronglyMeasurable (fun u : ℝ ↦ α (x + u)) volume :=
    hα.aestronglyMeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_add_left volume x).quasiMeasurePreserving
  have hsin_inv : AEStronglyMeasurable (fun u : ℝ ↦ ((Real.sin (Real.pi * u) : ℂ))⁻¹) volume :=
    ((by fun_prop : Continuous fun u : ℝ ↦
      (Real.sin (Real.pi * u) : ℂ)).measurable.inv).aestronglyMeasurable
  exact (((hmeas_shift.sub aestronglyMeasurable_const).mul hsin_inv).congr
    (.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)).restrict

private lemma integrableOn_rightQuotient {α : ℝ → ℂ} {E : Set ℝ}
    (hα : IsPiecewiseC1Real α E) (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (α (x + u) - rightLim α x) / (Real.sin (Real.pi * u) : ℂ))
      (Ioo 0 (1 / 2)) volume := by
  obtain ⟨δ, hδ, M₁, hM₁0, hM₁⟩ :=
    hα.exists_norm_sub_rightLim_le_mul x (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M₂, hM₂0, hM₂⟩ := hα.exists_norm_le_on_Icc x (x + 1 / 2)
  have hmeas := aestronglyMeasurable_quotient_sin hα x (rightLim α x) (Ioo 0 (1 / 2))
  let K : ℝ := max (M₁ / 2) ((M₂ + ‖rightLim α x‖) / (2 * δ))
  refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas K ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := two_mul_le_sin_pi_mul hu.1.le hu.2.le
  have hsin_pos : 0 < Real.sin (Real.pi * u) := lt_of_lt_of_le (by linarith [hu.1]) hsin_ge
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
  rcases le_or_gt u δ with huδ | huδ
  · have hnum : ‖α (x + u) - rightLim α x‖ ≤ M₁ * u := hM₁ u ⟨hu.1, huδ⟩
    calc ‖α (x + u) - rightLim α x‖ / Real.sin (Real.pi * u)
        ≤ (M₁ * u) / (2 * u) :=
          div_le_div₀ (mul_nonneg hM₁0 hu.1.le) hnum (by linarith [hu.1]) hsin_ge
      _ = M₁ / 2 := by field_simp [hu.1.ne']
      _ ≤ K := le_max_left _ _
  · have hnum : ‖α (x + u) - rightLim α x‖ ≤ M₂ + ‖rightLim α x‖ := by
      have h1 := norm_sub_le (α (x + u)) (rightLim α x)
      have h2 := hM₂ (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    have hden : 2 * δ ≤ Real.sin (Real.pi * u) := by linarith
    calc ‖α (x + u) - rightLim α x‖ / Real.sin (Real.pi * u)
        ≤ (M₂ + ‖rightLim α x‖) / (2 * δ) :=
          div_le_div₀ (add_nonneg hM₂0 (norm_nonneg _)) hnum (by linarith [hδ.1]) hden
      _ ≤ K := le_max_right _ _

private lemma integrableOn_leftQuotient {α : ℝ → ℂ} {E : Set ℝ}
    (hα : IsPiecewiseC1Real α E) (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (α (x + u) - leftLim α x) / (Real.sin (Real.pi * u) : ℂ))
      (Ioo (-1 / 2) 0) volume := by
  obtain ⟨δ, hδ, M₁, hM₁0, hM₁⟩ :=
    hα.exists_norm_sub_leftLim_le_mul x (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M₂, hM₂0, hM₂⟩ := hα.exists_norm_le_on_Icc (x - 1 / 2) x
  have hmeas := aestronglyMeasurable_quotient_sin hα x (leftLim α x) (Ioo (-1 / 2) 0)
  let K : ℝ := max (M₁ / 2) ((M₂ + ‖leftLim α x‖) / (2 * δ))
  refine IntegrableOn.of_bound measure_Ioo_lt_top hmeas K ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hneg_ge : 2 * (-u) ≤ Real.sin (Real.pi * (-u)) :=
    two_mul_le_sin_pi_mul (by linarith [hu.2]) (by linarith [hu.1])
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * (-u)) := by
    have hneg_pos : 0 ≤ Real.sin (Real.pi * (-u)) := by linarith [hu.2]
    rw [show Real.pi * u = -(Real.pi * (-u)) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg hneg_pos]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, habs_sin]
  rcases le_or_gt (-δ) u with huδ | huδ
  · have hnum : ‖α (x + u) - leftLim α x‖ ≤ M₁ * (-u) := hM₁ u ⟨huδ, hu.2⟩
    have hnu : 0 < -u := neg_pos.mpr hu.2
    calc ‖α (x + u) - leftLim α x‖ / Real.sin (Real.pi * (-u))
        ≤ (M₁ * (-u)) / (2 * (-u)) :=
          div_le_div₀ (mul_nonneg hM₁0 hnu.le) hnum (by linarith) hneg_ge
      _ = M₁ / 2 := by field_simp [hu.2.ne]
      _ ≤ K := le_max_left _ _
  · have hnum : ‖α (x + u) - leftLim α x‖ ≤ M₂ + ‖leftLim α x‖ := by
      have h1 := norm_sub_le (α (x + u)) (leftLim α x)
      have h2 := hM₂ (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    have hden : 2 * δ ≤ Real.sin (Real.pi * (-u)) := by linarith
    calc ‖α (x + u) - leftLim α x‖ / Real.sin (Real.pi * (-u))
        ≤ (M₂ + ‖leftLim α x‖) / (2 * δ) :=
          div_le_div₀ (add_nonneg hM₂0 (norm_nonneg _)) hnum (by linarith [hδ.1]) hden
      _ ≤ K := le_max_right _ _

private lemma tendsto_integral_Ioo_mul_sin_odd_pi {a b : ℝ} {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioo a b) volume) :
    Tendsto (fun N : ℕ ↦
      ∫ u in Ioo a b, g u * (Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) : ℂ))
      atTop (𝓝 0) := by
  let G : ℝ → ℂ := Set.indicator (Ioo a b) g
  have hG_int : Integrable G volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hrl := Real.zero_at_infty_fourier G
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hrl
  have hfreq_pos : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have hfreq_neg : Tendsto (fun N : ℕ ↦ -(2 * (N : ℝ) + 1) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hfreq_pos).congr fun _ ↦ by dsimp [Function.comp]; ring
  have hlim : Tendsto (fun N : ℕ ↦
      (1 / (2 * Complex.I)) *
        (𝓕 G (-(2 * (N : ℝ) + 1) / 2) - 𝓕 G ((2 * (N : ℝ) + 1) / 2))) atTop (𝓝 0) := by
    simpa using ((hrl.1.comp hfreq_neg).sub (hrl.2.comp hfreq_pos)).const_mul (1 / (2 * Complex.I))
  refine hlim.congr fun N ↦ ?_
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have hint_exp (w : ℝ) : Integrable
      (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * u * w : ℝ) : ℂ) * Complex.I) * G u) volume :=
    hG_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_int.1) <| by
      filter_upwards with u
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_sub (hint_exp _) (hint_exp _), ← integral_const_mul,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioo a b
  · simp only [G, indicator_of_mem hu]
    set θ : ℝ := (2 * (N : ℝ) + 1) * Real.pi * u
    have h1 : ((-2 * Real.pi * u * (-(2 * (N : ℝ) + 1) / 2) : ℝ) : ℂ) = (θ : ℂ) := by
      dsimp only [θ]; push_cast; ring
    have h2 : ((-2 * Real.pi * u * ((2 * (N : ℝ) + 1) / 2) : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) := by
      dsimp only [θ]; push_cast; ring
    rw [h1, h2, ← sub_mul, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    field_simp [Complex.I_ne_zero]
    ring
  · simp [G, indicator_of_notMem hu]

/-- **Dirichlet–Jordan pointwise convergence for `1`-periodic piecewise `C¹` functions**: if
`α : ℝ → ℂ` is `1`-periodic and piecewise `C¹` with locally finite singularity set `E ⊆ ℝ`, then
for every `x : ℝ`, the symmetric Fourier partial sums converge to
`symmLimAvg α x = (rightLim α x + leftLim α x) / 2`. -/
theorem tendsto_periodicFourierPartialSum_symmLimAvg {α : ℝ → ℂ} {E : Set ℝ}
    (hper : Function.Periodic α 1) (hα : IsPiecewiseC1Real α E) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ periodicFourierPartialSum α N x) atTop (𝓝 (symmLimAvg α x)) := by
  have hR_lim := tendsto_integral_Ioo_mul_sin_odd_pi (integrableOn_rightQuotient hα x)
  have hL_lim := tendsto_integral_Ioo_mul_sin_odd_pi (integrableOn_leftQuotient hα x)
  have hsub0 : Tendsto (fun N : ℕ ↦ periodicFourierPartialSum α N x - symmLimAvg α x)
      atTop (𝓝 0) := by
    have hsum := hR_lim.add hL_lim
    rw [add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [periodicFourierPartialSum_sub_symmLimAvg_eq hper hα.intervalIntegrable N x,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hsin_ne : (Real.sin (Real.pi * u) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sin (Real.pi * u) :=
          lt_of_lt_of_le (by linarith [hu.1]) (two_mul_le_sin_pi_mul hu.1.le hu.2.le)
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [div_mul_eq_mul_div, ← sin_mul_dirichletKernel1 N u, mul_comm (Real.sin (Real.pi * u) : ℂ),
        ← mul_assoc, mul_div_cancel_right₀ _ hsin_ne]
    · refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hsin_ne : (Real.sin (Real.pi * u) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sin (Real.pi * (-u)) :=
          lt_of_lt_of_le (by linarith [hu.2])
            (two_mul_le_sin_pi_mul (by linarith [hu.2]) (by linarith [hu.1]))
        rw [mul_neg, Real.sin_neg] at hpos
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [div_mul_eq_mul_div, ← sin_mul_dirichletKernel1 N u, mul_comm (Real.sin (Real.pi * u) : ℂ),
        ← mul_assoc, mul_div_cancel_right₀ _ hsin_ne]
  have hadd := hsub0.add (tendsto_const_nhds (x := symmLimAvg α x))
  rw [zero_add] at hadd
  exact hadd.congr fun N ↦ sub_add_cancel _ _

/-- At any continuity point `x` of a `1`-periodic piecewise `C¹` function `α`, the symmetric
Fourier partial sums converge to `α x`. -/
theorem tendsto_periodicFourierPartialSum_of_continuousAt {α : ℝ → ℂ} {E : Set ℝ}
    (hper : Function.Periodic α 1) (hα : IsPiecewiseC1Real α E) {x : ℝ} (hx : ContinuousAt α x) :
    Tendsto (fun N : ℕ ↦ periodicFourierPartialSum α N x) atTop (𝓝 (α x)) := by
  rw [← symmLimAvg_eq_of_continuousAt hx]
  exact tendsto_periodicFourierPartialSum_symmLimAvg hper hα x

/-- At any point `x ∉ E` outside the singularity set of a `1`-periodic piecewise `C¹` function `α`,
the symmetric Fourier partial sums converge to `α x`. -/
theorem tendsto_periodicFourierPartialSum_of_notMem {α : ℝ → ℂ} {E : Set ℝ}
    (hper : Function.Periodic α 1) (hα : IsPiecewiseC1Real α E) {x : ℝ} (hx : x ∉ E) :
    Tendsto (fun N : ℕ ↦ periodicFourierPartialSum α N x) atTop (𝓝 (α x)) :=
  tendsto_periodicFourierPartialSum_of_continuousAt hper hα (hα.continuousAt_of_notMem hx)

/-- Pointwise convergence to `symmLimAvg α x` for `1`-periodic piecewise smooth functions. -/
theorem tendsto_periodicFourierPartialSum_symmLimAvg_of_piecewiseSmooth {α : ℝ → ℂ} {E : Set ℝ}
    (hper : Function.Periodic α 1) (hα : IsPiecewiseSmoothReal α E) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ periodicFourierPartialSum α N x) atTop (𝓝 (symmLimAvg α x)) :=
  tendsto_periodicFourierPartialSum_symmLimAvg hper hα.toPiecewiseC1Real x

end PointwiseConvergence

end MeasureTheory
