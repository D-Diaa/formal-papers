/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.MellinInversion

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponentially Decaying Schwartz Functions on `(0, ∞)` and Entire Mellin Transforms

This module formalizes the test-function space of smooth functions `φ : ℝ → ℂ` on `(0, ∞)` whose
logarithmic pullback `u ↦ φ (Real.exp u)` is smooth and decays faster than every exponential
`exp (-R * |u|)` in all derivatives, together with its entire Mellin transform, uniform
vertical-strip Schwartz decay, vertical-line Mellin inversion identities, critical-line shift
`mellinHalfShift`, bridge to Mathlib's `SchwartzMap ℝ ℂ`, and the concrete non-vacuity witness
`gaussianLogSchwartz x = exp (-(log x)^2)`.

## Main declarations

* `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi`: predicate characterizing smooth functions on
  `(0, ∞)` with exponential decay of every order in `log x` for all derivatives.
* `TauCeti.LFunctions.mellinHalfShift`: multiplicative shift `x ↦ x ^ (-1/2) * φ x`, satisfying
  `mellin (mellinHalfShift φ) s = mellin φ (s - 1 / 2)`.
* `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi.toSchwartzMap`: canonical realization of
  `u ↦ exp (-σ * u) • φ (exp (-u))` in `SchwartzMap ℝ ℂ`.
* `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi.differentiable_mellin`: entireness of `mellin φ`.
* `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi.exists_strip_bound`: uniform vertical-strip
  Schwartz decay `‖mellin φ s‖ ≤ C / (1 + |s.im|) ^ m` for `a ≤ s.re ≤ b`.
* `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi.integral_mellin_mul_cpow_neg` and
  `TauCeti.LFunctions.IsExpDecaySchwartzOnIoi.integral_mellin_one_sub_mul_cpow_neg`:
  exact vertical-line Mellin inversion formulas for `Φ(s)` and `Φ(1 - s)`.
* `TauCeti.LFunctions.gaussianLogSchwartz` and
  `TauCeti.LFunctions.mellin_gaussianLogSchwartz`: non-degenerate Gaussian witness with
  `mellin gaussianLogSchwartz s = √π * exp (s ^ 2 / 4)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real SchwartzMap

namespace TauCeti.LFunctions

/-! ### 1. Exponentially decaying Schwartz functions on `(0, ∞)` -/

/-- A function `φ : ℝ → ℂ` is an exponentially decaying Schwartz function on `(0, ∞)` if its
logarithmic pullback `u ↦ φ (Real.exp u)` is `C^∞` on `ℝ` and
`exp (R * |u|) * ‖(d/du)^n (φ ∘ exp) u‖` is globally bounded on `ℝ` for every `R : ℝ` and
`n : ℕ`. -/
def IsExpDecaySchwartzOnIoi (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun u : ℝ ↦ φ (Real.exp u)) ∧
  ∀ (R : ℝ) (n : ℕ), ∃ C : ℝ, ∀ u : ℝ,
    Real.exp (R * |u|) * ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖ ≤ C

theorem isExpDecaySchwartzOnIoi_def (φ : ℝ → ℂ) :
    IsExpDecaySchwartzOnIoi φ ↔
      ContDiff ℝ ∞ (fun u : ℝ ↦ φ (Real.exp u)) ∧
      ∀ (R : ℝ) (n : ℕ), ∃ C : ℝ, ∀ u : ℝ,
        Real.exp (R * |u|) * ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖ ≤ C :=
  Iff.rfl

/-- Helper: nonnegative bound extraction from `IsExpDecaySchwartzOnIoi`. -/
theorem IsExpDecaySchwartzOnIoi.exists_nonneg_bound {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      Real.exp (R * |u|) * ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖ ≤ C := by
  obtain ⟨C, hC⟩ := hφ.2 R n
  exact ⟨max C 0, le_max_right _ _, fun u ↦ (hC u).trans (le_max_left _ _)⟩

/-- Helper: pointwise exponential decay bound for `iteratedDeriv n (φ ∘ exp)`. -/
theorem IsExpDecaySchwartzOnIoi.exists_norm_iteratedDeriv_le {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖ ≤ C * Real.exp (-R * |u|) := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_nonneg_bound R n
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have h1 := hC u
  have hexp : Real.exp (R * |u|) * Real.exp (-R * |u|) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖
      = Real.exp (-R * |u|) *
          (Real.exp (R * |u|) * ‖iteratedDeriv n (fun v : ℝ ↦ φ (Real.exp v)) u‖) := by
        rw [← mul_assoc, mul_comm (Real.exp (-R * |u|)), hexp, one_mul]
    _ ≤ Real.exp (-R * |u|) * C := by gcongr
    _ = C * Real.exp (-R * |u|) := mul_comm _ _

/-- An exponentially decaying Schwartz function on `(0, ∞)` is continuous at every `x > 0`. -/
theorem IsExpDecaySchwartzOnIoi.continuousAt_of_pos {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    {x : ℝ} (hx : 0 < x) : ContinuousAt φ x := by
  have hcont : ContinuousAt (fun y : ℝ ↦ φ (Real.exp (Real.log y))) x :=
    (hφ.1.continuous.continuousAt (x := Real.log x)).comp (Real.continuousAt_log hx.ne')
  refine hcont.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Real.exp_log hy]

/-- An exponentially decaying Schwartz function on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem IsExpDecaySchwartzOnIoi.continuousOn_Ioi {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    ContinuousOn φ (Set.Ioi 0) :=
  fun _ hx ↦ (hφ.continuousAt_of_pos hx).continuousWithinAt

/-! ### 2. Leibniz rule for exponential weights and closure operations -/

/-- Exact Leibniz expansion of `iteratedDeriv n (u ↦ exp (α * u) * g u)` for smooth `g : ℝ → ℂ`. -/
private theorem iteratedDeriv_exp_mul {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (α : ℝ) (n : ℕ) :
    ∀ u : ℝ,
      iteratedDeriv n (fun v : ℝ ↦ ((Real.exp (α * v) : ℝ) : ℂ) * g v) u =
        ((Real.exp (α * u) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv j g u := by
  induction n with
  | zero =>
    intro u
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro u
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun v : ℝ ↦ ((Real.exp (α * v) : ℝ) : ℂ) * g v) =
        fun v : ℝ ↦ ((Real.exp (α * v) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv j g v :=
      funext ih
    rw [hfun]
    have hexp_hd : HasDerivAt (fun v : ℝ ↦ ((Real.exp (α * v) : ℝ) : ℂ))
        (((Real.exp (α * u) : ℝ) : ℂ) * (α : ℂ)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (α * v)) (Real.exp (α * u) * α) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul α).exp
      simpa [Complex.ofReal_mul] using h1.ofReal_comp
    have hsum_hd : HasDerivAt
        (fun v : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv j g v)
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) u := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hgj : DifferentiableAt ℝ (iteratedDeriv j g) u :=
        (hg.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) u
      simpa [iteratedDeriv_succ] using hgj.hasDerivAt.const_mul
        ((n.choose j : ℂ) * (α : ℂ) ^ (n - j))
    rw [(hexp_hd.fun_mul hsum_hd).deriv]
    have hcomb :
        ((Real.exp (α * u) : ℝ) : ℂ) * (α : ℂ) *
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv j g u) +
          ((Real.exp (α * u) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) =
        ((Real.exp (α * u) : ℝ) : ℂ) *
          ((∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (α : ℂ) ^ (n + 1 - j) * iteratedDeriv j g u) +
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) := by
      rw [mul_assoc, ← mul_add]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp_sub : n + 1 - j = (n - j) + 1 := by omega
      rw [hexp_sub, pow_succ]
      ring
    rw [hcomb]
    congr 1
    -- Pascal's identity for the shifted sum.
    have hsplit1 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (α : ℂ) ^ (n + 1 - j) * iteratedDeriv j g u =
        (α : ℂ) ^ (n + 1) * iteratedDeriv 0 g u +
          ∑ j ∈ Finset.range n,
            (n.choose (j + 1) : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.succ_sub_succ_eq_sub]
      ring
    have hsplit2 : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u =
        (∑ j ∈ Finset.range n,
            (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) +
          iteratedDeriv (n + 1) g u := by
      rw [Finset.sum_range_succ]
      simp
    have hrhs : ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : ℂ) * (α : ℂ) ^ (n + 1 - j) * iteratedDeriv j g u =
        (α : ℂ) ^ (n + 1) * iteratedDeriv 0 g u +
          (∑ j ∈ Finset.range n,
            ((n + 1).choose (j + 1) : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) +
          iteratedDeriv (n + 1) g u := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsplit1, hsplit2, hrhs]
    have hmid :
        (∑ j ∈ Finset.range n,
            (n.choose (j + 1) : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) +
          (∑ j ∈ Finset.range n,
            (n.choose j : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u) =
        ∑ j ∈ Finset.range n,
          ((n + 1).choose (j + 1) : ℂ) * (α : ℂ) ^ (n - j) * iteratedDeriv (j + 1) g u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hmid

/-- Uniform exponential-decay bound for `iteratedDeriv n (v ↦ exp (σ * v) * φ (exp v))` when
`σ ∈ [a, b]`. -/
private theorem exists_uniform_exp_mul_iteratedDeriv_bound {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a b R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ u : ℝ,
      ‖iteratedDeriv n (fun v : ℝ ↦ ((Real.exp (σ * v) : ℝ) : ℂ) * φ (Real.exp v)) u‖ ≤
        C * Real.exp (-R * |u|) := by
  set M : ℝ := max |a| |b|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hcoeff : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ u : ℝ,
      ‖iteratedDeriv j (fun v : ℝ ↦ φ (Real.exp v)) u‖ ≤
        Cj * Real.exp (-(R + M) * |u|) :=
    fun j ↦ hφ.exists_norm_iteratedDeriv_le (R + M) j
  choose Cj hCj0 hCj using hcoeff
  refine ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M ^ (n - j) * Cj j, ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ ↦ by
      have := hCj0 j
      positivity
  · intro σ hσa hσb u
    have hσM : |σ| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have hσu : σ * u ≤ M * |u| :=
      (le_abs_self (σ * u)).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hσM (abs_nonneg u))
    rw [iteratedDeriv_exp_mul hφ.1 σ n u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (σ * u) *
            ‖∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * (σ : ℂ) ^ (n - j) *
                iteratedDeriv j (fun v : ℝ ↦ φ (Real.exp v)) u‖
        ≤ Real.exp (M * |u|) *
            ∑ j ∈ Finset.range (n + 1),
              ‖(n.choose j : ℂ) * (σ : ℂ) ^ (n - j) *
                iteratedDeriv j (fun v : ℝ ↦ φ (Real.exp v)) u‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ Real.exp (M * |u|) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * M ^ (n - j) * (Cj j * Real.exp (-(R + M) * |u|)) := by
          gcongr with j _
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
            Real.norm_eq_abs]
          gcongr
          exact hCj j u
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M ^ (n - j) * Cj j) *
            (Real.exp (M * |u|) * Real.exp (-(R + M) * |u|)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * M ^ (n - j) * Cj j) *
            Real.exp (-R * |u|) := by
          rw [← Real.exp_add]; congr 2; ring

/-- Closure of `IsExpDecaySchwartzOnIoi` under multiplication by real powers `x ^ α`. -/
theorem IsExpDecaySchwartzOnIoi.smul_rpow {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) (α : ℝ) :
    IsExpDecaySchwartzOnIoi (fun x ↦ ((x ^ α : ℝ) : ℂ) * φ x) := by
  have heq : (fun u : ℝ ↦ (((Real.exp u) ^ α : ℝ) : ℂ) * φ (Real.exp u)) =
      fun u : ℝ ↦ ((Real.exp (α * u) : ℝ) : ℂ) * φ (Real.exp u) := by
    funext u
    rw [← Real.exp_mul, mul_comm u α]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id))).mul hφ.1
  · intro R n
    obtain ⟨C, _, hC⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ α α R n
    refine ⟨C, fun u ↦ ?_⟩
    rw [heq]
    have h1 := hC α le_rfl le_rfl u
    have hexp : Real.exp (R * |u|) * Real.exp (-R * |u|) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (R * |u|) *
            ‖iteratedDeriv n (fun v : ℝ ↦ ((Real.exp (α * v) : ℝ) : ℂ) * φ (Real.exp v)) u‖
        ≤ Real.exp (R * |u|) * (C * Real.exp (-R * |u|)) := by gcongr
      _ = C * (Real.exp (R * |u|) * Real.exp (-R * |u|)) := by ring
      _ = C := by rw [hexp, mul_one]

/-- The critical-line multiplicative shift `x ↦ x ^ (-1/2) * φ x`, whose Mellin transform is
`s ↦ mellin φ (s - 1 / 2)`. -/
def mellinHalfShift (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * φ x

theorem mellinHalfShift_def (φ : ℝ → ℂ) (x : ℝ) :
    mellinHalfShift φ x = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * φ x :=
  rfl

@[simp]
theorem mellinHalfShift_one (φ : ℝ → ℂ) : mellinHalfShift φ 1 = φ 1 := by
  simp [mellinHalfShift]

theorem mellinHalfShift_exp (φ : ℝ → ℂ) (u : ℝ) :
    mellinHalfShift φ (Real.exp u) = ((Real.exp (-u / 2) : ℝ) : ℂ) * φ (Real.exp u) := by
  rw [mellinHalfShift, ← Real.exp_mul, show u * -(1 / 2 : ℝ) = -u / 2 by ring]

theorem IsExpDecaySchwartzOnIoi.mellinHalfShift {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    IsExpDecaySchwartzOnIoi (mellinHalfShift φ) :=
  hφ.smul_rpow (-(1 / 2 : ℝ))

/-- Exact Mellin-shift identity: `mellin (mellinHalfShift φ) s = mellin φ (s - 1 / 2)`. -/
theorem mellin_mellinHalfShift (φ : ℝ → ℂ) (s : ℂ) :
    mellin (mellinHalfShift φ) s = mellin φ (s - 1 / 2) := by
  rw [mellin, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [mellinHalfShift, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hcast : ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.ofReal_cpow hx0.le]
    push_cast
    rfl
  rw [hcast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
  congr 1
  ring

/-- Helper: iterated derivative of `u ↦ g (-u)`. -/
private theorem iteratedDeriv_comp_neg_fun (g : ℝ → ℂ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ g (-v)) u = (-1 : ℂ) ^ n * iteratedDeriv n g (-u) := by
  induction n generalizing u with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun v : ℝ ↦ g (-v)) =
        fun v : ℝ ↦ (-1 : ℂ) ^ n * iteratedDeriv n g (-v) := funext ih
    rw [hfun, deriv_const_mul_field, deriv_comp_neg (iteratedDeriv n g) u, iteratedDeriv_succ,
      pow_succ]
    ring

/-- Closure of `IsExpDecaySchwartzOnIoi` under inversion `x ↦ φ x⁻¹`. -/
theorem IsExpDecaySchwartzOnIoi.comp_inv {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    IsExpDecaySchwartzOnIoi (fun x ↦ φ x⁻¹) := by
  have heq : (fun u : ℝ ↦ φ (Real.exp u)⁻¹) = fun u : ℝ ↦ φ (Real.exp (-u)) := by
    funext u; rw [Real.exp_neg]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hφ.1.comp contDiff_neg
  · intro R n
    obtain ⟨C, hC⟩ := hφ.2 R n
    refine ⟨C, fun u ↦ ?_⟩
    rw [heq, iteratedDeriv_comp_neg_fun (fun v ↦ φ (Real.exp v)) n u, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, ← abs_neg u]
    exact hC (-u)

/-! ### 3. Bridge to Mathlib's `SchwartzMap ℝ ℂ` -/

/-- Helper: polynomial growth bound `|u| ^ k ≤ k! * exp |u|`. -/
private theorem abs_pow_le_factorial_mul_exp_abs (k : ℕ) (u : ℝ) :
    |u| ^ k ≤ (k.factorial : ℝ) * Real.exp |u| := by
  have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac).mp h |>.trans_eq (mul_comm _ _)

/-- For every `σ : ℝ`, `u ↦ exp (-σ * u) • φ (exp (-u))` belongs to Mathlib's `SchwartzMap ℝ ℂ`. -/
def IsExpDecaySchwartzOnIoi.toSchwartzMap {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) (σ : ℝ) :
    𝓢(ℝ, ℂ) where
  toFun u := Real.exp (-σ * u) • φ (Real.exp (-u))
  smooth' := by
    have hsm : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (-σ * u)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact hsm.smul (hφ.1.comp contDiff_neg)
  decay' k n := by
    have hrew : (fun u : ℝ ↦ Real.exp (-σ * u) • φ (Real.exp (-u))) =
        fun u : ℝ ↦ ((Real.exp (σ * (-u)) : ℝ) : ℂ) * φ (Real.exp (-u)) := by
      funext u
      rw [Complex.real_smul, show -σ * u = σ * (-u) by ring]
    obtain ⟨C, hC0, hC⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ σ σ 1 n
    refine ⟨(k.factorial : ℝ) * C, fun u ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hrew,
      iteratedDeriv_comp_neg_fun (fun v ↦ ((Real.exp (σ * v) : ℝ) : ℂ) * φ (Real.exp v)) n u,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
    have h1 := hC σ le_rfl le_rfl (-u)
    rw [abs_neg, neg_one_mul] at h1
    have h2 := abs_pow_le_factorial_mul_exp_abs k u
    have hexp : Real.exp |u| * Real.exp (-|u|) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc |u| ^ k *
            ‖iteratedDeriv n (fun v : ℝ ↦ ((Real.exp (σ * v) : ℝ) : ℂ) * φ (Real.exp v)) (-u)‖
        ≤ ((k.factorial : ℝ) * Real.exp |u|) * (C * Real.exp (-|u|)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = (k.factorial : ℝ) * C * (Real.exp |u| * Real.exp (-|u|)) := by ring
      _ = (k.factorial : ℝ) * C := by rw [hexp, mul_one]

@[simp]
theorem IsExpDecaySchwartzOnIoi.toSchwartzMap_apply {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (σ u : ℝ) :
    hφ.toSchwartzMap σ u = Real.exp (-σ * u) • φ (Real.exp (-u)) :=
  rfl

/-! ### 4. Entire Mellin transform and uniform vertical-strip Schwartz decay -/

/-- Exact exponential change of variables for the Mellin transform:
`mellin φ s = ∫ u : ℝ, exp (s * u) * φ (exp u)`. -/
theorem mellin_eq_integral_exp (φ : ℝ → ℂ) (s : ℂ) :
    mellin φ s = ∫ u : ℝ, Complex.exp (s * (u : ℂ)) * φ (Real.exp u) := by
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [mellin, ← himg,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
      Real.exp_injective.injOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • φ x),
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hpos : (0 : ℝ) < Real.exp u := Real.exp_pos u
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

/-- Helper: `u ↦ Real.exp (-|u|)` is integrable on `ℝ`. -/
private theorem integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp u) (Set.Iic 0) := by
    have := integrableOn_exp_mul_Iic (a := 1) (by norm_num) (0 : ℝ)
    simpa using this
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨h2.congr_fun (fun u (hu : u ≤ 0) ↦ by simp [abs_of_nonpos hu]) measurableSet_Iic,
    h1.congr_fun (fun u (hu : 0 < u) ↦ by simp [abs_of_pos hu]) measurableSet_Ioi⟩

/-- Helper: `u ↦ Real.exp (-R * |u|)` is integrable on `ℝ` for every `R > 0`. -/
private theorem integrable_exp_neg_mul_abs {R : ℝ} (hR : 0 < R) :
    Integrable (fun u : ℝ ↦ Real.exp (-R * |u|)) := by
  have h := integrable_exp_neg_abs.comp_mul_left' hR.ne'
  refine h.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp [Function.comp_def]
  rw [abs_mul, abs_of_pos hR]
  ring_nf

/-- Every exponentially decaying Schwartz function on `(0, ∞)` is Mellin-convergent at every
`s : ℂ`. -/
theorem IsExpDecaySchwartzOnIoi.mellinConvergent {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (s : ℂ) : MellinConvergent φ s := by
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt
  have himg : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [MellinConvergent, ← himg,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
      Real.exp_injective.injOn, integrableOn_univ]
  obtain ⟨C, hC0, hC⟩ := hφ.exists_norm_iteratedDeriv_le (|s.re| + 1) 0
  refine (integrable_exp_neg_abs.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · have hmeas : Continuous (fun u : ℝ ↦
        |Real.exp u| • ((Real.exp u : ℂ) ^ (s - 1) • φ (Real.exp u))) := by
      have h1 : Continuous (fun u : ℝ ↦ ((Real.exp u : ℂ) ^ (s - 1))) := by
        have hrew : (fun u : ℝ ↦ ((Real.exp u : ℂ) ^ (s - 1))) =
            fun u : ℝ ↦ Complex.exp ((s - 1) * (u : ℂ)) := by
          funext u
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
        rw [hrew]
        fun_prop
      exact (Real.continuous_exp.abs).smul (h1.smul hφ.1.continuous)
    exact hmeas.aestronglyMeasurable
  · have hpos : (0 : ℝ) < Real.exp u := Real.exp_pos u
    have hsimpl : |Real.exp u| • ((Real.exp u : ℂ) ^ (s - 1) • φ (Real.exp u)) =
        Complex.exp (s * (u : ℂ)) * φ (Real.exp u) := by
      rw [abs_of_pos hpos, Complex.real_smul, smul_eq_mul, ← mul_assoc,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log hpos.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      rw [show (u : ℂ) + (u : ℂ) * (s - 1) = s * (u : ℂ) by ring]
    rw [hsimpl, norm_mul, Complex.norm_exp,
      show (s * (u : ℂ)).re = s.re * u by simp]
    have hre : s.re * u ≤ |s.re| * |u| :=
      (le_abs_self _).trans (by rw [abs_mul])
    have h0 : ‖φ (Real.exp u)‖ ≤ C * Real.exp (-(|s.re| + 1) * |u|) := by
      simpa [iteratedDeriv_zero] using hC u
    calc Real.exp (s.re * u) * ‖φ (Real.exp u)‖
        ≤ Real.exp (|s.re| * |u|) * (C * Real.exp (-(|s.re| + 1) * |u|)) :=
          mul_le_mul (Real.exp_le_exp.mpr hre) h0 (norm_nonneg _) (Real.exp_pos _).le
      _ = C * (Real.exp (|s.re| * |u|) * Real.exp (-(|s.re| + 1) * |u|)) := by ring
      _ = C * Real.exp (-|u|) := by rw [← Real.exp_add]; congr 2; ring

/-- **Entire Mellin transform**: for every exponentially decaying Schwartz function `φ` on `(0, ∞)`,
its Mellin transform `mellin φ` is differentiable on all of `ℂ`. -/
theorem IsExpDecaySchwartzOnIoi.differentiable_mellin {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) : Differentiable ℂ (mellin φ) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s u ↦ Complex.exp (s * (u : ℂ)) * φ (Real.exp u)
  let F' : ℂ → ℝ → ℂ := fun s u ↦ (u : ℂ) * Complex.exp (s * (u : ℂ)) * φ (Real.exp u)
  set R : ℝ := |s₀.re| + 3
  obtain ⟨C, hC0, hC⟩ := hφ.exists_norm_iteratedDeriv_le R 0
  let bound : ℝ → ℝ := fun u ↦ C * Real.exp (-|u|)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s ↦
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hφ.1.continuous).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume := by
    refine (integrable_exp_neg_abs.const_mul C).mono'
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hφ.1.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [F]
    rw [norm_mul, Complex.norm_exp, show (s₀ * (u : ℂ)).re = s₀.re * u by simp]
    have h0 : ‖φ (Real.exp u)‖ ≤ C * Real.exp (-R * |u|) := by
      simpa [iteratedDeriv_zero] using hC u
    have hre : s₀.re * u ≤ (|s₀.re| + 2) * |u| := by
      have h1 : s₀.re * u ≤ |s₀.re| * |u| := (le_abs_self _).trans (by rw [abs_mul])
      nlinarith [abs_nonneg u]
    calc Real.exp (s₀.re * u) * ‖φ (Real.exp u)‖
        ≤ Real.exp ((|s₀.re| + 2) * |u|) * (C * Real.exp (-R * |u|)) :=
          mul_le_mul (Real.exp_le_exp.mpr hre) h0 (norm_nonneg _) (Real.exp_pos _).le
      _ = C * (Real.exp ((|s₀.re| + 2) * |u|) * Real.exp (-R * |u|)) := by ring
      _ = C * Real.exp (-|u|) := by rw [← Real.exp_add]; congr 2; dsimp [R]; ring
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume :=
    (((Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      hφ.1.continuous)).aestronglyMeasurable
  have hbound_int : Integrable bound volume := integrable_exp_neg_abs.const_mul C
  have h_bound : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ 1, ‖F' s u‖ ≤ bound u := by
    refine Filter.Eventually.of_forall fun u s hs ↦ ?_
    dsimp [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      show (s * (u : ℂ)).re = s.re * u by simp]
    have hsre : |s.re| ≤ |s₀.re| + 1 := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have hre2 : |s.re| - |s₀.re| ≤ |s.re - s₀.re| := abs_sub_abs_le_abs_sub s.re s₀.re
      linarith
    have hre : s.re * u ≤ (|s₀.re| + 1) * |u| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hsre (abs_nonneg u))
    have hu_exp : |u| ≤ Real.exp |u| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |u|)
    have h0 : ‖φ (Real.exp u)‖ ≤ C * Real.exp (-R * |u|) := by
      simpa [iteratedDeriv_zero] using hC u
    calc |u| * Real.exp (s.re * u) * ‖φ (Real.exp u)‖
        ≤ Real.exp |u| * Real.exp ((|s₀.re| + 1) * |u|) * (C * Real.exp (-R * |u|)) := by
          gcongr
      _ = C * (Real.exp |u| * Real.exp ((|s₀.re| + 1) * |u|) * Real.exp (-R * |u|)) := by ring
      _ = C * Real.exp (-|u|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [R]; ring
  have h_diff : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z ↦ F z u) (F' s u) s := by
    refine Filter.Eventually.of_forall fun u s _ ↦ ?_
    dsimp [F, F']
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (u : ℂ)))
        (Complex.exp (s * (u : ℂ)) * (u : ℂ)) s := by
      simpa using ((hasDerivAt_id s).mul_const (u : ℂ)).cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.mul_const (φ (Real.exp u))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq : (fun s ↦ ∫ u : ℝ, F s u) = mellin φ := funext fun s ↦ (mellin_eq_integral_exp φ s).symm
  rw [heq] at hd
  exact hd.differentiableAt

/-- Integration by parts on `ℝ` for a smooth exponentially decaying function `h : ℝ → ℂ` against
`exp (t * u * I)`. -/
private theorem mul_integral_exp_I_mul {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hh_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖h u‖ ≤ C * Real.exp (-|u|))
    (hh'_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : ℝ, ‖deriv h u‖ ≤ C' * Real.exp (-|u|)) (t : ℝ) :
    (I * (t : ℂ)) * (∫ u : ℝ, Complex.exp ((t : ℂ) * (u : ℂ) * I) * h u) =
      -∫ u : ℝ, Complex.exp ((t : ℂ) * (u : ℂ) * I) * deriv h u := by
  obtain ⟨C, hC0, hC⟩ := hh_bd
  obtain ⟨C', hC'0, hC'⟩ := hh'_bd
  let g : ℝ → ℂ := fun u ↦ Complex.exp ((t : ℂ) * (u : ℂ) * I) * h u
  let g1 : ℝ → ℂ := fun u ↦ (I * (t : ℂ)) * (Complex.exp ((t : ℂ) * (u : ℂ) * I) * h u)
  let g2 : ℝ → ℂ := fun u ↦ Complex.exp ((t : ℂ) * (u : ℂ) * I) * deriv h u
  have hexp_norm (u : ℝ) : ‖Complex.exp ((t : ℂ) * (u : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hg_int : Integrable g := by
    refine (integrable_exp_neg_abs.const_mul C).mono'
      ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * I)).mul
        hh.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [g]; rw [norm_mul, hexp_norm, one_mul]; exact hC u
  have hg1_int : Integrable g1 := hg_int.const_mul (I * (t : ℂ))
  have hg2_int : Integrable g2 := by
    have hcont' : Continuous (deriv h) :=
      (hh.continuous_deriv (by simp))
    refine (integrable_exp_neg_abs.const_mul C').mono'
      ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * I)).mul
        hcont').aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [g2]; rw [norm_mul, hexp_norm, one_mul]; exact hC' u
  have hderiv : ∀ u : ℝ, HasDerivAt g (g1 u + g2 u) u := fun u ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Complex.exp ((t : ℂ) * (v : ℂ) * I))
        (Complex.exp ((t : ℂ) * (u : ℂ) * I) * ((t : ℂ) * I)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ (t : ℂ) * (v : ℂ) * I) ((t : ℂ) * I) u := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (t : ℂ)).mul_const I
      simpa using hlin.cexp
    have h2 : HasDerivAt h (deriv h u) u := (hh.differentiable (by simp) u).hasDerivAt
    exact (h1.mul h2).congr_deriv (by dsimp [g1, g2]; ring)
  have htend_top : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    dsimp [g]; rw [norm_mul, hexp_norm, one_mul]
    simpa [abs_of_nonneg hu] using hC u
  have htend_bot' : Tendsto g atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ C * Real.exp u) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.const_mul C)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    dsimp [g]; rw [norm_mul, hexp_norm, one_mul]
    simpa [abs_of_nonpos hu, neg_neg] using hC u
  have hzero : ∫ u : ℝ, (g1 u + g2 u) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv (hg1_int.add hg2_int) htend_bot' htend_top
    simpa using h
  rw [integral_add hg1_int hg2_int] at hzero
  have hpull : ∫ u : ℝ, g1 u = (I * (t : ℂ)) * ∫ u : ℝ, g u := integral_const_mul _ _
  rw [hpull] at hzero
  linear_combination hzero

/-- Helper: every iterated derivative of a `ContDiff ℝ ∞` function is `ContDiff ℝ ∞`. -/
private theorem contDiff_infty_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → E} (hh : ContDiff ℝ ∞ h) (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k h) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  have heq : iteratedDeriv m (iteratedDeriv k h) = iteratedDeriv (m + k) h := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [heq]
  exact hh.differentiable_iteratedDeriv (m + k) (by exact_mod_cast ENat.natCast_lt_top (m + k))

/-- Iterated integration by parts for `mellin φ (σ + t * I)`. -/
private theorem pow_I_mul_mellin_eq {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (σ t : ℝ) (k : ℕ) :
    (I * (t : ℂ)) ^ k * mellin φ ((σ : ℂ) + (t : ℂ) * I) =
      (-1 : ℂ) ^ k * ∫ u : ℝ, Complex.exp ((t : ℂ) * (u : ℂ) * I) *
        iteratedDeriv k (fun v : ℝ ↦ ((Real.exp (σ * v) : ℝ) : ℂ) * φ (Real.exp v)) u := by
  let h : ℝ → ℂ := fun v ↦ ((Real.exp (σ * v) : ℝ) : ℂ) * φ (Real.exp v)
  have hh_smooth : ContDiff ℝ ∞ h :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id))).mul hφ.1
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    rw [mellin_eq_integral_exp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [h]
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_left_comm]
    have hbd_k : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv k h u‖ ≤ C * Real.exp (-|u|) := by
      obtain ⟨C, hC0, hC⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ σ σ 1 k
      exact ⟨C, hC0, fun u ↦ by simpa [h] using hC σ le_rfl le_rfl u⟩
    have hbd_k1 : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : ℝ,
        ‖deriv (iteratedDeriv k h) u‖ ≤ C' * Real.exp (-|u|) := by
      obtain ⟨C', hC'0, hC'⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ σ σ 1 (k + 1)
      exact ⟨C', hC'0, fun u ↦ by simpa [h, ← iteratedDeriv_succ] using hC' σ le_rfl le_rfl u⟩
    have hsm_k : ContDiff ℝ ∞ (iteratedDeriv k h) := contDiff_infty_iteratedDeriv hh_smooth k
    rw [mul_integral_exp_I_mul hsm_k hbd_k hbd_k1 t, ← iteratedDeriv_succ, pow_succ]
    ring

/-- **Uniform vertical-strip Schwartz decay**: for every `a b : ℝ` and `m : ℕ`, `mellin φ`
satisfies `‖mellin φ s‖ ≤ C / (1 + |s.im|) ^ m` uniformly on `a ≤ s.re ≤ b`. -/
theorem IsExpDecaySchwartzOnIoi.exists_strip_bound {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (a b : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin φ s‖ ≤ C / (1 + |s.im|) ^ m := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ a b 1 0
  obtain ⟨Cm, hCm0, hCm⟩ := exists_uniform_exp_mul_iteratedDeriv_bound hφ a b 1 m
  set J : ℝ := ∫ u : ℝ, Real.exp (-|u|)
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set B : ℝ := max (C₀ * J) (Cm * J)
  have hB0 : 0 ≤ B := le_trans (mul_nonneg hC₀0 hJ0) (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ m * B, by positivity, fun s hsa hsb ↦ ?_⟩
  have hbound_k : ∀ (k : ℕ) (Ck : ℝ), 0 ≤ Ck →
      (∀ u : ℝ, ‖iteratedDeriv k
          (fun v : ℝ ↦ ((Real.exp (s.re * v) : ℝ) : ℂ) * φ (Real.exp v)) u‖ ≤
          Ck * Real.exp (-|u|)) →
      |s.im| ^ k * ‖mellin φ s‖ ≤ Ck * J := by
    intro k Ck hCk0 hCk
    have hpow := pow_I_mul_mellin_eq hφ s.re s.im k
    rw [Complex.re_add_im s] at hpow
    have hnorm := congrArg norm hpow
    simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_neg, norm_one, one_pow] at hnorm
    rw [hnorm]
    calc ‖∫ u : ℝ, Complex.exp ((s.im : ℂ) * (u : ℂ) * I) *
            iteratedDeriv k (fun v : ℝ ↦ ((Real.exp (s.re * v) : ℝ) : ℂ) * φ (Real.exp v)) u‖
        ≤ ∫ u : ℝ, ‖Complex.exp ((s.im : ℂ) * (u : ℂ) * I) *
            iteratedDeriv k (fun v : ℝ ↦ ((Real.exp (s.re * v) : ℝ) : ℂ) * φ (Real.exp v)) u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, Ck * Real.exp (-|u|) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_exp_neg_abs.const_mul Ck) (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp, show ((s.im : ℂ) * (u : ℂ) * I).re = 0 by
            simp [Complex.mul_re], Real.exp_zero, one_mul]
          exact hCk u
      _ = Ck * J := integral_const_mul _ _
  have h0 : ‖mellin φ s‖ ≤ B := by
    have := hbound_k 0 C₀ hC₀0 (fun u ↦ by simpa using hC₀ s.re hsa hsb u)
    simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  have hm : |s.im| ^ m * ‖mellin φ s‖ ≤ B :=
    (hbound_k m Cm hCm0 (fun u ↦ by simpa using hCm s.re hsa hsb u)).trans (le_max_right _ _)
  have hden_pos : (0 : ℝ) < (1 + |s.im|) ^ m := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases ht : |s.im| ≤ 1
  · have h1 : (1 + |s.im|) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ‖mellin φ s‖ * (1 + |s.im|) ^ m
        ≤ B * (2 : ℝ) ^ m := mul_le_mul h0 h1 (by positivity) hB0
      _ = (2 : ℝ) ^ m * B := mul_comm _ _
  · push Not at ht
    have h1 : (1 + |s.im|) ^ m ≤ (2 * |s.im|) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ‖mellin φ s‖ * (1 + |s.im|) ^ m
        ≤ ‖mellin φ s‖ * (2 * |s.im|) ^ m := by gcongr
      _ = (2 : ℝ) ^ m * (|s.im| ^ m * ‖mellin φ s‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ m * B := by gcongr

/-! ### 5. Vertical integrability and Mellin inversion -/

/-- `mellin φ` is vertically integrable on every vertical line `Re s = σ`. -/
theorem IsExpDecaySchwartzOnIoi.verticalIntegrable_mellin {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (σ : ℝ) : VerticalIntegrable (mellin φ) σ := by
  obtain ⟨C, hC0, hC⟩ := hφ.exists_strip_bound σ σ 2
  have hcont : Continuous (fun t : ℝ ↦ mellin φ ((σ : ℂ) + (t : ℂ) * I)) :=
    hφ.differentiable_mellin.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hb := hC ((σ : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hb
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  exact hb.trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) hC0)

/-- Mellin inversion on every vertical line `Re s = σ` and every `x > 0`. -/
theorem IsExpDecaySchwartzOnIoi.mellinInv_mellin {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ)
    (σ : ℝ) {x : ℝ} (hx : 0 < x) : mellinInv σ (mellin φ) x = φ x :=
  mellinInv_mellin_eq σ φ hx (hφ.mellinConvergent (σ : ℂ)) (hφ.verticalIntegrable_mellin σ)
    (hφ.continuousAt_of_pos hx)

/-- Exact vertical-line Mellin inversion formula:
`(2π)⁻¹ ∫_ℝ Φ(a + it) x^{-(a + it)} dt = φ(x)` for `x > 0`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_mul_cpow_neg {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) =
      φ x := by
  have h := hφ.mellinInv_mellin a hx
  rw [mellinInv] at h
  have heq : (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) =
      ∫ t : ℝ, (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I)) • mellin φ ((a : ℂ) + (t : ℂ) * I) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [smul_eq_mul, mul_comm])
  rw [heq]
  simpa [Complex.real_smul, one_div] using h

/-- Exact reflected vertical-line Mellin inversion formula:
`(2π)⁻¹ ∫_ℝ Φ(1 - (a + it)) x^{-(a + it)} dt = x⁻¹ φ(x⁻¹)` for `x > 0`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_one_sub_mul_cpow_neg {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) * (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) =
      (x : ℂ)⁻¹ * φ x⁻¹ := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hinv := hφ.integral_mellin_mul_cpow_neg (1 - a) (inv_pos.mpr hx)
  have hneg : (∫ t : ℝ, mellin φ (1 - ((a : ℂ) + (t : ℂ) * I)) *
      (x : ℂ) ^ (-((a : ℂ) + (t : ℂ) * I))) =
      (x : ℂ)⁻¹ * ∫ u : ℝ, mellin φ (((1 - a : ℝ) : ℂ) + (u : ℂ) * I) *
        ((x⁻¹ : ℝ) : ℂ) ^ (-(((1 - a : ℝ) : ℂ) + (u : ℂ) * I)) := by
    rw [← integral_const_mul, ← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hs1 : 1 - ((a : ℂ) + ((-u : ℝ) : ℂ) * I) = ((1 - a : ℝ) : ℂ) + (u : ℂ) * I := by
      push_cast; ring
    have hpow : (x : ℂ) ^ (-((a : ℂ) + ((-u : ℝ) : ℂ) * I)) =
        (x : ℂ)⁻¹ * ((x⁻¹ : ℝ) : ℂ) ^ (-(((1 - a : ℝ) : ℂ) + (u : ℂ) * I)) := by
      have hxinv : ((x⁻¹ : ℝ) : ℂ) = Complex.exp (-(Real.log x : ℂ)) := by
        rw [Complex.ofReal_inv, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx]
      rw [Complex.ofReal_inv,
        Complex.cpow_def_of_ne_zero hx0,
        Complex.cpow_def_of_ne_zero (inv_ne_zero hx0),
        ← Complex.ofReal_log hx.le,
        ← Complex.ofReal_inv,
        ← Complex.ofReal_log (inv_pos.mpr hx).le,
        Real.log_inv, Complex.ofReal_neg, hxinv, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hs1, hpow]
    ring
  rw [hneg, mul_left_comm, hinv]

/-- Specialization of Mellin inversion at `x = 1`:
`(2π)⁻¹ ∫_ℝ Φ(a + it) dt = φ(1)`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_vertical {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, mellin φ ((a : ℂ) + (t : ℂ) * I)) = φ 1 := by
  simpa using hφ.integral_mellin_mul_cpow_neg a zero_lt_one

/-- Specialization of reflected Mellin inversion at `x = 1`:
`(2π)⁻¹ ∫_ℝ Φ(1 - (a + it)) dt = φ(1)`. -/
theorem IsExpDecaySchwartzOnIoi.integral_mellin_one_sub_vertical {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) (a : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, mellin φ (1 - ((a : ℂ) + (t : ℂ) * I))) = φ 1 := by
  simpa using hφ.integral_mellin_one_sub_mul_cpow_neg a zero_lt_one

/-! ### 6. Concrete non-vacuity witness: `gaussianLogSchwartz` -/

/-- The concrete log-Gaussian test function `x ↦ exp (-(log x) ^ 2)` on `(0, ∞)`. -/
def gaussianLogSchwartz (x : ℝ) : ℂ :=
  ((Real.exp (-(Real.log x) ^ 2) : ℝ) : ℂ)

theorem gaussianLogSchwartz_def (x : ℝ) :
    gaussianLogSchwartz x = ((Real.exp (-(Real.log x) ^ 2) : ℝ) : ℂ) :=
  rfl

@[simp]
theorem gaussianLogSchwartz_one : gaussianLogSchwartz 1 = 1 := by
  simp [gaussianLogSchwartz]

/-- Helper: `n`-th derivative of the real Gaussian `u ↦ exp (-u ^ 2)` is a polynomial times
`exp (-u ^ 2)`. -/
private theorem exists_poly_iteratedDeriv_exp_neg_sq (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ u : ℝ,
      iteratedDeriv n (fun v : ℝ ↦ Real.exp (-v ^ 2)) u = P.eval u * Real.exp (-u ^ 2) := by
  induction n with
  | zero =>
    exact ⟨1, fun u ↦ by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun v : ℝ ↦ Real.exp (-v ^ 2)) =
      fun v : ℝ ↦ P.eval v * Real.exp (-v ^ 2) from funext hP]
    have hP_hd : HasDerivAt (fun v : ℝ ↦ P.eval v) (P.derivative.eval u) u := P.hasDerivAt u
    have he_hd : HasDerivAt (fun v : ℝ ↦ Real.exp (-v ^ 2))
        (Real.exp (-u ^ 2) * (-2 * u)) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ -v ^ 2) (-2 * u) u := by
        simpa [pow_one] using (hasDerivAt_pow 2 u).fun_neg
      simpa using hsq.exp
    rw [(hP_hd.fun_mul he_hd).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

/-- Helper: iterated derivative commutes with `Complex.ofReal`. -/
private theorem iteratedDeriv_ofReal_comp (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ ((f v : ℝ) : ℂ)) u = ((iteratedDeriv n f u : ℝ) : ℂ) := by
  induction n generalizing u with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv n (fun v : ℝ ↦ ((f v : ℝ) : ℂ)) =
        fun v : ℝ ↦ ((iteratedDeriv n f v : ℝ) : ℂ) from funext fun v ↦ ih v]
    have hd : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) u) u :=
      (hf.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n) u).hasDerivAt
    exact hd.ofReal_comp.deriv

/-- Helper: `u ↦ |u| ^ k * exp (-u ^ 2 / 2)` is globally bounded on `ℝ`. -/
private theorem exists_bound_abs_pow_mul_exp_neg_half_sq (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ^ k * Real.exp (-(u ^ 2) / 2) ≤ C := by
  have h1 : ∀ u : ℝ, (|u| ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (|u| ^ 2 / 2) := fun u ↦ by
    have h := Real.pow_div_factorial_le_exp (|u| ^ 2 / 2) (by positivity) k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hfac).mp h |>.trans_eq (mul_comm _ _)
  refine ⟨max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)), by positivity, fun u ↦ ?_⟩
  by_cases hu : |u| ≤ 1
  · have hpow : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hexp : Real.exp (-(u ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    calc |u| ^ k * Real.exp (-(u ^ 2) / 2) ≤ 1 * 1 :=
          mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)) := le_max_left _ _
  · push Not at hu
    have hsq : |u| ≤ |u| ^ 2 := by nlinarith
    have hpow : |u| ^ k ≤ (|u| ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg u) hsq k
    have hrew : (|u| ^ 2) ^ k = (2 : ℝ) ^ k * (|u| ^ 2 / 2) ^ k := by
      rw [← mul_pow]; congr 1; ring
    have hexp_cancel : Real.exp (|u| ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) = 1 := by
      rw [sq_abs, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpow_le : |u| ^ k ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (|u| ^ 2 / 2)) :=
      hpow.trans (by rw [hrew]; exact mul_le_mul_of_nonneg_left (h1 u) (by positivity))
    calc |u| ^ k * Real.exp (-(u ^ 2) / 2)
        ≤ ((2 : ℝ) ^ k * ((k.factorial : ℝ) * Real.exp (|u| ^ 2 / 2))) *
            Real.exp (-(u ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) *
            (Real.exp (|u| ^ 2 / 2) * Real.exp (-(u ^ 2) / 2)) := by ring
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by rw [hexp_cancel, mul_one]
      _ ≤ max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)) := le_max_right _ _

/-- `gaussianLogSchwartz` is a concrete non-degenerate inhabitant of `IsExpDecaySchwartzOnIoi`. -/
theorem isExpDecaySchwartzOnIoi_gaussianLogSchwartz :
    IsExpDecaySchwartzOnIoi gaussianLogSchwartz := by
  have heq : (fun u : ℝ ↦ gaussianLogSchwartz (Real.exp u)) =
      fun u : ℝ ↦ ((Real.exp (-u ^ 2) : ℝ) : ℂ) := by
    funext u; simp [gaussianLogSchwartz]
  have hreal_smooth : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (-u ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_id.pow 2).neg
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Complex.ofRealCLM.contDiff.comp hreal_smooth
  · intro R n
    rw [heq]
    obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_exp_neg_sq n
    have hcoeff : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ u : ℝ,
        |u| ^ k * Real.exp (-(u ^ 2) / 2) ≤ Ck :=
      fun k ↦ exists_bound_abs_pow_mul_exp_neg_half_sq k
    choose Ck hCk0 hCk using hcoeff
    refine ⟨Real.exp (R ^ 2 / 2) * ∑ k ∈ Finset.range (P.natDegree + 1),
        |P.coeff k| * Ck k, fun u ↦ ?_⟩
    rw [iteratedDeriv_ofReal_comp _ hreal_smooth n u, Complex.norm_real, Real.norm_eq_abs, hP u,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsplit_exp : Real.exp (R * |u|) * Real.exp (-u ^ 2) ≤
        Real.exp (R ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (|u| - R) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq
      linarith
    have hP_le : |P.eval u| ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u| ^ k := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_pow]
    calc Real.exp (R * |u|) * (|P.eval u| * Real.exp (-u ^ 2))
        = |P.eval u| * (Real.exp (R * |u|) * Real.exp (-u ^ 2)) := by ring
      _ ≤ (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * |u| ^ k) *
            (Real.exp (R ^ 2 / 2) * Real.exp (-(u ^ 2) / 2)) :=
          mul_le_mul hP_le hsplit_exp (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = Real.exp (R ^ 2 / 2) *
            ∑ k ∈ Finset.range (P.natDegree + 1),
              |P.coeff k| * (|u| ^ k * Real.exp (-(u ^ 2) / 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ ≤ Real.exp (R ^ 2 / 2) *
            ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * Ck k := by
          gcongr with k _
          exact hCk k u

/-- Exact closed-form Mellin transform of `gaussianLogSchwartz`:
`mellin gaussianLogSchwartz s = √π * exp (s ^ 2 / 4)`. -/
theorem mellin_gaussianLogSchwartz (s : ℂ) :
    mellin gaussianLogSchwartz s = (Real.sqrt Real.pi : ℂ) * Complex.exp (s ^ 2 / 4) := by
  rw [mellin_eq_integral_exp]
  have hrew : (fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) * gaussianLogSchwartz (Real.exp u)) =
      fun u : ℝ ↦ Complex.exp ((-1 : ℂ) * (u : ℂ) ^ 2 + s * (u : ℂ) + 0) := by
    funext u
    simp only [gaussianLogSchwartz, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, integral_cexp_quadratic (b := -1) (by simp) s 0]
  have hsqrt : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [hsqrt]
  congr 2
  ring

end TauCeti.LFunctions

end
