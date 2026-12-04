/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.CauchyKernel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Weierstrass Polynomials, Smoothed Inversion, and Polynomial-in-`n` Smooth Bounds

This module provides the foundational analytic machinery for Nirenberg's smoothed Cauchy–Pompeiu
division argument:

1. Monic Weierstrass polynomials `MalgrangeDivision.weierstrassPoly` and
   `MalgrangeDivision.weierstrassPolyReal` over $\mathbb{C}$ and $\mathbb{R}$.
2. Polynomial-in-`(1 + |n|)` global smooth derivative estimates (`MalgrangeDivision.PolySmoothBound`
   and `MalgrangeDivision.PolySmoothBoundOn`), closed under sums, products, linear and nonlinear
   compositions, directional Fr\'echet derivatives, compact parametric integrals, and truncated
   Cauchy–kernel convolutions.
3. Smooth cutoff helpers (`MalgrangeDivision.smoothStep`, `MalgrangeDivision.safeInv`,
   `MalgrangeDivision.clampVec`) with uniform polynomial-in-`(1 + |n|)` $C^m$ bounds.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.weierstrassPoly`, `MalgrangeDivision.weierstrassPolyReal`,
  `MalgrangeDivision.weierstrassPoly_ofReal`: complex and real monic Weierstrass polynomials.
* `MalgrangeDivision.PolySmoothBound`, `MalgrangeDivision.PolySmoothBoundOn`,
  `MalgrangeDivision.polySmoothBound_integral_cauchy`: global and compact-parameter smooth families
  with $O((1 + |n|)^p)$ derivative bounds.
* `MalgrangeDivision.smoothStep`, `MalgrangeDivision.safeInv`, `MalgrangeDivision.clampVec`,
  `MalgrangeDivision.polySmoothBound_safeInv`: smooth cutoffs, smoothed complex inversion, and
  radial vector clamping.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Real Topology

namespace MalgrangeDivision

/-! ### 1. Weierstrass Polynomials -/

/-- The monic complex polynomial `z ^ k + ∑ j : Fin k, (a j : ℂ) * z ^ (j : ℕ)` with real
coefficients `a : Fin k → ℝ`. -/
def weierstrassPoly (k : ℕ) (z : ℂ) (a : Fin k → ℝ) : ℂ :=
  z ^ k + ∑ j : Fin k, (a j : ℂ) * z ^ (j : ℕ)

/-- Definitional evaluation formula for `MalgrangeDivision.weierstrassPoly`. -/
@[simp, grind =]
theorem weierstrassPoly_apply (k : ℕ) (z : ℂ) (a : Fin k → ℝ) :
    weierstrassPoly k z a = z ^ k + ∑ j : Fin k, (a j : ℂ) * z ^ (j : ℕ) := by
  unfold weierstrassPoly
  rfl

/-- The monic real polynomial `t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ)` with coefficients
`a : Fin k → ℝ`. -/
def weierstrassPolyReal (k : ℕ) (t : ℝ) (a : Fin k → ℝ) : ℝ :=
  t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ)

/-- Definitional evaluation formula for `MalgrangeDivision.weierstrassPolyReal`. -/
@[simp, grind =]
theorem weierstrassPolyReal_apply (k : ℕ) (t : ℝ) (a : Fin k → ℝ) :
    weierstrassPolyReal k t a = t ^ k + ∑ j : Fin k, a j * t ^ (j : ℕ) := by
  unfold weierstrassPolyReal
  rfl

/-- Evaluating `weierstrassPoly` at a real point `(t : ℂ)` casts `weierstrassPolyReal`. -/
theorem weierstrassPoly_ofReal (k : ℕ) (t : ℝ) (a : Fin k → ℝ) :
    weierstrassPoly k (t : ℂ) a = (weierstrassPolyReal k t a : ℂ) := by
  simp

/-! ### 2. Polynomial-in-`(1 + |n|)` Smoothness Bounds and Parametric Integrals -/

private lemma one_le_scale (n : ℤ) : (1 : ℝ) ≤ 1 + |(n : ℝ)| := by
  linarith [abs_nonneg (n : ℝ)]

private lemma scale_pos (n : ℤ) : (0 : ℝ) < 1 + |(n : ℝ)| :=
  lt_of_lt_of_le zero_lt_one (one_le_scale n)

/-- Predicate stating that a family `f : ℤ → E → F` is globally $C^\infty$ for every `n : ℤ` and
satisfies uniform derivative bounds `‖iteratedFDeriv ℝ d (f n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p` for
all `d ≤ m` and `x : E`. -/
def PolySmoothBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℤ → E → F) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n)) ∧
    ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n : ℤ, ∀ d ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ d (f n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p

/-- Definitional unfolding of `MalgrangeDivision.PolySmoothBound`. -/
theorem polySmoothBound_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℤ → E → F) :
    PolySmoothBound f ↔
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
        ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
          ∀ n : ℤ, ∀ d ≤ m, ∀ x : E,
            ‖iteratedFDeriv ℝ d (f n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p :=
  Iff.rfl

/-- Parameterized family `F : ℤ → P → E → G` that is jointly $C^\infty$ in `(p, x)` and satisfies
uniform polynomial-in-`(1 + |n|)` `E`-derivative bounds for all parameters `z ∈ K`. -/
def PolySmoothBoundOn {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Set P) (F : ℤ → P → E → G) : Prop :=
  (∀ n, ContDiff ℝ ∞ (fun q : P × E ↦ F n q.1 q.2)) ∧
    ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n : ℤ, ∀ z ∈ K, ∀ d ≤ m, ∀ x : E,
        ‖iteratedFDeriv ℝ d (F n z) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p

/-- Definitional unfolding of `MalgrangeDivision.PolySmoothBoundOn`. -/
theorem polySmoothBoundOn_def {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Set P) (F : ℤ → P → E → G) :
    PolySmoothBoundOn K F ↔
      (∀ n, ContDiff ℝ ∞ (fun q : P × E ↦ F n q.1 q.2)) ∧
        ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
          ∀ n : ℤ, ∀ z ∈ K, ∀ d ≤ m, ∀ x : E,
            ‖iteratedFDeriv ℝ d (F n z) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p :=
  Iff.rfl

/-- An `n`-independent $C^\infty$ function with uniformly bounded derivatives of all orders
satisfies `PolySmoothBound`. -/
theorem polySmoothBound_of_const_bounded {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₀ : E → F}
    (hf₀ : ContDiff ℝ ∞ f₀)
    (hb : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ d ≤ m, ∀ x : E,
      ‖iteratedFDeriv ℝ d f₀ x‖ ≤ C) :
    PolySmoothBound (fun _ ↦ f₀) := by
  refine ⟨fun _ ↦ hf₀, fun m ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hb m
  exact ⟨0, C, hC0, fun n d hd x ↦ by simpa using hC d hd x⟩

/-- An `n`-independent $C^\infty$, compactly supported map on a normed space satisfies
`PolySmoothBound`. -/
theorem polySmoothBound_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ : E → F} (hf₀ : ContDiff ℝ ∞ f₀) (hs : HasCompactSupport f₀) :
    PolySmoothBound (fun _ ↦ f₀) :=
  polySmoothBound_of_const_bounded hf₀ fun m ↦
    hs.exists_bound_iteratedFDeriv_of_contDiff (hf₀.of_le (by simp))

/-- A spatially constant sequence `fun n _ ↦ c n` with polynomial-in-`(1 + |n|)` norm growth
satisfies `PolySmoothBound`. -/
theorem polySmoothBound_const_fun {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℤ → F}
    (hc : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n, ‖c n‖ ≤ C * (1 + |(n : ℝ)|) ^ p) :
    PolySmoothBound (fun n (_ : E) ↦ c n) := by
  refine ⟨fun _ ↦ contDiff_const, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hc
  refine ⟨p, C, hC0, fun n d _ x ↦ ?_⟩
  cases d with
  | zero => simpa [norm_iteratedFDeriv_zero] using hC n
  | succ d =>
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC0 (pow_nonneg (scale_pos n).le _)

/-- Promoting a parameter-independent `PolySmoothBound` family to `PolySmoothBoundOn K`. -/
theorem polySmoothBound_to_on {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Set P) {f : ℤ → E → G} (hf : PolySmoothBound f) :
    PolySmoothBoundOn K (fun n (_ : P) x ↦ f n x) := by
  refine ⟨fun n ↦ (hf.1 n).comp contDiff_snd, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 m
  exact ⟨p, C, hC0, fun n _ _ d hd x ↦ hC n d hd x⟩

/-- Closure of `PolySmoothBoundOn` under pointwise addition. -/
theorem polySmoothBoundOn_add {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} {F₁ F₂ : ℤ → P → E → G}
    (h₁ : PolySmoothBoundOn K F₁) (h₂ : PolySmoothBoundOn K F₂) :
    PolySmoothBoundOn K (fun n z x ↦ F₁ n z x + F₂ n z x) := by
  refine ⟨fun n ↦ (h₁.1 n).add (h₂.1 n), fun m ↦ ?_⟩
  obtain ⟨p₁, C₁, hC₁0, hC₁⟩ := h₁.2 m
  obtain ⟨p₂, C₂, hC₂0, hC₂⟩ := h₂.2 m
  refine ⟨max p₁ p₂, C₁ + C₂, add_nonneg hC₁0 hC₂0, fun n z hz d hd x ↦ ?_⟩
  have hc₁ : ContDiffAt ℝ d (F₁ n z) x :=
    ((h₁.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp) |>.contDiffAt
  have hc₂ : ContDiffAt ℝ d (F₂ n z) x :=
    ((h₂.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp) |>.contDiffAt
  have hS : (1 : ℝ) ≤ 1 + |(n : ℝ)| := one_le_scale n
  dsimp only
  rw [show (fun x' ↦ F₁ n z x' + F₂ n z x') = F₁ n z + F₂ n z from rfl,
    iteratedFDeriv_add_apply hc₁ hc₂]
  calc ‖iteratedFDeriv ℝ d (F₁ n z) x + iteratedFDeriv ℝ d (F₂ n z) x‖
      ≤ ‖iteratedFDeriv ℝ d (F₁ n z) x‖ + ‖iteratedFDeriv ℝ d (F₂ n z) x‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + |(n : ℝ)|) ^ p₁ + C₂ * (1 + |(n : ℝ)|) ^ p₂ :=
        add_le_add (hC₁ n z hz d hd x) (hC₂ n z hz d hd x)
    _ ≤ C₁ * (1 + |(n : ℝ)|) ^ max p₁ p₂ + C₂ * (1 + |(n : ℝ)|) ^ max p₁ p₂ := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (le_max_left _ _)) hC₁0)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (le_max_right _ _)) hC₂0)
    _ = (C₁ + C₂) * (1 + |(n : ℝ)|) ^ max p₁ p₂ := by ring

/-- Closure of `PolySmoothBoundOn` under scalar multiplication by a scalar `PolySmoothBoundOn`
family. -/
theorem polySmoothBoundOn_smul {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} {F₁ : ℤ → P → E → ℝ} {F₂ : ℤ → P → E → G}
    (h₁ : PolySmoothBoundOn K F₁) (h₂ : PolySmoothBoundOn K F₂) :
    PolySmoothBoundOn K (fun n z x ↦ F₁ n z x • F₂ n z x) := by
  refine ⟨fun n ↦ (h₁.1 n).smul (h₂.1 n), fun m ↦ ?_⟩
  obtain ⟨p₁, C₁, hC₁0, hC₁⟩ := h₁.2 m
  obtain ⟨p₂, C₂, hC₂0, hC₂⟩ := h₂.2 m
  refine ⟨p₁ + p₂, 2 ^ m * (C₁ * C₂), by positivity, fun n z hz d hd x ↦ ?_⟩
  have hc₁ : ContDiff ℝ m (F₁ n z) :=
    ((h₁.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hc₂ : ContDiff ℝ m (F₂ n z) :=
    ((h₂.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hle := ContinuousLinearMap.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
    (ContinuousLinearMap.lsmul ℝ ℝ (E := G)) ContinuousLinearMap.opNorm_lsmul_le hc₁ hc₂
    (fun i hi x' ↦ hC₁ n z hz i hi x')
    (fun i hi x' ↦ hC₂ n z hz i hi x') hd x
  refine hle.trans ?_
  have hSn : 0 ≤ 1 + |(n : ℝ)| := (scale_pos n).le
  have h2 : (2 : ℝ) ^ d ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hd
  rw [pow_add]
  calc 2 ^ d * (C₁ * (1 + |(n : ℝ)|) ^ p₁ * (C₂ * (1 + |(n : ℝ)|) ^ p₂))
      ≤ 2 ^ m * (C₁ * (1 + |(n : ℝ)|) ^ p₁ * (C₂ * (1 + |(n : ℝ)|) ^ p₂)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 ^ m * (C₁ * C₂) * ((1 + |(n : ℝ)|) ^ p₁ * (1 + |(n : ℝ)|) ^ p₂) := by ring

/-- Closure of `PolySmoothBoundOn` under pointwise subtraction. -/
theorem polySmoothBoundOn_sub {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} {F₁ F₂ : ℤ → P → E → G}
    (h₁ : PolySmoothBoundOn K F₁) (h₂ : PolySmoothBoundOn K F₂) :
    PolySmoothBoundOn K (fun n z x ↦ F₁ n z x - F₂ n z x) := by
  have hneg : PolySmoothBoundOn K (fun n z x ↦ (-1 : ℝ) • F₂ n z x) :=
    polySmoothBoundOn_smul (polySmoothBound_to_on K (polySmoothBound_const_fun
      (E := E) (c := fun _ ↦ (-1 : ℝ)) ⟨0, 1, zero_le_one, fun _ ↦ by norm_num⟩)) h₂
  simpa only [sub_eq_add_neg, neg_one_smul] using polySmoothBoundOn_add h₁ hneg

/-- Closure of `PolySmoothBoundOn` under finite sums. -/
theorem polySmoothBoundOn_sum {ι P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (s : Finset ι) {K : Set P} {F : ι → ℤ → P → E → G}
    (hF : ∀ i ∈ s, PolySmoothBoundOn K (F i)) :
    PolySmoothBoundOn K (fun n z x ↦ ∑ i ∈ s, F i n z x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using polySmoothBound_to_on K
      (polySmoothBound_const_fun (E := E) (c := fun _ ↦ (0 : G)) ⟨0, 0, le_rfl, fun _ ↦ by simp⟩)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using polySmoothBoundOn_add
      (hF i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Closure of `PolySmoothBoundOn` under pointwise multiplication in a normed algebra. -/
theorem polySmoothBoundOn_mul {P E A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    {K : Set P} {F₁ F₂ : ℤ → P → E → A}
    (h₁ : PolySmoothBoundOn K F₁) (h₂ : PolySmoothBoundOn K F₂) :
    PolySmoothBoundOn K (fun n z x ↦ F₁ n z x * F₂ n z x) := by
  refine ⟨fun n ↦ (h₁.1 n).mul (h₂.1 n), fun m ↦ ?_⟩
  obtain ⟨p₁, C₁, hC₁0, hC₁⟩ := h₁.2 m
  obtain ⟨p₂, C₂, hC₂0, hC₂⟩ := h₂.2 m
  refine ⟨p₁ + p₂, 2 ^ m * (C₁ * C₂), by positivity, fun n z hz d hd x ↦ ?_⟩
  have hSn : 0 ≤ 1 + |(n : ℝ)| := (scale_pos n).le
  have hc₁ : ContDiff ℝ m (F₁ n z) :=
    ((h₁.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hc₂ : ContDiff ℝ m (F₂ n z) :=
    ((h₂.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := m) hc₁ hc₂ x (by exact_mod_cast hd)
  refine hle.trans ?_
  calc ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (F₁ n z) x‖ *
        ‖iteratedFDeriv ℝ (d - i) (F₂ n z) x‖
      ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * (C₁ * (1 + |(n : ℝ)|) ^ p₁) *
          (C₂ * (1 + |(n : ℝ)|) ^ p₂) := Finset.sum_le_sum fun i hi ↦ by
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hC₁ n z hz i (hid.trans hd) x)
          (Nat.cast_nonneg _)) (hC₂ n z hz (d - i) ((Nat.sub_le d i).trans hd) x)
          (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ)) *
          (C₁ * C₂ * (1 + |(n : ℝ)|) ^ (p₁ + p₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]; ring
    _ ≤ 2 ^ m * (C₁ * C₂) * (1 + |(n : ℝ)|) ^ (p₁ + p₂) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd)
          (by positivity)).trans_eq (by ring)

/-- Embedding real-valued `PolySmoothBoundOn` families into `ℂ`. -/
theorem polySmoothBoundOn_ofReal {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set P} {F : ℤ → P → E → ℝ}
    (hF : PolySmoothBoundOn K F) :
    PolySmoothBoundOn K (fun n z x ↦ (F n z x : ℂ)) := by
  refine ⟨fun n ↦ Complex.ofRealCLM.contDiff.comp (hF.1 n), fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hF.2 m
  refine ⟨p, C, hC0, fun n z hz d hd x ↦ ?_⟩
  have hc : ContDiffAt ℝ d (F n z) x :=
    ((hF.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp) |>.contDiffAt
  have hnorm : ‖iteratedFDeriv ℝ d (fun x' ↦ (F n z x' : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ d (F n z) x‖ := by
    change ‖iteratedFDeriv ℝ d (Complex.ofRealLI ∘ F n z) x‖ = ‖iteratedFDeriv ℝ d (F n z) x‖
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc le_rfl
  rw [hnorm]
  exact hC n z hz d hd x

/-- Converting a constant-parameter `PolySmoothBoundOn Set.univ` to `PolySmoothBound`. -/
theorem polySmoothBound_of_on_univ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℤ → E → G}
    (hf : PolySmoothBoundOn (Set.univ : Set ℝ) (fun n _ x ↦ f n x)) :
    PolySmoothBound f := by
  refine ⟨fun n ↦ (hf.1 n).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id), fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 m
  exact ⟨p, C, hC0, fun n d hd x ↦ hC n 0 (Set.mem_univ _) d hd x⟩

/-- Closure of `PolySmoothBound` under pointwise addition. -/
theorem polySmoothBound_add {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ f₂ : ℤ → E → G}
    (h₁ : PolySmoothBound f₁) (h₂ : PolySmoothBound f₂) :
    PolySmoothBound (fun n x ↦ f₁ n x + f₂ n x) :=
  polySmoothBound_of_on_univ (polySmoothBoundOn_add (polySmoothBound_to_on _ h₁)
    (polySmoothBound_to_on _ h₂))

/-- Closure of `PolySmoothBound` under pointwise multiplication. -/
theorem polySmoothBound_mul {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {f₁ f₂ : ℤ → E → A}
    (h₁ : PolySmoothBound f₁) (h₂ : PolySmoothBound f₂) :
    PolySmoothBound (fun n x ↦ f₁ n x * f₂ n x) :=
  polySmoothBound_of_on_univ (polySmoothBoundOn_mul (polySmoothBound_to_on _ h₁)
    (polySmoothBound_to_on _ h₂))

/-- Closure of `PolySmoothBound` under scalar multiplication. -/
theorem polySmoothBound_smul {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ : ℤ → E → ℝ} {f₂ : ℤ → E → G}
    (h₁ : PolySmoothBound f₁) (h₂ : PolySmoothBound f₂) :
    PolySmoothBound (fun n x ↦ f₁ n x • f₂ n x) :=
  polySmoothBound_of_on_univ (polySmoothBoundOn_smul (polySmoothBound_to_on _ h₁)
    (polySmoothBound_to_on _ h₂))

/-- Embedding real-valued `PolySmoothBound` families into `ℂ`. -/
theorem polySmoothBound_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℤ → E → ℝ} (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ (f n x : ℂ)) :=
  polySmoothBound_of_on_univ (polySmoothBoundOn_ofReal (polySmoothBound_to_on _ hf))

/-- Closure of `PolySmoothBound` under natural-number powers in a normed commutative algebra. -/
theorem polySmoothBound_pow {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormedAlgebra ℝ A] {f : ℤ → E → A} (hf : PolySmoothBound f) (d : ℕ) :
    PolySmoothBound (fun n x ↦ f n x ^ d) := by
  induction d with
  | zero =>
    simpa using polySmoothBound_const_fun (E := E) (c := fun _ ↦ (1 : A))
      ⟨0, ‖(1 : A)‖, norm_nonneg _, fun _ ↦ by simp⟩
  | succ d ih =>
    simpa only [pow_succ] using polySmoothBound_mul ih hf

/-- Postcomposition of a `PolySmoothBound` family by a continuous linear map. -/
theorem polySmoothBound_left_clm {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] (L : G₁ →L[ℝ] G₂) {f : ℤ → E → G₁} (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ L (f n x)) := by
  refine ⟨fun n ↦ L.contDiff.comp (hf.1 n), fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 m
  refine ⟨p, ‖L‖ * C, mul_nonneg (norm_nonneg L) hC0, fun n d hd x ↦ ?_⟩
  have hc : ContDiffAt ℝ d (f n) x := ((hf.1 n).of_le (by simp)).contDiffAt
  have heq : iteratedFDeriv ℝ d (fun x' ↦ L (f n x')) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ d (f n) x) :=
    L.iteratedFDeriv_comp_left hc le_rfl
  dsimp only
  rw [heq]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (hC n d hd x) (norm_nonneg L)).trans_eq (by ring))

/-- Pairing two `PolySmoothBound` families into a product space. -/
theorem polySmoothBound_prodMk {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂]
    [NormedSpace ℝ G₂] {f₁ : ℤ → E → G₁} {f₂ : ℤ → E → G₂}
    (h₁ : PolySmoothBound f₁) (h₂ : PolySmoothBound f₂) :
    PolySmoothBound (fun n x ↦ (f₁ n x, f₂ n x)) := by
  have hL := polySmoothBound_left_clm (ContinuousLinearMap.inl ℝ G₁ G₂) h₁
  have hR := polySmoothBound_left_clm (ContinuousLinearMap.inr ℝ G₁ G₂) h₂
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add] using polySmoothBound_add hL hR

/-- Precomposition of a `PolySmoothBound` family by a continuous linear map. -/
theorem polySmoothBound_comp_clm {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E₁ →L[ℝ] E₂) {f : ℤ → E₂ → G} (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ f n (L x)) := by
  refine ⟨fun n ↦ (hf.1 n).comp L.contDiff, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 m
  refine ⟨p, C * (max 1 ‖L‖) ^ m, by positivity, fun n d hd x ↦ ?_⟩
  have hle := L.norm_iteratedFDeriv_comp_right_le (hf.1 n) x (i := d) (by simp)
  have hL : ‖L‖ ^ d ≤ (max 1 ‖L‖) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg L) (le_max_right 1 ‖L‖) d).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖L‖) hd)
  exact hle.trans ((mul_le_mul (hC n d hd (L x)) hL (pow_nonneg (norm_nonneg L) d)
    (by positivity)).trans_eq (by ring))

/-- Precomposition of a `PolySmoothBound` family by a continuous linear map plus a translation. -/
theorem polySmoothBound_comp_affine_clm {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : E₁ →L[ℝ] E₂) (b : ℤ → E₂) {f : ℤ → E₂ → G}
    (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ f n (L x + b n)) := by
  have hshift : PolySmoothBound (fun n y ↦ f n (y + b n)) := by
    refine ⟨fun n ↦ (hf.1 n).comp (contDiff_id.add contDiff_const), fun m ↦ ?_⟩
    obtain ⟨p, C, hC0, hC⟩ := hf.2 m
    exact ⟨p, C, hC0, fun n d hd y ↦ by
      rw [iteratedFDeriv_comp_add_right]
      exact hC n d hd (y + b n)⟩
  exact polySmoothBound_comp_clm L hshift

/-- Precomposition of a `PolySmoothBound` family by `x ↦ a n • x + b n` where `a n` grows
polynomially in `1 + |(n : ℝ)|`. -/
theorem polySmoothBound_comp_const_smul_add {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℤ → ℝ} (ha : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n, |a n| ≤ C * (1 + |(n : ℝ)|) ^ p)
    (b : ℤ → E) {f : ℤ → E → G} (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ f n (a n • x + b n)) := by
  refine ⟨fun n ↦ (hf.1 n).comp ((contDiff_const.smul contDiff_id).add contDiff_const),
    fun m ↦ ?_⟩
  obtain ⟨pa, Ca, hCa0, ha_bd⟩ := ha
  obtain ⟨pf, Cf, hCf0, hf_bd⟩ := hf.2 m
  refine ⟨pa * m + pf, (max 1 Ca) ^ m * Cf, by positivity, fun n d hd x ↦ ?_⟩
  have hcd : ContDiff ℝ d (fun y ↦ f n (y + b n)) :=
    ((hf.1 n).comp (contDiff_id.add contDiff_const)).of_le (by simp)
  dsimp only
  rw [show (fun y ↦ f n (a n • y + b n)) = fun y ↦ (fun w ↦ f n (w + b n)) (a n • y) from rfl,
    iteratedFDeriv_comp_const_smul (a n) hcd, norm_smul, norm_pow, Real.norm_eq_abs,
    iteratedFDeriv_comp_add_right]
  have hSn : 0 ≤ 1 + |(n : ℝ)| := (scale_pos n).le
  have ha1 : |a n| ≤ max 1 Ca * (1 + |(n : ℝ)|) ^ pa :=
    (ha_bd n).trans (mul_le_mul_of_nonneg_right (le_max_right 1 Ca) (pow_nonneg hSn _))
  have hm1 : 1 ≤ max 1 Ca * (1 + |(n : ℝ)|) ^ pa :=
    one_le_mul_of_one_le_of_one_le (le_max_left 1 Ca) (one_le_pow₀ (one_le_scale n))
  have hpow : |a n| ^ d ≤ (max 1 Ca * (1 + |(n : ℝ)|) ^ pa) ^ m :=
    (pow_le_pow_left₀ (abs_nonneg _) ha1 d).trans (pow_le_pow_right₀ hm1 hd)
  calc |a n| ^ d * ‖iteratedFDeriv ℝ d (f n) (a n • x + b n)‖
      ≤ (max 1 Ca * (1 + |(n : ℝ)|) ^ pa) ^ m * (Cf * (1 + |(n : ℝ)|) ^ pf) :=
        mul_le_mul hpow (hf_bd n d hd (a n • x + b n)) (norm_nonneg _) (by positivity)
    _ = (max 1 Ca) ^ m * Cf * (1 + |(n : ℝ)|) ^ (pa * m + pf) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring

/-- Nonlinear composition of a `PolySmoothBound` map with a `PolySmoothBoundOn` inner map. -/
theorem polySmoothBoundOn_comp_polySmoothBound {P E U V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set P} {g : ℤ → U → V} {F : ℤ → P → E → U}
    (hg : PolySmoothBound g) (hF : PolySmoothBoundOn K F) :
    PolySmoothBoundOn K (fun n z x ↦ g n (F n z x)) := by
  refine ⟨fun n ↦ (hg.1 n).comp (hF.1 n), fun m ↦ ?_⟩
  obtain ⟨pg, Cg, hCg0, hg_bd⟩ := hg.2 m
  obtain ⟨pF, CF, hCF0, hF_bd⟩ := hF.2 m
  refine ⟨pg + pF * m, (m.factorial : ℝ) * Cg * (max 1 CF) ^ m, by positivity,
    fun n z hz d hd x ↦ ?_⟩
  have hSn : 0 ≤ 1 + |(n : ℝ)| := (scale_pos n).le
  have hg_cd : ContDiff ℝ d (g n) := (hg.1 n).of_le (by simp)
  have hF_cd : ContDiff ℝ d (F n z) :=
    ((hF.1 n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  set D : ℝ := max 1 CF * (1 + |(n : ℝ)|) ^ pF
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left 1 CF)
    (one_le_pow₀ (one_le_scale n))
  have hle := norm_iteratedFDeriv_comp_le hg_cd hF_cd le_rfl x
    (C := Cg * (1 + |(n : ℝ)|) ^ pg) (D := D)
    (fun i hi ↦ hg_bd n i (hi.trans hd) (F n z x))
    (fun i _ hid ↦ (hF_bd n z hz i (hid.trans hd) x).trans <|
      (mul_le_mul_of_nonneg_right (le_max_right 1 CF) (pow_nonneg hSn _)).trans
        (le_self_pow₀ hD1 (by omega)))
  refine hle.trans ?_
  have hfac : (d.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hd
  have hDp : D ^ d ≤ D ^ m := pow_le_pow_right₀ hD1 hd
  calc (d.factorial : ℝ) * (Cg * (1 + |(n : ℝ)|) ^ pg) * D ^ d
      ≤ (m.factorial : ℝ) * (Cg * (1 + |(n : ℝ)|) ^ pg) * D ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hDp (by positivity)
          (by positivity)
    _ = (m.factorial : ℝ) * Cg * (max 1 CF) ^ m * (1 + |(n : ℝ)|) ^ (pg + pF * m) := by
        simp only [D, mul_pow, ← pow_mul, pow_add]; ring

/-- Nonlinear composition of two `PolySmoothBound` families. -/
theorem polySmoothBound_comp {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℤ → U → V} {f : ℤ → E → U} (hg : PolySmoothBound g) (hf : PolySmoothBound f) :
    PolySmoothBound (fun n x ↦ g n (f n x)) :=
  polySmoothBound_of_on_univ
    (polySmoothBoundOn_comp_polySmoothBound hg (polySmoothBound_to_on Set.univ hf))

/-- Closure of `PolySmoothBound` under directional Fr\'echet differentiation along a fixed vector
`v : E`. -/
theorem polySmoothBound_fderiv_apply {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℤ → E → G}
    (hf : PolySmoothBound f) (v : E) :
    PolySmoothBound (fun n x ↦ fderiv ℝ (f n) x v) := by
  refine ⟨fun n ↦ ((hf.1 n).fderiv_right (by simp)).clm_apply contDiff_const, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 (m + 1)
  refine ⟨p, C * ‖v‖, by positivity, fun n d hd x ↦ ?_⟩
  have hle := (hf.1 n).norm_iteratedFDeriv_fderiv_apply_le (i := d) (by simp) v x
  exact hle.trans ((mul_le_mul_of_nonneg_right (hC n (d + 1) (by omega) x) (norm_nonneg v)).trans_eq
    (by ring))

/-- Extracting a `PolySmoothBoundOn` family in the second factor from a `PolySmoothBound` map on
a product `P × E`. -/
theorem polySmoothBoundOn_of_prod {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Set P) {f : ℤ → P × E → G} (hf : PolySmoothBound f) :
    PolySmoothBoundOn K (fun n p x ↦ f n (p, x)) := by
  refine ⟨hf.1, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hf.2 m
  exact ⟨p, C, hC0, fun n z _ d hd x ↦
    ((hf.1 n).contDiffAt.norm_iteratedFDeriv_prod_right_le d (by simp)).trans
      (hC n d hd (z, x))⟩

/-- Integration over a compact set `K` against a locally finite measure preserves
`PolySmoothBoundOn K`. -/
theorem polySmoothBoundOn_integral_compact {P E G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {F : ℤ → P → E → G} (hF : PolySmoothBoundOn K F) :
    PolySmoothBound (fun n x ↦ ∫ p in K, F n p x ∂μ) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := Measure.comap (Subtype.val : K → P) μ
  have hemb : MeasurableEmbedding (Subtype.val : K → P) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    have h1 : ν univ = (Measure.map (Subtype.val : K → P) ν) univ := by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
    rw [h1, map_comap_subtype_coe hK.measurableSet, Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have heq_set (H : P → G) : ∫ p in K, H p ∂μ = ∫ y : K, H (y : P) ∂ν := by
    rw [← map_comap_subtype_coe hK.measurableSet μ, hemb.integral_map]
  have hcomap (n : ℤ) : ContDiff ℝ ∞ (fun x ↦ ∫ p in K, F n p x ∂μ) ∧
      ∀ d x, iteratedFDeriv ℝ d (fun x' ↦ ∫ p in K, F n p x' ∂μ) x =
        ∫ p in K, iteratedFDeriv ℝ d (F n p) x ∂μ := by
    let f : K → E → G := fun y x ↦ F n (y : P) x
    have hf : ∀ y : K, ContDiffOn ℝ ∞ (f y) univ := fun y ↦
      ((hF.1 n).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hjets : ∀ d : ℕ, ContinuousOn (fun q : K × E ↦ iteratedFDeriv ℝ d (f q.1) q.2)
        (univ ×ˢ univ) := fun d ↦
      ((_root_.ContDiff.continuous_iteratedFDeriv_prod_right (hF.1 n) d (by simp)).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousOn
    have hcd := TauCeti.contDiffOn_integral_of_continuous_jets (μ := ν) isOpen_univ hf hjets
    refine ⟨contDiffOn_univ.mp (hcd.congr fun x _ ↦ heq_set fun p ↦ F n p x), fun d x ↦ ?_⟩
    have hid := TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := ν) isOpen_univ hf hjets
      d (mem_univ x)
    have hfun : (fun x' ↦ ∫ p in K, F n p x' ∂μ) = fun x' ↦ ∫ y : K, f y x' ∂ν :=
      funext fun x' ↦ heq_set fun p ↦ F n p x'
    rw [hfun, hid]
    have heq_d (H : P → (E [×d]→L[ℝ] G)) : ∫ p in K, H p ∂μ = ∫ y : K, H (y : P) ∂ν := by
      rw [← map_comap_subtype_coe hK.measurableSet μ, hemb.integral_map]
    exact (heq_d fun p ↦ iteratedFDeriv ℝ d (F n p) x).symm
  refine ⟨fun n ↦ (hcomap n).1, fun m ↦ ?_⟩
  obtain ⟨p, C, hC0, hC⟩ := hF.2 m
  set V : ℝ := (μ K).toReal
  refine ⟨p, V * C, mul_nonneg ENNReal.toReal_nonneg hC0, fun n d hd x ↦ ?_⟩
  rw [(hcomap n).2 d x]
  have hnorm := norm_setIntegral_le_of_norm_le_const (hK.measure_lt_top (μ := μ))
    (fun q hq ↦ hC n q hq d hd x)
  exact hnorm.trans_eq (by simp [V, Measure.real_def]; ring)

/-- Full-space complex integration preserves `PolySmoothBoundOn` when supported inside
`closedBall (0 : ℂ) R_b`. -/
theorem polySmoothBoundOn_integral_closedBall {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {R_b : ℝ}
    {F : ℤ → ℂ → E → G} (hF : PolySmoothBoundOn (closedBall (0 : ℂ) R_b) F)
    (hsupp : ∀ n z x, z ∉ closedBall (0 : ℂ) R_b → F n z x = 0) :
    PolySmoothBound (fun n x ↦ ∫ z : ℂ, F n z x) := by
  have hint_eq (n : ℤ) (x : E) :
      (∫ z : ℂ, F n z x) = ∫ z in closedBall (0 : ℂ) R_b, F n z x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hsupp n z x hz).symm
  simpa only [← hint_eq] using
    polySmoothBoundOn_integral_compact (isCompact_closedBall (0 : ℂ) R_b) (μ := volume) hF

/-- Convolution against `TauCeti.truncatedCauchyKernel RK` preserves `PolySmoothBound` for families
`F : ℤ → ℂ × (Fin k → ℝ) → ℂ`. -/
theorem polySmoothBound_integral_cauchy {k : ℕ} (RK : ℝ)
    {F : ℤ → ℂ × (Fin k → ℝ) → ℂ} (hF : PolySmoothBound F) :
    PolySmoothBound (fun n (x : ℝ × (Fin k → ℝ)) ↦
      ∫ u : ℂ, truncatedCauchyKernel RK u * F n ((x.1 : ℂ) - u, x.2)) := by
  let M : ℂ × (ℝ × (Fin k → ℝ)) →L[ℝ] ℂ × (Fin k → ℝ) :=
    ContinuousLinearMap.prod
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × (Fin k → ℝ))) -
        ContinuousLinearMap.fst ℝ ℂ (ℝ × (Fin k → ℝ)))
      ((ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × (Fin k → ℝ))))
  have hH_on : PolySmoothBoundOn (closedBall (0 : ℂ) RK)
      (fun n u (x : ℝ × (Fin k → ℝ)) ↦ F n ((x.1 : ℂ) - u, x.2)) := by
    have hM := polySmoothBound_comp_clm M hF
    simpa [M] using polySmoothBoundOn_of_prod (closedBall (0 : ℂ) RK) hM
  have hpiece : ∀ (w : ℂ → ℝ), Measurable w → (∀ u, 0 ≤ w u) → Integrable w →
      PolySmoothBound (fun n (x : ℝ × (Fin k → ℝ)) ↦
        ∫ u in closedBall (0 : ℂ) RK, w u • F n ((x.1 : ℂ) - u, x.2)) := by
    intro w hw_m hw_nn hw_int
    let μ : Measure ℂ := volume.withDensity (fun u ↦ ENNReal.ofReal (w u))
    have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
    have hI := polySmoothBoundOn_integral_compact (isCompact_closedBall (0 : ℂ) RK) (μ := μ) hH_on
    have heq (n : ℤ) (x : ℝ × (Fin k → ℝ)) :
        (∫ u in closedBall (0 : ℂ) RK, F n ((x.1 : ℂ) - u, x.2) ∂μ) =
          ∫ u in closedBall (0 : ℂ) RK, w u • F n ((x.1 : ℂ) - u, x.2) := by
      have hm : Measurable (fun u ↦ ENNReal.ofReal (w u)) :=
        ENNReal.measurable_ofReal.comp hw_m
      have hlt : ∀ᵐ u ∂(volume.restrict (closedBall (0 : ℂ) RK)),
          ENNReal.ofReal (w u) < ⊤ :=
        Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [MeasureTheory.restrict_withDensity measurableSet_closedBall,
        integral_withDensity_eq_integral_toReal_smul hm hlt]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw_nn u)]
    simpa only [heq] using hI
  let g := truncatedCauchyKernel RK
  have hg_int : Integrable g := integrable_truncatedCauchyKernel RK
  have hg_m : Measurable g := measurable_truncatedCauchyKernel RK
  let w₁ : ℂ → ℝ := fun u ↦ max (g u).re 0
  let w₂ : ℂ → ℝ := fun u ↦ max (-(g u).re) 0
  let w₃ : ℂ → ℝ := fun u ↦ max (g u).im 0
  let w₄ : ℂ → ℝ := fun u ↦ max (-(g u).im) 0
  have hw_bd : ∀ (w : ℂ → ℝ), (∀ u, |w u| ≤ ‖g u‖) → Integrable (fun u ↦ ‖g u‖) →
      Measurable w → Integrable w := fun w hle hgn hm ↦
    hgn.mono' hm.aestronglyMeasurable (Eventually.of_forall fun u ↦ by simpa using hle u)
  have hw1_int : Integrable w₁ := hw_bd w₁ (fun u ↦ by
    dsimp [w₁]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (abs_re_le_norm (g u))) (norm_nonneg _))
    hg_int.norm (measurable_re.comp hg_m |>.max measurable_const)
  have hw2_int : Integrable w₂ := hw_bd w₂ (fun u ↦ by
    dsimp [w₂]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (neg_le_abs _) (abs_re_le_norm (g u))) (norm_nonneg _))
    hg_int.norm ((measurable_re.comp hg_m).neg.max measurable_const)
  have hw3_int : Integrable w₃ := hw_bd w₃ (fun u ↦ by
    dsimp [w₃]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (le_abs_self _) (abs_im_le_norm (g u))) (norm_nonneg _))
    hg_int.norm (measurable_im.comp hg_m |>.max measurable_const)
  have hw4_int : Integrable w₄ := hw_bd w₄ (fun u ↦ by
    dsimp [w₄]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (neg_le_abs _) (abs_im_le_norm (g u))) (norm_nonneg _))
    hg_int.norm ((measurable_im.comp hg_m).neg.max measurable_const)
  have hp1 := hpiece w₁ (measurable_re.comp hg_m |>.max measurable_const)
    (fun _ ↦ le_max_right _ _) hw1_int
  have hp2 := hpiece w₂ ((measurable_re.comp hg_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hw2_int
  have hp3 := hpiece w₃ (measurable_im.comp hg_m |>.max measurable_const)
    (fun _ ↦ le_max_right _ _) hw3_int
  have hp4 := hpiece w₄ ((measurable_im.comp hg_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hw4_int
  have hre := polySmoothBound_add hp1
    (polySmoothBound_smul (polySmoothBound_const_fun (E := ℝ × (Fin k → ℝ)) (c := fun _ ↦ (-1 : ℝ))
      ⟨0, 1, zero_le_one, fun _ ↦ by norm_num⟩) hp2)
  have him := polySmoothBound_add hp3
    (polySmoothBound_smul (polySmoothBound_const_fun (E := ℝ × (Fin k → ℝ)) (c := fun _ ↦ (-1 : ℝ))
      ⟨0, 1, zero_le_one, fun _ ↦ by norm_num⟩) hp4)
  have himC := polySmoothBound_mul
    (polySmoothBound_const_fun (E := ℝ × (Fin k → ℝ)) (c := fun _ ↦ Complex.I)
      ⟨0, 1, zero_le_one, fun _ ↦ by simp⟩) him
  have htot := polySmoothBound_add hre himC
  have heq_int (n : ℤ) (x : ℝ × (Fin k → ℝ)) :
      (∫ u : ℂ, g u * F n ((x.1 : ℂ) - u, x.2)) =
        ((∫ u in closedBall (0 : ℂ) RK, w₁ u • F n ((x.1 : ℂ) - u, x.2)) +
          (-1 : ℝ) • ∫ u in closedBall (0 : ℂ) RK, w₂ u • F n ((x.1 : ℂ) - u, x.2)) +
          Complex.I * ((∫ u in closedBall (0 : ℂ) RK, w₃ u • F n ((x.1 : ℂ) - u, x.2)) +
            (-1 : ℝ) • ∫ u in closedBall (0 : ℂ) RK, w₄ u • F n ((x.1 : ℂ) - u, x.2)) := by
    have hK_eq : (∫ u : ℂ, g u * F n ((x.1 : ℂ) - u, x.2)) =
        ∫ u in closedBall (0 : ℂ) RK, g u * F n ((x.1 : ℂ) - u, x.2) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
        simp [g, truncatedCauchyKernel_def, hu]).symm
    have hcont : ContinuousOn (fun u ↦ F n ((x.1 : ℂ) - u, x.2)) (closedBall (0 : ℂ) RK) :=
      ((hF.1 n).continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn
    obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : ℂ) RK).exists_bound_of_continuousOn hcont
    have hint_w (w : ℂ → ℝ) (hw : Integrable w) :
        IntegrableOn (fun u ↦ w u • F n ((x.1 : ℂ) - u, x.2)) (closedBall (0 : ℂ) RK) := by
      refine (hw.integrableOn.norm.smul_const C0).mono' ?_ ?_
      · exact (hw.aestronglyMeasurable.restrict.smul
          (hcont.aestronglyMeasurable measurableSet_closedBall))
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with u hu
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC0 u hu) (abs_nonneg _)
    have hw_int1 := hint_w w₁ hw1_int
    have hw_int2 := hint_w w₂ hw2_int
    have hw_int3 := hint_w w₃ hw3_int
    have hw_int4 := hint_w w₄ hw4_int
    rw [hK_eq]
    have hdecomp (u : ℂ) : g u * F n ((x.1 : ℂ) - u, x.2) =
        (w₁ u • F n ((x.1 : ℂ) - u, x.2) - w₂ u • F n ((x.1 : ℂ) - u, x.2)) +
          Complex.I • (w₃ u • F n ((x.1 : ℂ) - u, x.2) -
            w₄ u • F n ((x.1 : ℂ) - u, x.2)) := by
      have hre_id : w₁ u - w₂ u = (g u).re := by
        dsimp [w₁, w₂]; rcases le_total 0 (g u).re with h | h <;> simp [h]
      have him_id : w₃ u - w₄ u = (g u).im := by
        dsimp [w₃, w₄]; rcases le_total 0 (g u).im with h | h <;> simp [h]
      have hg_eq : g u = ((w₁ u - w₂ u : ℝ) : ℂ) + Complex.I * ((w₃ u - w₄ u : ℝ) : ℂ) := by
        rw [hre_id, him_id]; exact (Complex.re_add_im (g u)).symm.trans (by ring)
      conv_lhs => rw [hg_eq]
      simp only [Complex.real_smul, Complex.ofReal_sub, smul_eq_mul]
      ring
    simp_rw [hdecomp]
    calc (∫ u in closedBall (0 : ℂ) RK,
          (w₁ u • F n ((x.1 : ℂ) - u, x.2) - w₂ u • F n ((x.1 : ℂ) - u, x.2)) +
            Complex.I • (w₃ u • F n ((x.1 : ℂ) - u, x.2) - w₄ u • F n ((x.1 : ℂ) - u, x.2)))
        = (∫ u in closedBall (0 : ℂ) RK,
            w₁ u • F n ((x.1 : ℂ) - u, x.2) - w₂ u • F n ((x.1 : ℂ) - u, x.2)) +
            ∫ u in closedBall (0 : ℂ) RK,
              Complex.I • (w₃ u • F n ((x.1 : ℂ) - u, x.2) - w₄ u • F n ((x.1 : ℂ) - u, x.2)) :=
          integral_add
            (f := fun u ↦ w₁ u • F n ((x.1 : ℂ) - u, x.2) - w₂ u • F n ((x.1 : ℂ) - u, x.2))
            (g := fun u ↦ Complex.I •
              (w₃ u • F n ((x.1 : ℂ) - u, x.2) - w₄ u • F n ((x.1 : ℂ) - u, x.2)))
            (hw_int1.sub hw_int2) (MeasureTheory.Integrable.smul Complex.I (hw_int3.sub hw_int4))
      _ = ((∫ u in closedBall (0 : ℂ) RK, w₁ u • F n ((x.1 : ℂ) - u, x.2)) -
            ∫ u in closedBall (0 : ℂ) RK, w₂ u • F n ((x.1 : ℂ) - u, x.2)) +
            Complex.I * ((∫ u in closedBall (0 : ℂ) RK, w₃ u • F n ((x.1 : ℂ) - u, x.2)) -
              ∫ u in closedBall (0 : ℂ) RK, w₄ u • F n ((x.1 : ℂ) - u, x.2)) := by
          rw [integral_sub (f := fun u ↦ w₁ u • F n ((x.1 : ℂ) - u, x.2))
              (g := fun u ↦ w₂ u • F n ((x.1 : ℂ) - u, x.2)) hw_int1 hw_int2,
            integral_smul,
            integral_sub (f := fun u ↦ w₃ u • F n ((x.1 : ℂ) - u, x.2))
              (g := fun u ↦ w₄ u • F n ((x.1 : ℂ) - u, x.2)) hw_int3 hw_int4,
            smul_eq_mul]
      _ = _ := by simp only [sub_eq_add_neg, neg_one_smul]
  simpa only [← heq_int] using htot

/-! ### 3. Bounded Smooth Transition, Smoothed Inversion, and Vector Clamping -/

private lemma bounded_smoothTransition :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ d ≤ m, ∀ r : ℝ, ‖iteratedFDeriv ℝ d Real.smoothTransition r‖ ≤ C := by
  intro m
  have hderiv : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, ‖iteratedFDeriv ℝ d Real.smoothTransition r‖ ≤ C := by
    intro d
    cases d with
    | zero =>
      refine ⟨1, zero_le_one, fun r ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg r)]
      exact Real.smoothTransition.le_one r
    | succ d =>
      have hcd_st : ContDiff ℝ ∞ Real.smoothTransition :=
        Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
        (hcd_st.continuous_iteratedFDeriv (by simp)).continuousOn
      refine ⟨max C₀ 0, le_max_right _ _, fun r ↦ ?_⟩
      by_cases hr : ‖r‖ ≤ 1
      · exact (hC₀ r (mem_closedBall_zero_iff.mpr hr)).trans (le_max_left _ _)
      · rw [not_le, Real.norm_eq_abs] at hr
        have hev : Real.smoothTransition =ᶠ[𝓝 r] fun _ ↦ Real.smoothTransition r := by
          rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans zero_lt_one hr)) with hlt | hgt
          · have hr1 : r < -1 := by rw [abs_of_neg hlt] at hr; linarith
            filter_upwards [gt_mem_nhds (lt_trans hr1 (by linarith : (-1 : ℝ) < 0))] with y hy
            rw [Real.smoothTransition.zero_of_nonpos hy.le,
              Real.smoothTransition.zero_of_nonpos hlt.le]
          · have hr1 : 1 < r := by rwa [abs_of_pos hgt] at hr
            filter_upwards [lt_mem_nhds hr1] with y hy
            rw [Real.smoothTransition.one_of_one_le hy.le,
              Real.smoothTransition.one_of_one_le hr1.le]
        simp [(hev.iteratedFDeriv ℝ (d + 1)).eq_of_nhds, iteratedFDeriv_succ_const]
  induction m with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := hderiv 0
    exact ⟨C, hC0, fun d hd r ↦ (Nat.le_zero.mp hd) ▸ hC r⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    obtain ⟨C₂, hC₂0, hC₂⟩ := hderiv (m + 1)
    refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun d hd r ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hd with hd | rfl
    · exact (hC₁ d (by omega) r).trans (le_max_left _ _)
    · exact (hC₂ r).trans (le_max_right _ _)

/-- Rescaled smooth step function equal to `0` on `r ≤ 1/4` and `1` on `1/2 ≤ r`. -/
def smoothStep (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1)

/-- Definitional evaluation formula for `MalgrangeDivision.smoothStep`. -/
@[simp, grind =]
theorem smoothStep_apply (r : ℝ) : smoothStep r = Real.smoothTransition (4 * r - 1) := by
  unfold smoothStep
  rfl

/-- `smoothStep r = 0` for `r ≤ 1/4`. -/
theorem smoothStep_zero_of_le {r : ℝ} (hr : r ≤ 1 / 4) : smoothStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `smoothStep r = 1` for `1/2 ≤ r`. -/
theorem smoothStep_one_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) : smoothStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Nonnegativity of `smoothStep`. -/
theorem smoothStep_nonneg (r : ℝ) : 0 ≤ smoothStep r :=
  Real.smoothTransition.nonneg _

/-- Upper bound `smoothStep r ≤ 1`. -/
theorem smoothStep_le_one (r : ℝ) : smoothStep r ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `Real.smoothTransition` has globally bounded derivatives of all orders (`PolySmoothBound`). -/
theorem polySmoothBound_smoothTransition :
    PolySmoothBound (fun (_ : ℤ) r ↦ Real.smoothTransition r) :=
  polySmoothBound_of_const_bounded (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
    bounded_smoothTransition

/-- `fun _ r ↦ 1 - smoothStep r` has globally bounded derivatives of all orders. -/
theorem polySmoothBound_one_sub_smoothStep :
    PolySmoothBound (fun (_ : ℤ) r ↦ 1 - smoothStep r) := by
  have h1 := polySmoothBound_const_fun (E := ℝ) (c := fun _ ↦ (1 : ℝ))
    ⟨0, 1, zero_le_one, fun _ ↦ by simp⟩
  have hst : PolySmoothBound (fun (_ : ℤ) r ↦ smoothStep r) := by
    have hL : PolySmoothBound (fun (_ : ℤ) r ↦
        Real.smoothTransition ((4 : ℝ) • r + (-1 : ℝ))) :=
      polySmoothBound_comp_const_smul_add ⟨0, 4, by norm_num, fun _ ↦ by norm_num⟩
        (fun _ ↦ (-1 : ℝ)) polySmoothBound_smoothTransition
    simpa [smoothStep, smul_eq_mul, sub_eq_add_neg] using hL
  have hneg := polySmoothBound_smul
    (polySmoothBound_const_fun (E := ℝ) (c := fun _ ↦ (-1 : ℝ))
      ⟨0, 1, zero_le_one, fun _ ↦ by norm_num⟩) hst
  simpa [sub_eq_add_neg] using polySmoothBound_add h1 hneg

/-- `Complex.normSq` is globally $C^\infty$ over `ℝ`. -/
theorem contDiff_normSq : ContDiff ℝ ∞ Complex.normSq := by
  have heq : Complex.normSq = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
    ext z
    simp [Complex.normSq_apply]
  rw [heq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private def safeInvDenom (η : ℝ) (w : ℂ) : ℝ :=
  Complex.normSq w + η * Real.smoothTransition (2 - 2 * Complex.normSq w / η)

/-- Globally smooth cutoff inversion agreeing with `w⁻¹` whenever `η ≤ Complex.normSq w`. -/
def safeInv (η : ℝ) (w : ℂ) : ℂ :=
  starRingEnd ℂ w / (safeInvDenom η w : ℂ)

private lemma safeInvDenom_ge_half {η : ℝ} (hη : 0 < η) (w : ℂ) :
    η / 2 ≤ safeInvDenom η w := by
  unfold safeInvDenom
  by_cases hw : η / 2 ≤ Complex.normSq w
  · linarith [mul_nonneg hη.le (Real.smoothTransition.nonneg (2 - 2 * Complex.normSq w / η))]
  · rw [not_le] at hw
    have hge1 : 1 ≤ 2 - 2 * Complex.normSq w / η := by
      have hdiv : 2 * Complex.normSq w / η < 1 := (div_lt_one hη).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.one_of_one_le hge1, mul_one]
    linarith [Complex.normSq_nonneg w]

private lemma safeInvDenom_pos {η : ℝ} (hη : 0 < η) (w : ℂ) : 0 < safeInvDenom η w :=
  lt_of_lt_of_le (half_pos hη) (safeInvDenom_ge_half hη w)

/-- On `η ≤ Complex.normSq w` (`0 < η`), `safeInv η w` equals the exact inverse `w⁻¹`. -/
theorem safeInv_eq_inv_of_le_normSq {η : ℝ} (hη : 0 < η) {w : ℂ}
    (hw : η ≤ Complex.normSq w) : safeInv η w = w⁻¹ := by
  have hle0 : 2 - 2 * Complex.normSq w / η ≤ 0 := by
    have h1 : 1 ≤ Complex.normSq w / η := (one_le_div hη).mpr hw
    have h2 : 2 ≤ 2 * (Complex.normSq w / η) := by linarith
    rw [← mul_div_assoc] at h2
    linarith
  have hden : safeInvDenom η w = Complex.normSq w := by
    simp [safeInvDenom, Real.smoothTransition.zero_of_nonpos hle0]
  rw [safeInv, hden, Complex.inv_def, div_eq_mul_inv, Complex.ofReal_inv]

/-- `safeInv η` is globally $C^\infty$ for every `0 < η`. -/
theorem contDiff_safeInv {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (safeInv η) := by
  have hden_cd : ContDiff ℝ ∞ (safeInvDenom η) :=
    contDiff_normSq.add (contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_normSq).div_const η))))
  have hnum_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ starRingEnd ℂ w) := Complex.conjCLE.contDiff
  have hinv_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ ((safeInvDenom η w : ℂ))⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp hden_cd).inv fun w ↦
      Complex.ofReal_ne_zero.mpr (safeInvDenom_pos hη w).ne'
  have heq : safeInv η = fun w : ℂ ↦ starRingEnd ℂ w * ((safeInvDenom η w : ℂ))⁻¹ := by
    ext w
    simp [safeInv, div_eq_mul_inv]
  rw [heq]
  exact hnum_cd.mul hinv_cd

private lemma safeInv_scaling {η : ℝ} (hη : 0 < η) (w : ℂ) :
    safeInv η w = ((Real.sqrt η)⁻¹ : ℂ) * safeInv 1 (((Real.sqrt η)⁻¹ : ℝ) • w) := by
  set lam : ℝ := Real.sqrt η
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hη
  have hlam_sq : lam ^ 2 = η := Real.sq_sqrt hη.le
  have hns : Complex.normSq ((lam⁻¹ : ℝ) • w) = η⁻¹ * Complex.normSq w := by
    rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow, hlam_sq]
  have hden : safeInvDenom 1 ((lam⁻¹ : ℝ) • w) = η⁻¹ * safeInvDenom η w := by
    simp only [safeInvDenom, one_mul, hns, div_one]
    have harg : 2 - 2 * (η⁻¹ * Complex.normSq w) = 2 - 2 * Complex.normSq w / η := by
      rw [div_eq_mul_inv]; ring
    rw [harg]
    field_simp [hη.ne']
  have hconj : starRingEnd ℂ ((lam⁻¹ : ℝ) • w) = (lam⁻¹ : ℂ) * starRingEnd ℂ w := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_inv]
  rw [safeInv, safeInv, hconj, hden, Complex.ofReal_mul, Complex.ofReal_inv]
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hden_ne : (safeInvDenom η w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (safeInvDenom_pos hη w).ne'
  have hsq_c : (lam : ℂ) ^ 2 = (η : ℂ) := by exact_mod_cast hlam_sq
  field_simp [hlam_ne, hη_ne, hden_ne]
  rw [hsq_c]

private lemma iteratedDeriv_complex_inv (d : ℕ) {w : ℂ} (hw : w ≠ 0) :
    iteratedDeriv d (fun z : ℂ ↦ z⁻¹) w = (-1 : ℂ) ^ d * (d.factorial : ℂ) * w⁻¹ ^ (d + 1) := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv d (fun z : ℂ ↦ z⁻¹) =ᶠ[𝓝 w]
        fun z ↦ (-1 : ℂ) ^ d * (d.factorial : ℂ) * z⁻¹ ^ (d + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    have hd_pow : HasDerivAt (fun z : ℂ ↦ z⁻¹ ^ (d + 1))
        (((d + 1 : ℕ) : ℂ) * w⁻¹ ^ d * -(w ^ 2)⁻¹) w := by
      simpa only [Function.comp_def, Nat.add_sub_cancel] using
        (hasDerivAt_pow (d + 1) (w⁻¹)).comp w (hasDerivAt_inv hw)
    change deriv (fun z ↦ (-1 : ℂ) ^ d * (d.factorial : ℂ) * (z⁻¹ ^ (d + 1))) w = _
    rw [(hd_pow.const_mul ((-1 : ℂ) ^ d * (d.factorial : ℂ))).deriv]
    rw [pow_succ (-1 : ℂ), Nat.factorial_succ, pow_succ (w⁻¹), sq, mul_inv]
    push_cast
    simp only [pow_succ]
    ring

/-- If `(Real.sqrt (η n))⁻¹` grows at most polynomially in `1 + |(n : ℝ)|`, then `safeInv (η n)`
satisfies `PolySmoothBound`. -/
theorem polySmoothBound_safeInv {η : ℤ → ℝ} (hη : ∀ n, 0 < η n)
    (hη_bd : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n, (Real.sqrt (η n))⁻¹ ≤ C * (1 + |(n : ℝ)|) ^ p) :
    PolySmoothBound (fun n w ↦ safeInv (η n) w) := by
  have h1_bd : ∀ d : ℕ, ∃ C : ℝ, ∀ w : ℂ, ‖iteratedFDeriv ℝ d (safeInv 1) w‖ ≤ C := by
    intro d
    refine ((contDiff_safeInv zero_lt_one).of_le
      (by simp)).exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm
      (g := fun w : ℂ ↦ w⁻¹) (R := 1) (C := (d.factorial : ℝ)) ?_ ?_
    · intro w hw
      exact safeInv_eq_inv_of_le_normSq zero_lt_one
        (by rw [Complex.normSq_eq_norm_sq]; nlinarith [hw])
    · intro w hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hcd : ContDiffAt ℂ d (fun z : ℂ ↦ z⁻¹) w := contDiffAt_id.inv hw0
      rw [← hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
        ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_complex_inv d hw0]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
        norm_inv]
      calc (d.factorial : ℝ) * (‖w‖⁻¹) ^ (d + 1)
          = (d.factorial : ℝ) / ‖w‖ ^ (d + 1) := by rw [inv_pow, div_eq_mul_inv]
        _ ≤ (d.factorial : ℝ) := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hw.le)
  have h1_unif : PolySmoothBound (fun (_ : ℤ) w ↦ safeInv 1 w) := by
    refine polySmoothBound_of_const_bounded (contDiff_safeInv zero_lt_one) fun m ↦ ?_
    induction m with
    | zero =>
      obtain ⟨C, hC⟩ := h1_bd 0
      exact ⟨max C 0, le_max_right _ _, fun d hd w ↦ ((Nat.le_zero.mp hd) ▸ hC w).trans
        (le_max_left _ _)⟩
    | succ m ih =>
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih
      obtain ⟨C₂, hC₂⟩ := h1_bd (m + 1)
      refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), fun d hd w ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hd with hd | rfl
      · exact (hC₁ d (by omega) w).trans (le_max_left _ _)
      · exact (hC₂ w).trans (le_max_right _ _)
  obtain ⟨pη, Cη, hCη0, hη_inv⟩ := hη_bd
  have hlam_neg : ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ n, |(Real.sqrt (η n))⁻¹| ≤ C * (1 + |(n : ℝ)|) ^ p :=
    ⟨pη, Cη, hCη0, fun n ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hη_inv n⟩
  have hcomp := polySmoothBound_comp_const_smul_add hlam_neg (fun _ ↦ (0 : ℂ)) h1_unif
  have hscale : PolySmoothBound (fun n (_ : ℂ) ↦ ((Real.sqrt (η n))⁻¹ : ℂ)) :=
    polySmoothBound_const_fun ⟨pη, Cη, hCη0, fun n ↦ by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact hη_inv n⟩
  simpa only [add_zero, ← safeInv_scaling (hη _)] using polySmoothBound_mul hscale hcomp

private def sumSq {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, a j ^ 2

private lemma contDiff_sumSq {k : ℕ} : ContDiff ℝ ∞ (sumSq (k := k)) :=
  ContDiff.sum fun j _ ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) j).pow 2

/-- Smooth radial cutoff on `Fin k → ℝ` agreeing with the identity on `‖a‖ ≤ R` and compactly
supported on `‖a‖ ≤ Real.sqrt (2 * ((k : ℝ) * R ^ 2 + 1))`. -/
def clampVec {k : ℕ} (R : ℝ) (a : Fin k → ℝ) : Fin k → ℝ :=
  Real.smoothTransition (2 - 2 * sumSq a / (2 * ((k : ℝ) * R ^ 2 + 1))) • a

/-- `clampVec R a = a` whenever `‖a‖ ≤ R`. -/
theorem clampVec_eq_self {k : ℕ} {R : ℝ} {a : Fin k → ℝ} (ha : ‖a‖ ≤ R) :
    clampVec R a = a := by
  set R₂ : ℝ := 2 * ((k : ℝ) * R ^ 2 + 1)
  have hR₂ : 0 < R₂ := by positivity
  have hsum : sumSq a ≤ (k : ℝ) * R ^ 2 := by
    unfold sumSq
    calc ∑ j : Fin k, a j ^ 2
        ≤ ∑ _j : Fin k, R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj : |a j| ≤ R := (norm_le_pi_norm a j).trans ha
          nlinarith [sq_abs (a j), abs_nonneg (a j)]
      _ = (k : ℝ) * R ^ 2 := by simp
  have hle1 : 2 * sumSq a / R₂ ≤ 1 := by
    rw [div_le_one hR₂]
    linarith [show R₂ = 2 * ((k : ℝ) * R ^ 2 + 1) from rfl]
  simp only [clampVec]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- Uniform norm bound on `clampVec R a`. -/
theorem clampVec_norm_le {k : ℕ} (R : ℝ) (a : Fin k → ℝ) :
    ‖clampVec R a‖ ≤ Real.sqrt (2 * ((k : ℝ) * R ^ 2 + 1)) := by
  set R₂ : ℝ := 2 * ((k : ℝ) * R ^ 2 + 1)
  have hR₂ : 0 < R₂ := by positivity
  by_cases hsum : R₂ ≤ sumSq a
  · have hle0 : 2 - 2 * sumSq a / R₂ ≤ 0 := by
      have : 2 ≤ 2 * sumSq a / R₂ := (le_div_iff₀ hR₂).mpr (by linarith)
      linarith
    simp only [clampVec]
    rw [Real.smoothTransition.zero_of_nonpos hle0, zero_smul, norm_zero]
    exact Real.sqrt_nonneg _
  · rw [not_le] at hsum
    have ha_bd : ‖a‖ ≤ Real.sqrt R₂ := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      have hj2 : a j ^ 2 ≤ sumSq a :=
        Finset.single_le_sum (f := fun i ↦ a i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs] using Real.abs_le_sqrt (hj2.trans hsum.le)
    simp only [clampVec, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition (2 - 2 * sumSq a / R₂) * ‖a‖
        ≤ 1 * Real.sqrt R₂ :=
          mul_le_mul (Real.smoothTransition.le_one _) ha_bd (norm_nonneg _) zero_le_one
      _ = Real.sqrt R₂ := one_mul _

/-- `clampVec R` is globally $C^\infty$ and compactly supported. -/
theorem contDiff_and_hasCompactSupport_clampVec {k : ℕ} (R : ℝ) :
    ContDiff ℝ ∞ (clampVec (k := k) R) ∧ HasCompactSupport (clampVec (k := k) R) := by
  set R₂ : ℝ := 2 * ((k : ℝ) * R ^ 2 + 1)
  have hR₂ : 0 < R₂ := by positivity
  have hcd : ContDiff ℝ ∞ (clampVec (k := k) R) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_sumSq).div_const R₂))).smul contDiff_id
  refine ⟨hcd, HasCompactSupport.intro (isCompact_closedBall (0 : Fin k → ℝ) (Real.sqrt R₂))
    fun a ha ↦ ?_⟩
  rw [mem_closedBall_zero_iff, not_le] at ha
  have hsum : R₂ < sumSq a := by
    obtain ⟨j, hj⟩ : ∃ j : Fin k, Real.sqrt R₂ < |a j| := by
      by_contra h
      push Not at h
      exact ha.not_ge ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦
        by simpa [Real.norm_eq_abs] using h j)
    have hj2 : R₂ < a j ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg R₂]) hj
      rwa [Real.sq_sqrt hR₂.le, sq_abs] at hsq
    exact hj2.trans_le (Finset.single_le_sum (f := fun i ↦ a i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hle0 : 2 - 2 * sumSq a / R₂ ≤ 0 := by
    have : 2 ≤ 2 * sumSq a / R₂ := (le_div_iff₀ hR₂).mpr (by linarith)
    linarith
  simp only [clampVec]
  rw [Real.smoothTransition.zero_of_nonpos hle0, zero_smul]

end MalgrangeDivision
