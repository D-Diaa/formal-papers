/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.SudakovGrowth
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Dimensional Gaussian-to-Rademacher Interpolation and Log-Sum-Exp Bounds

Smooth log-sum-exp interpolation between standard Gaussian vectors and symmetric Rademacher
vectors on `Fin d → ℝ`, providing the finite-dimensional core of Bernoulli Sudakov minoration:

1. **One-dimensional log-sum-exp cumulants**: defines softmax weights and centered empirical
   moments `mu1D`, bounds the fourth cumulant derivative `|h4(s)| ≤ 12 (l β)² h2(s)`, and proves
   the kernel estimate `|b (h2(b) + h2(-b))/2 - (h1(b) - h1(-b))/2| ≤ 12 (l β)² exp(4 l β) ...`
   via the mean value theorem.
2. **Trigonometric interpolation**: integrates by parts along the Gaussian coordinates and averages
   over single-coordinate `±1` flips on the Rademacher coordinates along
   `θ ↦ 𝔼[F (sin θ • g + cos θ • ε)]` on `[0, π / 2]`.
3. **Finite-dimensional Rademacher Sudakov minoration**:
   `rademacher_pi_sudakov_minoration` deduces `(a √(log m)) / 1600 ≤ 𝔼[sup_p ∑_i w_{p,i} ε_i]` from
   Euclidean Sudakov minoration (`sudakov_minoration`), accompanied by a private non-vacuity
   witness.

## Main declarations

* `PaperLib.ProbabilityTheory.rademacher_pi_sudakov_minoration`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. One-Dimensional Log-Sum-Exp Fourth-Derivative and Kernel Bounds -/

section LogSumExp1D

private noncomputable def wt1D {I : Type*} [Fintype I] (c a : I → ℝ) (l s : ℝ) (p : I) : ℝ :=
  Real.exp (l * (c p + a p * s)) / ∑ q : I, Real.exp (l * (c q + a q * s))

private noncomputable def barA1D {I : Type*} [Fintype I] (c a : I → ℝ) (l s : ℝ) : ℝ :=
  ∑ p : I, wt1D c a l s p * a p

private noncomputable def mu1D {I : Type*} [Fintype I] (c a : I → ℝ) (l : ℝ) (k : ℕ)
    (s : ℝ) : ℝ :=
  ∑ p : I, wt1D c a l s p * (a p - barA1D c a l s) ^ k

private lemma sum_exp_1D_pos {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    0 < ∑ p : I, Real.exp (l * (c p + a p * s)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma wt1D_nonneg {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) (p : I) :
    0 ≤ wt1D c a l s p :=
  div_nonneg (Real.exp_pos _).le (sum_exp_1D_pos c a l s).le

private lemma sum_wt1D {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    ∑ p : I, wt1D c a l s p = 1 := by
  simp only [wt1D, ← Finset.sum_div]
  exact div_self (sum_exp_1D_pos c a l s).ne'

private lemma abs_barA1D_le {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) {l β : ℝ}
    (ha : ∀ p, |a p| ≤ β) (s : ℝ) : |barA1D c a l s| ≤ β := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p : I, |wt1D c a l s p * a p|
      = ∑ p : I, wt1D c a l s p * |a p| := Finset.sum_congr rfl fun p _ ↦ by
        rw [abs_mul, abs_of_nonneg (wt1D_nonneg c a l s p)]
    _ ≤ ∑ p : I, wt1D c a l s p * β := Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (ha p) (wt1D_nonneg c a l s p)
    _ = β := by rw [← Finset.sum_mul, sum_wt1D, one_mul]

private lemma mu1D_one {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    mu1D c a l 1 s = 0 := by
  simp only [mu1D, pow_one, mul_sub, Finset.sum_sub_distrib]
  have hbar : ∑ p : I, wt1D c a l s p * barA1D c a l s = barA1D c a l s := by
    rw [← Finset.sum_mul, sum_wt1D, one_mul]
  change barA1D c a l s - ∑ p : I, wt1D c a l s p * barA1D c a l s = 0
  rw [hbar, sub_self]

private lemma mu1D_two_nonneg {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    0 ≤ mu1D c a l 2 s :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (wt1D_nonneg c a l s p) (sq_nonneg _)

private lemma mu1D_two_le_four_sq {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) {l β : ℝ}
    (ha : ∀ p, |a p| ≤ β) (s : ℝ) : mu1D c a l 2 s ≤ 4 * β ^ 2 := by
  have hbar := abs_barA1D_le c a (l := l) ha s
  calc mu1D c a l 2 s
      ≤ ∑ p : I, wt1D c a l s p * (4 * β ^ 2) := Finset.sum_le_sum fun p _ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (wt1D_nonneg c a l s p)
        have h1 : |a p - barA1D c a l s| ≤ 2 * β :=
          ((abs_sub _ _).trans (add_le_add (ha p) hbar)).trans_eq (by ring)
        calc (a p - barA1D c a l s) ^ 2 = |a p - barA1D c a l s| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * β ^ 2 := by ring
    _ = 4 * β ^ 2 := by rw [← Finset.sum_mul, sum_wt1D, one_mul]

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' (-s)) :
    HasDerivAt (fun t ↦ f (-t)) (-f') s := by
  simpa only [Function.comp_def, mul_neg_one] using h.comp s (hasDerivAt_neg s)

private lemma hasDerivAt_wt1D {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ)
    (p : I) :
    HasDerivAt (fun t ↦ wt1D c a l t p) (l * wt1D c a l s p * (a p - barA1D c a l s)) s := by
  have hlin (q : I) : HasDerivAt (fun t ↦ l * (c q + a q * t)) (l * a q) s := by
    have h1 : HasDerivAt (fun t ↦ c q + a q * t) (a q) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (a q)).const_add (c q)
    simpa only [mul_assoc] using h1.const_mul l
  have hnum := (hlin p).exp
  have hden := HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦ (hlin q).exp
  have hS : ∑ q : I, Real.exp (l * (c q + a q * s)) ≠ 0 := (sum_exp_1D_pos c a l s).ne'
  refine (hnum.fun_div hden hS).congr_deriv ?_
  have hsum : ∑ q : I, Real.exp (l * (c q + a q * s)) * (l * a q) =
      l * ∑ q : I, Real.exp (l * (c q + a q * s)) * a q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum]
  dsimp only [wt1D, barA1D]
  have hrhs : ∑ q : I, Real.exp (l * (c q + a q * s)) /
      (∑ r : I, Real.exp (l * (c r + a r * s))) * a q =
      (∑ q : I, Real.exp (l * (c q + a q * s)) * a q) /
        ∑ r : I, Real.exp (l * (c r + a r * s)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrhs]
  field_simp [hS]

private lemma hasDerivAt_barA1D {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    HasDerivAt (fun t ↦ barA1D c a l t) (l * mu1D c a l 2 s) s := by
  have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
    (hasDerivAt_wt1D c a l s p).mul_const (a p)
  refine hsum.congr_deriv ?_
  dsimp only [mu1D]
  have hexp (p : I) : wt1D c a l s p * (a p - barA1D c a l s) ^ 2 =
      wt1D c a l s p * a p ^ 2 - 2 * barA1D c a l s * (wt1D c a l s p * a p) +
        barA1D c a l s ^ 2 * wt1D c a l s p := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_wt1D,
    mul_one]
  have hba : ∑ p : I, wt1D c a l s p * a p = barA1D c a l s := rfl
  rw [hba]
  have hrew (p : I) : l * wt1D c a l s p * (a p - barA1D c a l s) * a p =
      l * (wt1D c a l s p * a p ^ 2) - l * barA1D c a l s * (wt1D c a l s p * a p) := by ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hba]
  ring

private lemma hasDerivAt_mu1D_succ {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l : ℝ)
    (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t ↦ mu1D c a l (k + 1) t)
      (l * (mu1D c a l (k + 2) s - (k + 1 : ℝ) * mu1D c a l 2 s * mu1D c a l k s)) s := by
  have hterm (p : I) :
      HasDerivAt (fun t ↦ wt1D c a l t p * (a p - barA1D c a l t) ^ (k + 1))
        (l * wt1D c a l s p * (a p - barA1D c a l s) * (a p - barA1D c a l s) ^ (k + 1) +
          wt1D c a l s p *
            (((k : ℝ) + 1) * (a p - barA1D c a l s) ^ k * (-(l * mu1D c a l 2 s)))) s := by
    have hsub : HasDerivAt (fun t ↦ a p - barA1D c a l t) (-(l * mu1D c a l 2 s)) s :=
      ((hasDerivAt_const s (a p)).fun_sub (hasDerivAt_barA1D c a l s)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun t ↦ (a p - barA1D c a l t) ^ (k + 1))
        (((k : ℝ) + 1) * (a p - barA1D c a l s) ^ k * (-(l * mu1D c a l 2 s))) s := by
      have hcomp := (hasDerivAt_pow (k + 1) (a p - barA1D c a l s)).comp s hsub
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using hcomp
    exact (hasDerivAt_wt1D c a l s p).fun_mul hpow
  refine (HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ hterm p).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hA : ∑ p : I, l * wt1D c a l s p * (a p - barA1D c a l s) *
      (a p - barA1D c a l s) ^ (k + 1) =
      l * ∑ p : I, wt1D c a l s p * (a p - barA1D c a l s) ^ (k + 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ']; ring
  have hB : ∑ p : I, wt1D c a l s p *
      (((k : ℝ) + 1) * (a p - barA1D c a l s) ^ k * -(l * mu1D c a l 2 s)) =
      -(l * ((k + 1 : ℝ) * mu1D c a l 2 s *
        ∑ p : I, wt1D c a l s p * (a p - barA1D c a l s) ^ k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hA, hB]
  dsimp only [mu1D]
  ring

private lemma hasDerivAt_lse1D_two {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    HasDerivAt (fun t ↦ l * mu1D c a l 2 t) (l ^ 2 * mu1D c a l 3 s) s := by
  refine ((hasDerivAt_mu1D_succ c a l 1 s).const_mul l).congr_deriv ?_
  rw [mu1D_one, mul_zero, sub_zero]; ring

private lemma hasDerivAt_lse1D_three {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ) (l s : ℝ) :
    HasDerivAt (fun t ↦ l ^ 2 * mu1D c a l 3 t)
      (l ^ 3 * (mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2)) s := by
  refine ((hasDerivAt_mu1D_succ c a l 2 s).const_mul (l ^ 2)).congr_deriv ?_
  norm_num; ring

private lemma abs_lse1D_fourth_deriv_le {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (ha : ∀ p, |a p| ≤ β) (s : ℝ) :
    |l ^ 3 * (mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2)| ≤
      12 * (l * β) ^ 2 * (l * mu1D c a l 2 s) := by
  have hbar := abs_barA1D_le c a (l := l) ha s
  have hdiff (p : I) : (a p - barA1D c a l s) ^ 2 ≤ 4 * β ^ 2 := by
    have h1 : |a p - barA1D c a l s| ≤ 2 * β :=
      ((abs_sub _ _).trans (add_le_add (ha p) hbar)).trans_eq (by ring)
    calc (a p - barA1D c a l s) ^ 2 = |a p - barA1D c a l s| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * β ^ 2 := by ring
  have hmu2_nn : 0 ≤ mu1D c a l 2 s := mu1D_two_nonneg c a l s
  have hmu2_le : mu1D c a l 2 s ≤ 4 * β ^ 2 := mu1D_two_le_four_sq c a ha s
  have hmu4_le : mu1D c a l 4 s ≤ 4 * β ^ 2 * mu1D c a l 2 s := by
    calc mu1D c a l 4 s
        = ∑ p : I, wt1D c a l s p * (a p - barA1D c a l s) ^ 2 * (a p - barA1D c a l s) ^ 2 :=
          Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p : I, wt1D c a l s p * (a p - barA1D c a l s) ^ 2 * (4 * β ^ 2) :=
          Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hdiff p) (mul_nonneg (wt1D_nonneg c a l s p) (sq_nonneg _))
      _ = 4 * β ^ 2 * mu1D c a l 2 s := by
          rw [← Finset.sum_mul]; simp only [mu1D]; ring
  have hsub_abs : |mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2| ≤ 12 * β ^ 2 * mu1D c a l 2 s := by
    have hmu4_nn : 0 ≤ mu1D c a l 4 s :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (wt1D_nonneg c a l s p) (by positivity)
    rw [abs_le]; constructor
    · have h3 : 3 * mu1D c a l 2 s ^ 2 ≤ 12 * β ^ 2 * mu1D c a l 2 s := by nlinarith
      linarith
    · linarith [sq_nonneg (mu1D c a l 2 s)]
  calc |l ^ 3 * (mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2)|
      = l ^ 3 * |mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ l ^ 3 * (12 * β ^ 2 * mu1D c a l 2 s) := mul_le_mul_of_nonneg_left hsub_abs (by positivity)
    _ = 12 * (l * β) ^ 2 * (l * mu1D c a l 2 s) := by ring

private lemma wt1D_le_exp_mul_wt1D {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (ha : ∀ p, |a p| ≤ β) {v b : ℝ} (hv : |v| ≤ 1) (hb : |b| ≤ 1)
    (p : I) :
    wt1D c a l v p ≤ Real.exp (4 * l * β) * wt1D c a l b p := by
  have hdiff (q : I) : |l * a q * (v - b)| ≤ 2 * l * β := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl]
    calc l * |a q| * |v - b| ≤ l * β * (|v| + |b|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (ha q) hl) (abs_sub v b) (abs_nonneg _)
            (mul_nonneg hl ((abs_nonneg _).trans (ha q)))
      _ ≤ l * β * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hv hb) (mul_nonneg hl ((abs_nonneg _).trans (ha q)))
      _ = 2 * l * β := by ring
  have hnum : Real.exp (l * (c p + a p * v)) ≤
      Real.exp (2 * l * β) * Real.exp (l * (c p + a p * b)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hdiff p)).2; linarith
  have hden : ∑ q : I, Real.exp (l * (c q + a q * b)) ≤
      Real.exp (2 * l * β) * ∑ q : I, Real.exp (l * (c q + a q * v)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hdiff q)).1; linarith
  have hexp4 : Real.exp (4 * l * β) = Real.exp (2 * l * β) * Real.exp (2 * l * β) := by
    rw [← Real.exp_add]; congr 1; ring
  calc wt1D c a l v p
      = Real.exp (l * (c p + a p * v)) / ∑ q : I, Real.exp (l * (c q + a q * v)) := rfl
    _ ≤ (Real.exp (2 * l * β) * Real.exp (l * (c p + a p * b))) /
          ((Real.exp (2 * l * β))⁻¹ * ∑ q : I, Real.exp (l * (c q + a q * b))) := by
        refine div_le_div₀ (by positivity) hnum (by positivity) ?_
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]; exact hden
    _ = Real.exp (4 * l * β) * wt1D c a l b p := by
        rw [hexp4, wt1D]; have he : Real.exp (2 * l * β) ≠ 0 := (Real.exp_pos _).ne'; field_simp

private lemma mu1D_two_le_exp {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (ha : ∀ p, |a p| ≤ β) {v b : ℝ} (hv : |v| ≤ 1) (hb : |b| ≤ 1) :
    mu1D c a l 2 v ≤ Real.exp (4 * l * β) * mu1D c a l 2 b := by
  have hvar_min : mu1D c a l 2 v ≤ ∑ p : I, wt1D c a l v p * (a p - barA1D c a l b) ^ 2 := by
    have hid : ∑ p : I, wt1D c a l v p * (a p - barA1D c a l b) ^ 2 - mu1D c a l 2 v =
        (barA1D c a l v - barA1D c a l b) ^ 2 := by
      dsimp only [mu1D]
      have hsub (p : I) :
          wt1D c a l v p * (a p - barA1D c a l b) ^ 2 -
            wt1D c a l v p * (a p - barA1D c a l v) ^ 2 =
          2 * (barA1D c a l v - barA1D c a l b) * (wt1D c a l v p * a p) +
            (barA1D c a l b ^ 2 - barA1D c a l v ^ 2) * wt1D c a l v p := by ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum, sum_wt1D, mul_one]
      have hba : ∑ p : I, wt1D c a l v p * a p = barA1D c a l v := rfl
      rw [hba]; ring
    linarith [sq_nonneg (barA1D c a l v - barA1D c a l b)]
  calc mu1D c a l 2 v
      ≤ ∑ p : I, wt1D c a l v p * (a p - barA1D c a l b) ^ 2 := hvar_min
    _ ≤ ∑ p : I, (Real.exp (4 * l * β) * wt1D c a l b p) * (a p - barA1D c a l b) ^ 2 :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_right (wt1D_le_exp_mul_wt1D c a hl ha hv hb p) (sq_nonneg _)
    _ = Real.exp (4 * l * β) * mu1D c a l 2 b := by simp only [mu1D, Finset.mul_sum, mul_assoc]

private lemma abs_lseKernel1D_le {I : Type*} [Fintype I] [Nonempty I] (c a : I → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (ha : ∀ p, |a p| ≤ β) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |b * ((l * mu1D c a l 2 b + l * mu1D c a l 2 (-b)) / 2) -
        (barA1D c a l b - barA1D c a l (-b)) / 2| ≤
      12 * (l * β) ^ 2 * Real.exp (4 * l * β) *
        ((l * mu1D c a l 2 b + l * mu1D c a l 2 (-b)) / 2) := by
  let h1 : ℝ → ℝ := barA1D c a l
  let h2 : ℝ → ℝ := fun s ↦ l * mu1D c a l 2 s
  let h3 : ℝ → ℝ := fun s ↦ l ^ 2 * mu1D c a l 3 s
  let h4 : ℝ → ℝ := fun s ↦ l ^ 3 * (mu1D c a l 4 s - 3 * mu1D c a l 2 s ^ 2)
  let K : ℝ → ℝ := fun s ↦ s * ((h2 s + h2 (-s)) / 2) - (h1 s - h1 (-s)) / 2
  let avg : ℝ := (h2 b + h2 (-b)) / 2
  let M4 : ℝ := 12 * (l * β) ^ 2 * Real.exp (4 * l * β) * avg
  have havg_nn : 0 ≤ avg := div_nonneg (add_nonneg (mul_nonneg hl (mu1D_two_nonneg c a l b))
    (mul_nonneg hl (mu1D_two_nonneg c a l (-b)))) (by norm_num)
  have hM4_nn : 0 ≤ M4 := by dsimp only [M4]; positivity
  have h_mu_avg (v : ℝ) (hv : v ∈ Set.Icc (-b) b) : h2 v ≤ Real.exp (4 * l * β) * avg := by
    have hv1 : |v| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
    have hnegb_abs : |-b| ≤ 1 := by simpa only [abs_neg] using hb_abs
    have hpos := mul_le_mul_of_nonneg_left (mu1D_two_le_exp c a hl ha hv1 hb_abs) hl
    have hneg := mul_le_mul_of_nonneg_left (mu1D_two_le_exp c a hl ha hv1 hnegb_abs) hl
    dsimp only [h2, avg]; linarith
  have hh4_le (v : ℝ) (hv : v ∈ Set.Icc (-b) b) : ‖h4 v‖ ≤ M4 := by
    rw [Real.norm_eq_abs]
    refine (abs_lse1D_fourth_deriv_le c a hl ha v).trans ?_
    calc 12 * (l * β) ^ 2 * (l * mu1D c a l 2 v)
        ≤ 12 * (l * β) ^ 2 * (Real.exp (4 * l * β) * avg) :=
          mul_le_mul_of_nonneg_left (h_mu_avg v hv) (by positivity)
      _ = M4 := by ring
  have hK_deriv (s : ℝ) : HasDerivAt K (s * ((h3 s - h3 (-s)) / 2)) s := by
    have hd1 : HasDerivAt h1 (h2 s) s := hasDerivAt_barA1D c a l s
    have hd1n := hasDerivAt_comp_neg (hasDerivAt_barA1D c a l (-s))
    have hd2 : HasDerivAt h2 (h3 s) s := hasDerivAt_lse1D_two c a l s
    have hd2n := hasDerivAt_comp_neg (hasDerivAt_lse1D_two c a l (-s))
    have hsum2 := (hd2.fun_add hd2n).div_const 2
    have hsub1 := (hd1.fun_sub hd1n).div_const 2
    refine (((hasDerivAt_id' s).fun_mul hsum2).fun_sub hsub1).congr_deriv ?_
    dsimp only [h2, h3]; ring
  have hK'_le (s : ℝ) (hs : s ∈ Set.Icc 0 b) : ‖deriv K s‖ ≤ b ^ 2 * M4 := by
    rw [(hK_deriv s).deriv, Real.norm_eq_abs]
    have hmvt : ‖h3 s - h3 (-s)‖ ≤ M4 * ‖s - (-s)‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (f := h3) (s := Set.Icc (-s) s)
        (fun v _ ↦ (hasDerivAt_lse1D_three c a l v).differentiableAt)
        (fun v hv ↦ by
          rw [(hasDerivAt_lse1D_three c a l v).deriv]
          exact hh4_le v ⟨by linarith [hs.2, hv.1], by linarith [hs.2, hv.2]⟩)
        (convex_Icc (-s) s) (Set.left_mem_Icc.mpr (by linarith [hs.1]))
        (Set.right_mem_Icc.mpr (by linarith [hs.1]))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show |s - -s| = 2 * s by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [hs.1])]; ring] at hmvt
    calc |s * ((h3 s - h3 (-s)) / 2)|
        = s * (|h3 s - h3 (-s)| / 2) := by
          rw [abs_mul, abs_div, abs_of_nonneg hs.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ s * ((M4 * (2 * s)) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmvt (by norm_num)) hs.1
      _ = s ^ 2 * M4 := by ring
      _ ≤ b ^ 2 * M4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) hM4_nn
  have hK0 : K 0 = 0 := by simp [K]
  have hmvtK : ‖K b - K 0‖ ≤ (b ^ 2 * M4) * ‖b - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (f := K) (s := Set.Icc 0 b)
      (fun s _ ↦ (hK_deriv s).differentiableAt) hK'_le (convex_Icc 0 b)
      (Set.left_mem_Icc.mpr hb0) (Set.right_mem_Icc.mpr hb0)
  rw [hK0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0] at hmvtK
  have hb3 : b ^ 2 * M4 * b ≤ M4 := by
    calc b ^ 2 * M4 * b = b ^ 3 * M4 := by ring
      _ ≤ 1 ^ 3 * M4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hb1 3) hM4_nn
      _ = M4 := by ring
  exact hmvtK.trans hb3

end LogSumExp1D

/-! ### 2. Finite-Dimensional Gaussian-to-Rademacher Trigonometric Interpolation -/

section FiniteDimInterpolation

private lemma continuous_sum_univ {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private noncomputable def softmaxFin {I : Type*} [Fintype I] (l : ℝ) (z : I → ℝ) : ℝ :=
  l⁻¹ * Real.log (∑ p : I, Real.exp (l * z p))

private noncomputable def softmaxWtFin {I : Type*} [Fintype I] (l : ℝ) (z : I → ℝ)
    (p : I) : ℝ :=
  Real.exp (l * z p) / ∑ q : I, Real.exp (l * z q)

private lemma sum_exp_fin_pos {I : Type*} [Fintype I] [Nonempty I] (l : ℝ) (z : I → ℝ) :
    0 < ∑ p : I, Real.exp (l * z p) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWtFin_nonneg {I : Type*} [Fintype I] [Nonempty I] (l : ℝ) (z : I → ℝ)
    (p : I) : 0 ≤ softmaxWtFin l z p :=
  div_nonneg (Real.exp_pos _).le (sum_exp_fin_pos l z).le

private lemma softmaxWtFin_le_one {I : Type*} [Fintype I] [Nonempty I] (l : ℝ) (z : I → ℝ)
    (p : I) : softmaxWtFin l z p ≤ 1 :=
  (div_le_one (sum_exp_fin_pos l z)).mpr (Finset.single_le_sum (f := fun q ↦ Real.exp (l * z q))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ p))

private lemma sum_softmaxWtFin {I : Type*} [Fintype I] [Nonempty I] (l : ℝ) (z : I → ℝ) :
    ∑ p : I, softmaxWtFin l z p = 1 := by
  simp only [softmaxWtFin, ← Finset.sum_div]
  exact div_self (sum_exp_fin_pos l z).ne'

private lemma sup'_le_softmaxFin {I : Type*} [Fintype I] [Nonempty I] {l : ℝ} (hl : 0 < l)
    (z : I → ℝ) : Finset.univ.sup' Finset.univ_nonempty z ≤ softmaxFin l z := by
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hlog : l * z p₀ ≤ Real.log (∑ p : I, Real.exp (l * z p)) := by
    rw [← Real.log_exp (l * z p₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun q ↦ Real.exp (l * z q))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ p₀))
  rw [hp₀, softmaxFin, mul_comm l⁻¹]
  exact (le_mul_inv_iff₀ hl).mpr (by linarith)

private lemma softmaxFin_le_sup'_add {I : Type*} [Fintype I] [Nonempty I] {l : ℝ} (hl : 0 < l)
    (z : I → ℝ) :
    softmaxFin l z ≤ Finset.univ.sup' Finset.univ_nonempty z + l⁻¹ * Real.log (Fintype.card I) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hsum : ∑ p : I, Real.exp (l * z p) ≤ (Fintype.card I : ℝ) * Real.exp (l * M) :=
    calc ∑ p : I, Real.exp (l * z p) ≤ ∑ _ : I, Real.exp (l * M) := Finset.sum_le_sum fun p _ ↦
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ p)) hl.le)
      _ = (Fintype.card I : ℝ) * Real.exp (l * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ p : I, Real.exp (l * z p)) ≤ Real.log (Fintype.card I) + l * M :=
    (Real.log_le_log (sum_exp_fin_pos l z) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [softmaxFin]
  calc l⁻¹ * Real.log (∑ p : I, Real.exp (l * z p)) ≤ l⁻¹ * (Real.log (Fintype.card I) + l * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hl.le)
    _ = M + l⁻¹ * Real.log (Fintype.card I) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, add_comm]

private lemma hasDerivAt_softmaxFin {I : Type*} [Fintype I] [Nonempty I] {l : ℝ} (hl : 0 < l)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ p, HasDerivAt (f p) (f' p) t) :
    HasDerivAt (fun s ↦ softmaxFin l fun p ↦ f p s)
      (∑ p : I, softmaxWtFin l (fun q ↦ f q t) p * f' p) t := by
  have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ ((hf p).const_mul l).exp
  have hlog := (hsum.log (sum_exp_fin_pos l (fun q ↦ f q t)).ne').const_mul l⁻¹
  refine hlog.congr_deriv ?_
  dsimp only [softmaxWtFin]
  have hS : ∑ q : I, Real.exp (l * f q t) ≠ 0 := (sum_exp_fin_pos l (fun q ↦ f q t)).ne'
  have hrhs : ∑ p : I, Real.exp (l * f p t) / (∑ q : I, Real.exp (l * f q t)) * f' p =
      (∑ p : I, Real.exp (l * f p t) * f' p) / ∑ q : I, Real.exp (l * f q t) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrhs]
  have hlne : l ≠ 0 := hl.ne'
  field_simp [hS]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_softmaxWtFin {I : Type*} [Fintype I] [Nonempty I] (l : ℝ)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ q, HasDerivAt (f q) (f' q) t) (p : I) :
    HasDerivAt (fun s ↦ softmaxWtFin l (fun q ↦ f q s) p)
      (l * softmaxWtFin l (fun q ↦ f q t) p *
        (f' p - ∑ q : I, softmaxWtFin l (fun r ↦ f r t) q * f' q)) t := by
  have hnum := ((hf p).const_mul l).exp
  have hden := HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦ ((hf q).const_mul l).exp
  have hS : ∑ q : I, Real.exp (l * f q t) ≠ 0 := (sum_exp_fin_pos l (fun q ↦ f q t)).ne'
  refine (hnum.fun_div hden hS).congr_deriv ?_
  dsimp only [softmaxWtFin]
  have hsum_eq : ∑ q : I, Real.exp (l * f q t) * (l * f' q) =
      l * ∑ q : I, Real.exp (l * f q t) * f' q := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum_eq]
  have hrhs : ∑ q : I, Real.exp (l * f q t) / (∑ r : I, Real.exp (l * f r t)) * f' q =
      (∑ q : I, Real.exp (l * f q t) * f' q) / ∑ r : I, Real.exp (l * f r t) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hrhs]
  field_simp [hS]

private lemma integrable_abs_eval_pi {d : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable abs ν) (i : Fin d) :
    Integrable (fun x : Fin d → ℝ ↦ |x i|) (Measure.pi fun _ : Fin d ↦ ν) :=
  (measurePreserving_eval (fun _ : Fin d ↦ ν) i).integrable_comp_of_integrable hν

private lemma integrable_sup'_linear_pi {m d : ℕ} [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable abs ν)
    (w : Fin m → Fin d → ℝ) :
    Integrable (fun g : Fin d → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun p ↦ ∑ i : Fin d, w p i * g i)
      (Measure.pi fun _ : Fin d ↦ ν) := by
  refine (integrable_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_eval_pi hν i).const_mul |w p i|).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  obtain ⟨p₀, _, hp₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun p ↦ ∑ i : Fin d, w p i * g i
  rw [Real.norm_eq_abs, hp₀]
  calc |∑ i : Fin d, w p₀ i * g i|
      ≤ ∑ i : Fin d, |w p₀ i| * |g i| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ p : Fin m, ∑ i : Fin d, |w p i| * |g i| :=
        Finset.single_le_sum (f := fun p ↦ ∑ i : Fin d, |w p i| * |g i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ p₀)

private lemma rademacher_pi_update_integral {d : ℕ} (i : Fin d)
    (ψ : (Fin d → ℝ) → ℝ) (hψ : Continuous ψ) (hψ_bdd : ∃ M, ∀ ε, |ψ ε| ≤ M) :
    ∫ ε : Fin d → ℝ, ε i * ψ ε
        ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) =
      ∫ ε : Fin d → ℝ, (ψ (Function.update ε i 1) - ψ (Function.update ε i (-1))) / 2
        ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  let γ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ γ
  obtain ⟨M, hM⟩ := hψ_bdd
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin d ↦ γ) i
  have hcont : Continuous (fun ε : Fin d → ℝ ↦ ε i * ψ ε) := (continuous_apply i).mul hψ
  have hint : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ q.2 * ψ (Function.update q.1 i q.2))
      (μ.prod γ) :=
    (((TauCeti.Probability.integrable_rademacherMeasure abs).comp_snd (μ := μ)).const_mul M).mono'
      (continuous_snd.mul (hψ.comp (continuous_fst.update i continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
  conv_lhs =>
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  simp only [Function.update_self]
  conv_lhs =>
    rw [integral_prod (fun q : (Fin d → ℝ) × ℝ ↦ q.2 * ψ (Function.update q.1 i q.2)) hint]
  change (∫ ε : Fin d → ℝ, ∫ x : ℝ, x * ψ (Function.update ε i x) ∂γ ∂μ) =
    ∫ ε : Fin d → ℝ, (ψ (Function.update ε i 1) - ψ (Function.update ε i (-1))) / 2 ∂μ
  congr 1; ext ε
  rw [TauCeti.Probability.integral_rademacherMeasure]; simp only [smul_eq_mul]; ring

private lemma rademacher_pi_update_avg_integral {d : ℕ} (i : Fin d)
    (ψ : (Fin d → ℝ) → ℝ) (hψ : Continuous ψ) (hψ_bdd : ∃ M, ∀ ε, |ψ ε| ≤ M) :
    ∫ ε : Fin d → ℝ, ψ ε
        ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) =
      ∫ ε : Fin d → ℝ, (ψ (Function.update ε i 1) + ψ (Function.update ε i (-1))) / 2
        ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  let γ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ γ
  obtain ⟨M, hM⟩ := hψ_bdd
  have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin d ↦ γ) i
  have hint : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ ψ (Function.update q.1 i q.2)) (μ.prod γ) :=
    (integrable_const M).mono'
      (hψ.comp (continuous_fst.update i continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hM _)
  conv_lhs =>
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hψ.aestronglyMeasurable,
      integral_prod (fun q : (Fin d → ℝ) × ℝ ↦ ψ (Function.update q.1 i q.2)) hint]
  change (∫ ε : Fin d → ℝ, ∫ x : ℝ, ψ (Function.update ε i x) ∂γ ∂μ) =
    ∫ ε : Fin d → ℝ, (ψ (Function.update ε i 1) + ψ (Function.update ε i (-1))) / 2 ∂μ
  congr 1; ext ε
  rw [TauCeti.Probability.integral_rademacherMeasure]; simp only [smul_eq_mul]; ring

private noncomputable def interpZ {m d : ℕ} (w : Fin m → Fin d → ℝ) (θ : ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) (p : Fin m) : ℝ :=
  Real.sin θ * (∑ i : Fin d, w p i * x.1 i) + Real.cos θ * (∑ i : Fin d, w p i * x.2 i)

private noncomputable def interpCOf {m d : ℕ} (w : Fin m → Fin d → ℝ) (θ : ℝ)
    (g ε : Fin d → ℝ) (i : Fin d) (p : Fin m) : ℝ :=
  Real.sin θ * (∑ j : Fin d, w p j * g j) +
    Real.cos θ * ∑ j ∈ Finset.univ.erase i, w p j * ε j

private noncomputable def avgMu2 {m d : ℕ} (w : Fin m → Fin d → ℝ) (l θ : ℝ) (i : Fin d)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ) +
    l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (-Real.cos θ)) / 2

private noncomputable def diffBarA {m d : ℕ} (w : Fin m → Fin d → ℝ) (l θ : ℝ) (i : Fin d)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (barA1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l (Real.cos θ) -
    barA1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l (-Real.cos θ)) / 2

private lemma interpCOf_add_eq {m d : ℕ} (w : Fin m → Fin d → ℝ) (θ : ℝ)
    (g ε : Fin d → ℝ) (i : Fin d) (s : ℝ) (p : Fin m) :
    interpCOf w θ g ε i p + w p i * (Real.cos θ * s) =
      interpZ w θ (g, Function.update ε i s) p := by
  dsimp only [interpCOf, interpZ]
  have hupd : ∑ j : Fin d, w p j * Function.update ε i s j =
      w p i * s + ∑ j ∈ Finset.univ.erase i, w p j * ε j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w p j * Function.update ε i s j)
      (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hupd]; ring

private lemma interpCOf_update_self {m d : ℕ} (w : Fin m → Fin d → ℝ) (θ : ℝ)
    (g ε : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    interpCOf w θ g (Function.update ε i s) i = interpCOf w θ g ε i := by
  ext p; dsimp only [interpCOf]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma continuous_interpZ {m d : ℕ} (w : Fin m → Fin d → ℝ) (θ : ℝ) (p : Fin m) :
    Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ interpZ w θ x p) :=
  (continuous_const.mul (continuous_sum_univ fun i ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst))).add
    (continuous_const.mul (continuous_sum_univ fun i ↦
      continuous_const.mul ((continuous_apply i).comp continuous_snd)))

private lemma continuous_softmaxWtFin_interpZ {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (p : Fin m) :
    Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ softmaxWtFin l (interpZ w θ x) p) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_interpZ w θ p))).div
    (continuous_sum_univ fun q ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_interpZ w θ q)))
    fun x ↦ (sum_exp_fin_pos l (interpZ w θ x)).ne'

private lemma barA1D_interpCOf_eq {m d : ℕ} (w : Fin m → Fin d → ℝ) (l θ : ℝ)
    (g ε : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    barA1D (interpCOf w θ g ε i) (fun p ↦ w p i) l (Real.cos θ * s) =
      ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, Function.update ε i s)) p * w p i := by
  dsimp only [barA1D, wt1D, softmaxWtFin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [interpCOf_add_eq w θ g ε i s]

private lemma mu1D_two_interpCOf_eq {m d : ℕ} (w : Fin m → Fin d → ℝ) (l θ : ℝ)
    (g ε : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * s) =
      ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, Function.update ε i s)) p *
        (w p i - ∑ q : Fin m,
          softmaxWtFin l (interpZ w θ (g, Function.update ε i s)) q * w q i) ^ 2 := by
  rw [← barA1D_interpCOf_eq]
  dsimp only [mu1D, wt1D, softmaxWtFin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [interpCOf_add_eq w θ g ε i s]

private lemma continuous_barA1D_interpCOf_update {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) (s : ℝ) :
    Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      barA1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l (Real.cos θ * s)) := by
  simp_rw [barA1D_interpCOf_eq]
  exact continuous_sum_univ fun p ↦ ((continuous_softmaxWtFin_interpZ w l θ p).comp
    (continuous_fst.prodMk (continuous_snd.update i continuous_const))).mul continuous_const

private lemma continuous_mu1D_two_interpCOf_update {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) (s : ℝ) :
    Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * s)) := by
  simp_rw [mu1D_two_interpCOf_eq]
  have hwt (p : Fin m) : Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      softmaxWtFin l (interpZ w θ (x.1, Function.update x.2 i s)) p) :=
    (continuous_softmaxWtFin_interpZ w l θ p).comp
      (continuous_fst.prodMk (continuous_snd.update i continuous_const))
  exact continuous_const.mul (continuous_sum_univ fun p ↦ (hwt p).mul
    ((continuous_const.sub (continuous_sum_univ fun q ↦ (hwt q).mul continuous_const)).pow 2))

private lemma continuous_mu1D_two_interpCOf_self {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) :
    Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i)) := by
  have hrew : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i)) =
      fun x ↦ l * ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
        (w p i - ∑ q : Fin m, softmaxWtFin l (interpZ w θ x) q * w q i) ^ 2 := by
    ext x; simpa only [Function.update_eq_self] using
      congrArg (l * ·) (mu1D_two_interpCOf_eq w l θ x.1 x.2 i (x.2 i))
  rw [hrew]
  exact continuous_const.mul (continuous_sum_univ fun p ↦
    (continuous_softmaxWtFin_interpZ w l θ p).mul ((continuous_const.sub
      (continuous_sum_univ fun q ↦
        (continuous_softmaxWtFin_interpZ w l θ q).mul continuous_const)).pow 2))

private lemma continuous_mu1D_two_interpCOf_fst {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) (ε : Fin d → ℝ) :
    Continuous (fun g : Fin d → ℝ ↦
      l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i)) := by
  have hrew : (fun g : Fin d → ℝ ↦
      l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i)) =
      fun g ↦ l * ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p *
        (w p i - ∑ q : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) q * w q i) ^ 2 := by
    ext g; simpa only [Function.update_eq_self] using
      congrArg (l * ·) (mu1D_two_interpCOf_eq w l θ g ε i (ε i))
  rw [hrew]
  have hwt (p : Fin m) : Continuous (fun g : Fin d → ℝ ↦ softmaxWtFin l (interpZ w θ (g, ε)) p) :=
    (continuous_softmaxWtFin_interpZ w l θ p).comp (continuous_id.prodMk continuous_const)
  exact continuous_const.mul (continuous_sum_univ fun p ↦ (hwt p).mul
    ((continuous_const.sub (continuous_sum_univ fun q ↦ (hwt q).mul continuous_const)).pow 2))

private lemma continuous_mu1D_two_interpCOf_snd {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) (g : Fin d → ℝ) :
    Continuous (fun ε : Fin d → ℝ ↦
      l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i)) := by
  have hrew : (fun ε : Fin d → ℝ ↦
      l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i)) =
      fun ε ↦ l * ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p *
        (w p i - ∑ q : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) q * w q i) ^ 2 := by
    ext ε; simpa only [Function.update_eq_self] using
      congrArg (l * ·) (mu1D_two_interpCOf_eq w l θ g ε i (ε i))
  rw [hrew]
  have hwt (p : Fin m) : Continuous (fun ε : Fin d → ℝ ↦ softmaxWtFin l (interpZ w θ (g, ε)) p) :=
    (continuous_softmaxWtFin_interpZ w l θ p).comp (continuous_const.prodMk continuous_id)
  exact continuous_const.mul (continuous_sum_univ fun p ↦ (hwt p).mul
    ((continuous_const.sub (continuous_sum_univ fun q ↦ (hwt q).mul continuous_const)).pow 2))

private lemma integrable_interp_X_sum {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) :
    Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i))
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) :=
  integrable_finsetSum Finset.univ fun p _ ↦
    (((integrable_abs_eval_pi (TauCeti.Probability.integrable_abs_gaussianReal 0 1) i).comp_fst
      (ν := Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)).const_mul
        |w p i|).mono'
      (((continuous_softmaxWtFin_interpZ w l θ p).mul
        (continuous_const.mul ((continuous_apply i).comp continuous_fst))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWtFin_nonneg l (interpZ w θ x) p),
          abs_mul]
        exact mul_le_of_le_one_left (by positivity)
          (softmaxWtFin_le_one l (interpZ w θ x) p))

private lemma integrable_interp_Y_sum {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) :
    Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) :=
  integrable_finsetSum Finset.univ fun p _ ↦
    (((integrable_abs_eval_pi (TauCeti.Probability.integrable_rademacherMeasure abs) i).comp_snd
      (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).const_mul |w p i|).mono'
      (((continuous_softmaxWtFin_interpZ w l θ p).mul
        (continuous_const.mul ((continuous_apply i).comp continuous_snd))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWtFin_nonneg l (interpZ w θ x) p),
          abs_mul]
        exact mul_le_of_le_one_left (by positivity)
          (softmaxWtFin_le_one l (interpZ w θ x) p))

private lemma integrable_mu1D_interpCOf_self {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (hinf : ∀ p i, |w p i| ≤ β) (θ : ℝ) (i : Fin d) :
    Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i))
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) :=
  (integrable_const (l * (4 * β ^ 2))).mono'
    (continuous_mu1D_two_interpCOf_self w l θ i).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl, abs_of_nonneg (mu1D_two_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left
        (mu1D_two_le_four_sq (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) (fun p ↦ hinf p i) _) hl)

private lemma integrable_interp_avgMu2 {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (hinf : ∀ p i, |w p i| ≤ β) (θ : ℝ) (i : Fin d) :
    Integrable (avgMu2 w l θ i)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) := by
  have hc1 : Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ)) := by
    simpa only [mul_one] using continuous_mu1D_two_interpCOf_update w l θ i 1
  have hcm1 : Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (-Real.cos θ)) := by
    simpa only [mul_neg_one] using continuous_mu1D_two_interpCOf_update w l θ i (-1)
  refine (integrable_const (l * (4 * β ^ 2))).mono'
    ((hc1.add hcm1).div_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [avgMu2]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (add_nonneg (mul_nonneg hl (mu1D_two_nonneg _ _ _ _))
      (mul_nonneg hl (mu1D_two_nonneg _ _ _ _)))]
  have h1 := mul_le_mul_of_nonneg_left
    (mu1D_two_le_four_sq (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i)
      (fun p ↦ hinf p i) (l := l) (Real.cos θ)) hl
  have h2 := mul_le_mul_of_nonneg_left
    (mu1D_two_le_four_sq (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i)
      (fun p ↦ hinf p i) (l := l) (-Real.cos θ)) hl
  linarith

private lemma integrable_interp_diffBarA {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {β : ℝ} (hinf : ∀ p i, |w p i| ≤ β) (l θ : ℝ) (i : Fin d) :
    Integrable (diffBarA w l θ i)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) := by
  have hb1 : Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      barA1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l (Real.cos θ)) := by
    simpa only [mul_one] using continuous_barA1D_interpCOf_update w l θ i 1
  have hbm1 : Continuous (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      barA1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l (-Real.cos θ)) := by
    simpa only [mul_neg_one] using continuous_barA1D_interpCOf_update w l θ i (-1)
  refine (integrable_const β).mono' ((hb1.sub hbm1).div_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [diffBarA]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 := abs_barA1D_le (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) (l := l)
    (fun p ↦ hinf p i) (Real.cos θ)
  have h2 := abs_barA1D_le (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) (l := l)
    (fun p ↦ hinf p i) (-Real.cos θ)
  linarith [(abs_sub _ _).trans (add_le_add h1 h2)]

private lemma hasDerivAt_fG_update {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    (l θ : ℝ) (i : Fin d) (g ε : Fin d → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ p : Fin m, softmaxWtFin l (interpZ w θ (Function.update g i s, ε)) p * w p i)
      (Real.sin θ * (l * mu1D (interpCOf w θ (Function.update g i t) ε i)
        (fun p ↦ w p i) l 2 (Real.cos θ * ε i))) t := by
  have hZ_der (p : Fin m) :
      HasDerivAt (fun s ↦ interpZ w θ (Function.update g i s, ε) p) (Real.sin θ * w p i) t := by
    have hdecomp (s : ℝ) : interpZ w θ (Function.update g i s, ε) p =
        Real.sin θ * (w p i * s + ∑ j ∈ Finset.univ.erase i, w p j * g j) +
          Real.cos θ * ∑ j : Fin d, w p j * ε j := by
      dsimp only [interpZ]; congr 2
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w p j * Function.update g i s j)
        (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hlin : HasDerivAt (fun s ↦ Real.sin θ * (w p i * s +
        ∑ j ∈ Finset.univ.erase i, w p j * g j) + Real.cos θ * ∑ j : Fin d, w p j * ε j)
        (Real.sin θ * w p i) t := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' t).const_mul (w p i)).add_const _).const_mul
          (Real.sin θ)).add_const _
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall hdecomp)
  have hfG_der := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
    (hasDerivAt_softmaxWtFin l hZ_der p).mul_const (w p i)
  refine hfG_der.congr_deriv ?_
  rw [show mu1D (interpCOf w θ (Function.update g i t) ε i) (fun p ↦ w p i) l 2
      (Real.cos θ * ε i) = ∑ p : Fin m, softmaxWtFin l (interpZ w θ (Function.update g i t, ε)) p *
        (w p i - ∑ q : Fin m, softmaxWtFin l (interpZ w θ (Function.update g i t, ε)) q *
          w q i) ^ 2 by
    simpa only [Function.update_eq_self] using
      mu1D_two_interpCOf_eq w l θ (Function.update g i t) ε i (ε i)]
  let wt := softmaxWtFin l (interpZ w θ (Function.update g i t, ε))
  let bw := ∑ q : Fin m, wt q * w q i
  have hwt_sum : ∑ p : Fin m, wt p = 1 := sum_softmaxWtFin l _
  have hid : ∑ p : Fin m, wt p * (w p i - bw) ^ 2 = (∑ p : Fin m, wt p * w p i ^ 2) - bw ^ 2 := by
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha1 : ∑ p : Fin m, wt p * (2 * w p i * bw) = 2 * bw ^ 2 := by
      have h' : ∀ p : Fin m, wt p * (2 * w p i * bw) = (2 * bw) * (wt p * w p i) :=
        fun _ ↦ by ring
      simp_rw [h', ← Finset.mul_sum]; change _ = _; simp only [bw]; ring
    have ha2 : ∑ p : Fin m, wt p * bw ^ 2 = bw ^ 2 := by
      rw [← Finset.sum_mul, hwt_sum, one_mul]
    rw [ha1, ha2]; ring
  have hid2 : ∑ p : Fin m, l * wt p *
      (Real.sin θ * w p i - ∑ q : Fin m, wt q * (Real.sin θ * w q i)) * w p i =
      Real.sin θ * (l * ((∑ p : Fin m, wt p * w p i ^ 2) - bw ^ 2)) := by
    have h1 : ∑ q : Fin m, wt q * (Real.sin θ * w q i) = Real.sin θ * bw := by
      have h' : ∀ q : Fin m, wt q * (Real.sin θ * w q i) = Real.sin θ * (wt q * w q i) :=
        fun _ ↦ by ring
      simp_rw [h', ← Finset.mul_sum]; rfl
    have h2 : ∀ p : Fin m, l * wt p * (Real.sin θ * w p i - Real.sin θ * bw) * w p i =
        Real.sin θ * l * (wt p * w p i ^ 2) - Real.sin θ * l * bw * (wt p * w p i) :=
      fun _ ↦ by ring
    rw [h1]; simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change Real.sin θ * l * _ - Real.sin θ * l * bw * bw = _; ring
  rw [hid, hid2]

private lemma integral_gaussian_ibp_interp {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (hinf : ∀ p i, |w p i| ≤ β) (θ : ℝ) (i : Fin d) :
    ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i))
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
      Real.sin θ * ∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i)
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) := by
  have hX_int := integrable_interp_X_sum w l θ i
  have h_hess_int := integrable_mu1D_interpCOf_self w hl hinf θ i
  rw [integral_prod_symm _ hX_int, integral_prod_symm _ h_hess_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
  let fG : (Fin d → ℝ) → ℝ := fun g ↦ ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * w p i
  let gG : (Fin d → ℝ) → ℝ := fun g ↦
    Real.sin θ * (l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i))
  have hfG_eq (g : Fin d → ℝ) :
      ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * (w p i * g i) = g i * fG g := by
    dsimp only [fG]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hfG_eq]
  have hfG_cont : Continuous fG := continuous_sum_univ fun p ↦
    ((continuous_softmaxWtFin_interpZ w l θ p).comp (continuous_id.prodMk continuous_const)).mul
      continuous_const
  have hgG_cont : Continuous gG :=
    continuous_const.mul (continuous_mu1D_two_interpCOf_fst w l θ i ε)
  have hfG_bdd (g : Fin d → ℝ) : |fG g| ≤ β := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p : Fin m, |softmaxWtFin l (interpZ w θ (g, ε)) p * w p i|
        = ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * |w p i| :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [abs_mul, abs_of_nonneg (softmaxWtFin_nonneg _ _ _)]
      _ ≤ ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * β := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (hinf p i) (softmaxWtFin_nonneg _ _ _)
      _ = β := by rw [← Finset.sum_mul, sum_softmaxWtFin, one_mul]
  have hgG_bdd (g : Fin d → ℝ) : |gG g| ≤ |Real.sin θ| * (l * (4 * β ^ 2)) := by
    dsimp only [gG]
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (mu1D_two_nonneg _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mu1D_two_le_four_sq (interpCOf w θ g ε i) (fun p ↦ w p i) (fun p ↦ hinf p i) _) hl)
      (abs_nonneg _)
  rw [← integral_const_mul]
  exact _root_.TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal i
    hfG_cont hgG_cont hfG_bdd hgG_bdd (hasDerivAt_fG_update w l θ i · ε ·)

private lemma integral_rademacher_ker1D {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {l β : ℝ} (hl : 0 ≤ l) (hinf : ∀ p i, |w p i| ≤ β) (θ : ℝ) (i : Fin d) :
    (∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        l * mu1D (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i)
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ), avgMu2 w l θ i x
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure))) ∧
    (∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure)) =
      ∫ x : (Fin d → ℝ) × (Fin d → ℝ), diffBarA w l θ i x
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure))) := by
  have hi_mu_full := integrable_mu1D_interpCOf_self w hl hinf θ i
  have hi_mu_avg := integrable_interp_avgMu2 w hl hinf θ i
  have hi_Y_full := integrable_interp_Y_sum w l θ i
  have hi_b_diff := integrable_interp_diffBarA w hinf l θ i
  constructor
  · rw [integral_prod _ hi_mu_full, integral_prod (avgMu2 w l θ i) hi_mu_avg]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    let ψ : (Fin d → ℝ) → ℝ := fun ε ↦
      l * mu1D (interpCOf w θ g ε i) (fun p ↦ w p i) l 2 (Real.cos θ * ε i)
    have hψ_cont : Continuous ψ := continuous_mu1D_two_interpCOf_snd w l θ i g
    have hψ_bdd : ∃ M, ∀ ε, |ψ ε| ≤ M := ⟨l * (4 * β ^ 2), fun ε ↦ by
      dsimp only [ψ]; rw [abs_mul, abs_of_nonneg hl, abs_of_nonneg (mu1D_two_nonneg _ _ _ _)]
      exact mul_le_mul_of_nonneg_left
        (mu1D_two_le_four_sq (interpCOf w θ g ε i) (fun p ↦ w p i) (fun p ↦ hinf p i) _) hl⟩
    refine (rademacher_pi_update_avg_integral i ψ hψ_cont hψ_bdd).trans
      (integral_congr_ae (ae_of_all _ fun ε ↦ ?_))
    dsimp only [ψ, avgMu2]
    simp only [interpCOf_update_self, Function.update_self, mul_one, mul_neg_one]
  · rw [integral_prod _ hi_Y_full, integral_prod (diffBarA w l θ i) hi_b_diff]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    let ψ : (Fin d → ℝ) → ℝ := fun ε ↦
      barA1D (interpCOf w θ g ε i) (fun p ↦ w p i) l (Real.cos θ * ε i)
    have hψ_eq (ε : Fin d → ℝ) :
        ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * (w p i * ε i) = ε i * ψ ε := by
      dsimp only [ψ]
      rw [show barA1D (interpCOf w θ g ε i) (fun p ↦ w p i) l (Real.cos θ * ε i) =
          ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * w p i by
        simpa only [Function.update_eq_self] using barA1D_interpCOf_eq w l θ g ε i (ε i)]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hψ_eq]
    have hψ_cont : Continuous ψ := by
      have hrew : ψ = fun ε ↦ ∑ p : Fin m, softmaxWtFin l (interpZ w θ (g, ε)) p * w p i := by
        ext ε; simpa only [Function.update_eq_self] using barA1D_interpCOf_eq w l θ g ε i (ε i)
      rw [hrew]
      exact continuous_sum_univ fun p ↦
        ((continuous_softmaxWtFin_interpZ w l θ p).comp
          (continuous_const.prodMk continuous_id)).mul continuous_const
    have hψ_bdd : ∃ M, ∀ ε, |ψ ε| ≤ M := ⟨β, fun ε ↦
      abs_barA1D_le (interpCOf w θ g ε i) (fun p ↦ w p i) (fun p ↦ hinf p i) _⟩
    refine (rademacher_pi_update_integral i ψ hψ_cont hψ_bdd).trans
      (integral_congr_ae (ae_of_all _ fun ε ↦ ?_))
    dsimp only [ψ, diffBarA]
    simp only [interpCOf_update_self, Function.update_self, mul_one, mul_neg_one]

private lemma norm_deriv_phi_interp_le {m d : ℕ} [NeZero m] (w : Fin m → Fin d → ℝ)
    {l β : ℝ} (hl : 0 < l) (hinf : ∀ p i, |w p i| ≤ β)
    (hlβ : 12 * (l * β) ^ 2 * Real.exp (4 * l * β) ≤ 1 / 8)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    |∫ x : (Fin d → ℝ) × (Fin d → ℝ),
        (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
          (Real.cos θ * (∑ i : Fin d, w p i * x.1 i) -
           Real.sin θ * (∑ i : Fin d, w p i * x.2 i)))
        ∂((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure))| ≤
      (1 / 8 : ℝ) * ∫ g : Fin d → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun p ↦ ∑ i : Fin d, w p i * g i)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let μG : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let μR : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure
  let μ := μG.prod μR
  let X : Fin m → (Fin d → ℝ) → ℝ := fun p g ↦ ∑ i : Fin d, w p i * g i
  let G : ℝ := ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p ↦ X p g) ∂μG
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hF'_split :
      (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
          (Real.cos θ * X p x.1 - Real.sin θ * ∑ i : Fin d, w p i * x.2 i)) =
        fun x ↦ ∑ i : Fin d,
          (Real.cos θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i)) -
           Real.sin θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))) := by
    ext x; dsimp only [X]
    have hlhs : ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
        (Real.cos θ * ∑ i : Fin d, w p i * x.1 i - Real.sin θ * ∑ i : Fin d, w p i * x.2 i) =
        ∑ p : Fin m, ∑ i : Fin d, softmaxWtFin l (interpZ w θ x) p *
          (Real.cos θ * (w p i * x.1 i) - Real.sin θ * (w p i * x.2 i)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  let ker : Fin d → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun i x ↦
    Real.cos θ * avgMu2 w l θ i x - diffBarA w l θ i x
  have hterm_eq (i : Fin d) :
      ∫ x, (Real.cos θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i)) -
        Real.sin θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))) ∂μ =
        Real.sin θ * ∫ x, ker i x ∂μ := by
    have hX_i := integrable_interp_X_sum w l θ i
    have hY_i := integrable_interp_Y_sum w l θ i
    have hi_avg := integrable_interp_avgMu2 w hl.le hinf θ i
    have hi_b := integrable_interp_diffBarA w hinf l θ i
    have hG := integral_gaussian_ibp_interp w hl.le hinf θ i
    obtain ⟨hR1, hR2⟩ := integral_rademacher_ker1D w hl.le hinf θ i
    rw [integral_sub (hX_i.const_mul _) (hY_i.const_mul _), integral_const_mul, integral_const_mul,
      hG, hR1, hR2]
    have h_diff : ∫ x, ker i x ∂μ = Real.cos θ * (∫ x, avgMu2 w l θ i x ∂μ) -
        ∫ x, diffBarA w l θ i x ∂μ := by
      rw [integral_sub (hi_avg.const_mul (Real.cos θ)) hi_b, integral_const_mul]
    rw [h_diff]; ring
  have hker_bound (i : Fin d) :
      Real.sin θ * |∫ x, ker i x ∂μ| ≤
        (1 / 8 : ℝ) * ∫ x, (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i))
          ∂μ := by
    have hi_avg := integrable_interp_avgMu2 w hl.le hinf θ i
    have hi_ker : Integrable (ker i) μ :=
      (hi_avg.const_mul _).sub (integrable_interp_diffBarA w hinf l θ i)
    have havg_nn (x : (Fin d → ℝ) × (Fin d → ℝ)) : 0 ≤ avgMu2 w l θ i x :=
      div_nonneg (add_nonneg (mul_nonneg hl.le (mu1D_two_nonneg _ _ _ _))
        (mul_nonneg hl.le (mu1D_two_nonneg _ _ _ _))) (by norm_num)
    have hpt : ∀ x, ‖ker i x‖ ≤ (1 / 8 : ℝ) * avgMu2 w l θ i x := fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_lseKernel1D_le (interpCOf w θ x.1 x.2 i) (fun p ↦ w p i) hl.le
        (fun p ↦ hinf p i) hcos hcos1).trans (mul_le_mul_of_nonneg_right hlβ (havg_nn x))
    have habs_int : |∫ x, ker i x ∂μ| ≤ (1 / 8 : ℝ) * ∫ x, avgMu2 w l θ i x ∂μ := by
      calc |∫ x, ker i x ∂μ| ≤ ∫ x, ‖ker i x‖ ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (ker i)
        _ ≤ ∫ x, (1 / 8 : ℝ) * avgMu2 w l θ i x ∂μ :=
            integral_mono hi_ker.norm (hi_avg.const_mul _) hpt
        _ = (1 / 8 : ℝ) * ∫ x, avgMu2 w l θ i x ∂μ := integral_const_mul _ _
    have hR1 := (integral_rademacher_ker1D w hl.le hinf θ i).1
    have hG := integral_gaussian_ibp_interp w hl.le hinf θ i
    calc Real.sin θ * |∫ x, ker i x ∂μ|
        ≤ Real.sin θ * ((1 / 8 : ℝ) * ∫ x, avgMu2 w l θ i x ∂μ) :=
          mul_le_mul_of_nonneg_left habs_int hsin
      _ = (1 / 8 : ℝ) * (Real.sin θ * ∫ x, avgMu2 w l θ i x ∂μ) := by ring
      _ = (1 / 8 : ℝ) * (Real.sin θ * ∫ x, l * mu1D (interpCOf w θ x.1 x.2 i)
            (fun p ↦ w p i) l 2 (Real.cos θ * x.2 i) ∂μ) := by rw [← hR1]
      _ = (1 / 8 : ℝ) * ∫ x, (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i))
            ∂μ := by rw [hG]
  have hsum_X : ∑ i : Fin d, ∫ x, (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
      (w p i * x.1 i)) ∂μ ≤ G := by
    rw [← integral_finsetSum _ fun i _ ↦ integrable_interp_X_sum w l θ i]
    have hpt_sup : ∀ x : (Fin d → ℝ) × (Fin d → ℝ),
        (∑ i : Fin d, ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i)) ≤
          Finset.univ.sup' Finset.univ_nonempty fun p ↦ X p x.1 := fun x ↦ by
      calc ∑ i : Fin d, ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i)
          = ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * X p x.1 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only [X]; rw [Finset.mul_sum]
        _ ≤ ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
              (Finset.univ.sup' Finset.univ_nonempty fun q ↦ X q x.1) :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun q ↦ X q x.1) (Finset.mem_univ p)) (softmaxWtFin_nonneg _ _ _)
        _ = Finset.univ.sup' Finset.univ_nonempty fun q ↦ X q x.1 := by
            rw [← Finset.sum_mul, sum_softmaxWtFin, one_mul]
    have hG_int_G :=
      integrable_sup'_linear_pi (TauCeti.Probability.integrable_abs_gaussianReal 0 1) w
    have hG_int := hG_int_G.comp_fst (ν := μR)
    refine (integral_mono (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_interp_X_sum w l θ i) hG_int hpt_sup).trans_eq ?_
    rw [integral_prod _ hG_int]
    simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
  have hterm_int (i : Fin d) : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.cos θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.1 i)) -
        Real.sin θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))) μ :=
    ((integrable_interp_X_sum w l θ i).const_mul _).sub
      ((integrable_interp_Y_sum w l θ i).const_mul _)
  calc |∫ x, ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
          (Real.cos θ * X p x.1 - Real.sin θ * ∑ i : Fin d, w p i * x.2 i) ∂μ|
      = |∑ i : Fin d, ∫ x, (Real.cos θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
            (w p i * x.1 i)) - Real.sin θ *
          (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))) ∂μ| := by
        rw [hF'_split, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ ≤ ∑ i : Fin d, |∫ x, (Real.cos θ * (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
            (w p i * x.1 i)) - Real.sin θ *
          (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (w p i * x.2 i))) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, Real.sin θ * |∫ x, ker i x ∂μ| := Finset.sum_congr rfl fun i _ ↦ by
        rw [hterm_eq i, abs_mul, abs_of_nonneg hsin]
    _ ≤ ∑ i : Fin d, (1 / 8 : ℝ) * ∫ x, (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
          (w p i * x.1 i)) ∂μ := Finset.sum_le_sum fun i _ ↦ hker_bound i
    _ = (1 / 8 : ℝ) * ∑ i : Fin d, ∫ x, (∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p *
          (w p i * x.1 i)) ∂μ := by rw [← Finset.mul_sum]
    _ ≤ (1 / 8 : ℝ) * G := mul_le_mul_of_nonneg_left hsum_X (by norm_num)

/-- Finite-dimensional Rademacher Sudakov minoration via smooth log-sum-exp interpolation from
Gaussian Sudakov minoration (`sudakov_minoration`): for `m ≥ 2` vectors `w : Fin m → Fin d → ℝ` at
pairwise Euclidean distance `≥ a / 2` and coordinate magnitude `≤ β`, with interpolation
parameter `l > 0` satisfying `12 (l β)² exp(4 l β) ≤ 1/8` and
`l⁻¹ log m ≤ a √(log m) / 800`, the Rademacher expected maximum is at least `a √(log m) / 1600`. -/
theorem rademacher_pi_sudakov_minoration {m d : ℕ} (hm : 2 ≤ m)
    {a β l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (w : Fin m → Fin d → ℝ)
    (hsep : ∀ p q : Fin m, p ≠ q → a / 2 ≤ euclideanDist d (w p) (w q))
    (hinf : ∀ p : Fin m, ∀ i : Fin d, |w p i| ≤ β)
    (hlβ : 12 * (l * β) ^ 2 * Real.exp (4 * l * β) ≤ 1 / 8)
    (hlog : l⁻¹ * Real.log m ≤ (a * Real.sqrt (Real.log m)) / 800) :
    (a * Real.sqrt (Real.log m)) / 1600 ≤
      ∫ ε : Fin d → ℝ,
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun p ↦ ∑ i : Fin d, w p i * ε i)
        ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let μG : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let μR : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure
  let μ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := μG.prod μR
  let X : Fin m → (Fin d → ℝ) → ℝ := fun p g ↦ ∑ i : Fin d, w p i * g i
  let Y : Fin m → (Fin d → ℝ) → ℝ := fun p ε ↦ ∑ i : Fin d, w p i * ε i
  let φ : ℝ → ℝ := fun θ ↦ ∫ x, softmaxFin l (interpZ w θ x) ∂μ
  let G : ℝ := ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p ↦ X p g) ∂μG
  let R : ℝ := ∫ ε, (Finset.univ.sup' Finset.univ_nonempty fun p ↦ Y p ε) ∂μR
  have hw_inj : Function.Injective w := fun p q hpq ↦ by
    by_contra hne; have h := hsep p q hne; rw [hpq, euclideanDist_self] at h; linarith
  have hW_sep : ∀ u ∈ Finset.univ.image w, ∀ v ∈ Finset.univ.image w,
      u ≠ v → a / 2 ≤ euclideanDist d u v := by
    intro u hu v hv huv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact hsep p q fun hpq ↦ huv (congrArg w hpq)
  have hG_lb : a * Real.sqrt (Real.log m) / 400 ≤ G := by
    have hsud := sudakov_minoration d (Finset.univ.image w) (by positivity) hW_sep
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin,
      gaussianWidth_def, dite_eq_left (Finset.univ_nonempty.image w)] at hsud
    have hsup_eq : ∀ g : Fin d → ℝ,
        (Finset.univ.image w).sup' (Finset.univ_nonempty.image w) (fun t ↦ ∑ i, g i * t i) =
          Finset.univ.sup' Finset.univ_nonempty fun p ↦ X p g := fun g ↦ by
      rw [Finset.sup'_image]; congr 1; funext p
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hsup_eq] at hsud; linarith
  have hG_nn : 0 ≤ G :=
    le_trans (mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (by norm_num)) hG_lb
  have hdom_int : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ∑ p : Fin m, (|X p x.1| + |Y p x.2|)) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦ by
      have hX : Integrable (fun g ↦ |X p g|) μG :=
        (integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_abs_eval_pi (TauCeti.Probability.integrable_abs_gaussianReal 0 1) i).const_mul
            |w p i|).mono'
          (by dsimp [X]; fun_prop : Continuous _).aestronglyMeasurable
          (ae_of_all _ fun g ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
      have hY : Integrable (fun ε ↦ |Y p ε|) μR :=
        (integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_abs_eval_pi (TauCeti.Probability.integrable_rademacherMeasure abs)
            i).const_mul |w p i|).mono'
          (by dsimp [Y]; fun_prop : Continuous _).aestronglyMeasurable
          (ae_of_all _ fun ε ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
      exact (hX.comp_fst (ν := μR)).add (hY.comp_snd (μ := μG))
  have hsoft_cont (θ : ℝ) : Continuous (fun x ↦ softmaxFin l (interpZ w θ x)) :=
    continuous_const.mul (Continuous.log
      (continuous_sum_univ fun p ↦ Real.continuous_exp.comp
        (continuous_const.mul (continuous_interpZ w θ p)))
      fun x ↦ (sum_exp_fin_pos l (interpZ w θ x)).ne')
  have hF_int (θ : ℝ) : Integrable (fun x ↦ softmaxFin l (interpZ w θ x)) μ := by
    have hC : 0 ≤ l⁻¹ * Real.log m :=
      mul_nonneg (inv_nonneg.mpr hl.le) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
    refine (hdom_int.add (integrable_const (l⁻¹ * Real.log m))).mono'
      (hsoft_cont θ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (interpZ w θ x)
    have hM : |Finset.univ.sup' Finset.univ_nonempty (interpZ w θ x)| ≤
        ∑ p : Fin m, (|X p x.1| + |Y p x.2|) := by
      rw [hp₀]
      calc |Real.sin θ * X p₀ x.1 + Real.cos θ * Y p₀ x.2|
          ≤ |Real.sin θ * X p₀ x.1| + |Real.cos θ * Y p₀ x.2| := abs_add_le _ _
        _ = |Real.sin θ| * |X p₀ x.1| + |Real.cos θ| * |Y p₀ x.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |X p₀ x.1| + 1 * |Y p₀ x.2| := add_le_add
            (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _))
        _ = |X p₀ x.1| + |Y p₀ x.2| := by ring
        _ ≤ ∑ p : Fin m, (|X p x.1| + |Y p x.2|) := Finset.single_le_sum
            (f := fun p ↦ |X p x.1| + |Y p x.2|)
            (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p₀)
    have hs1 := sup'_le_softmaxFin hl (interpZ w θ x)
    have hs2 := softmaxFin_le_sup'_add hl (interpZ w θ x)
    rw [Fintype.card_fin] at hs2
    constructor <;> linarith [(abs_le.mp hM).1, (abs_le.mp hM).2]
  let F' : ℝ → (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun θ x ↦
    ∑ p : Fin m, softmaxWtFin l (interpZ w θ x) p * (Real.cos θ * X p x.1 - Real.sin θ * Y p x.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ x, F' θ x ∂μ) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_sum_univ fun p ↦
        (continuous_softmaxWtFin_interpZ w l θ p).mul
          ((continuous_const.mul (by dsimp [X]; fun_prop)).sub
            (continuous_const.mul (by dsimp [Y]; fun_prop)))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsoft_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun x t _ ↦ ?_) hdom_int
      (ae_of_all _ fun x t _ ↦ hasDerivAt_softmaxFin hl fun p ↦ ?_)).2
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (softmaxWtFin_nonneg l (interpZ w t x) p)]
      refine (mul_le_of_le_one_left (abs_nonneg _)
        (softmaxWtFin_le_one l (interpZ w t x) p)).trans ?_
      calc |Real.cos t * X p x.1 - Real.sin t * Y p x.2|
          ≤ |Real.cos t * X p x.1| + |Real.sin t * Y p x.2| := abs_sub _ _
        _ = |Real.cos t| * |X p x.1| + |Real.sin t| * |Y p x.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |X p x.1| + 1 * |Y p x.2| := add_le_add
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _))
        _ = |X p x.1| + |Y p x.2| := by ring
    · rw [show (fun t' ↦ interpZ w t' x p) = fun t' ↦ Real.sin t' * X p x.1 + Real.cos t' * Y p x.2
        from rfl]
      exact (((Real.hasDerivAt_sin t).mul_const (X p x.1)).fun_add
        ((Real.hasDerivAt_cos t).mul_const (Y p x.2))).congr_deriv (by ring)
  have hmvt : |φ (Real.pi / 2) - φ 0| ≤ (1 / 4 : ℝ) * G := by
    have hbd := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt)
      (fun θ hθ ↦ by
        rw [(hderiv_φ θ).deriv, Real.norm_eq_abs]
        exact norm_deriv_phi_interp_le w hl hinf hlβ hθ)
      (convex_Icc 0 (Real.pi / 2))
      (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos]))
      (Set.right_mem_Icc.mpr (by linarith [Real.pi_pos]))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)] at hbd
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    calc |φ (Real.pi / 2) - φ 0| ≤ (1 / 8 : ℝ) * G * (Real.pi / 2) := hbd
      _ ≤ (1 / 8 : ℝ) * G * 2 := by gcongr
      _ = (1 / 4 : ℝ) * G := by ring
  have hG_int_G := integrable_sup'_linear_pi (TauCeti.Probability.integrable_abs_gaussianReal 0 1) w
  have hR_int_R :=
    integrable_sup'_linear_pi (TauCeti.Probability.integrable_rademacherMeasure abs) w
  have hφ_pi : G ≤ φ (Real.pi / 2) := by
    have hG_int := hG_int_G.comp_fst (ν := μR)
    have hG_eq : G = ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun p ↦ X p x.1) ∂μ := by
      rw [integral_prod _ hG_int]
      simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
    rw [hG_eq]
    refine integral_mono hG_int (hF_int (Real.pi / 2)) fun x ↦ ?_
    rw [show interpZ w (Real.pi / 2) x = fun p ↦ X p x.1 by ext p; simp [interpZ, X]]
    exact sup'_le_softmaxFin hl _
  have hφ_0 : φ 0 ≤ R + l⁻¹ * Real.log m := by
    have hR_int := hR_int_R.comp_snd (μ := μG)
    have hR_eq : R + l⁻¹ * Real.log m =
        ∫ x, ((Finset.univ.sup' Finset.univ_nonempty fun p ↦ Y p x.2) + l⁻¹ * Real.log m) ∂μ := by
      rw [integral_add hR_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, integral_prod_symm _ hR_int]
      simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
    rw [hR_eq]
    refine integral_mono (hF_int 0) (hR_int.add (integrable_const _)) fun x ↦ ?_
    have hz0 : interpZ w 0 x = fun p ↦ Y p x.2 := by ext p; simp [interpZ, Y]
    simpa only [hz0, Fintype.card_fin] using softmaxFin_le_sup'_add hl (interpZ w 0 x)
  have h1 : φ (Real.pi / 2) - φ 0 ≤ (1 / 4 : ℝ) * G := (abs_le.mp hmvt).2
  change _ ≤ R
  linarith

/-- Non-vacuity witness for `rademacher_pi_sudakov_minoration` on `Fin (10 ^ 12) → ℝ` with
`m = 2`, `a = 10 ^ 6`, `β = 1`, `l = 1 / 100`. -/
private theorem rademacher_pi_sudakov_pair_witness :
    let d : ℕ := 10 ^ 12
    let w : Fin 2 → Fin d → ℝ := fun p _ ↦ if p = 0 then 0 else 1
    (∀ p q : Fin 2, p ≠ q → ((10 ^ 6 : ℝ) / 2) ≤ euclideanDist d (w p) (w q)) ∧
      (∀ p : Fin 2, ∀ i : Fin d, |w p i| ≤ (1 : ℝ)) ∧
      12 * ((1 / 100 : ℝ) * 1) ^ 2 * Real.exp (4 * (1 / 100) * 1) ≤ (1 / 8 : ℝ) ∧
      (1 / 100 : ℝ)⁻¹ * Real.log (2 : ℕ) ≤ ((10 ^ 6 : ℝ) * Real.sqrt (Real.log (2 : ℕ))) / 800 ∧
      0 < ((10 ^ 6 : ℝ) * Real.sqrt (Real.log (2 : ℕ))) / 1600 ∧
      ((10 ^ 6 : ℝ) * Real.sqrt (Real.log (2 : ℕ))) / 1600 ≤
        ∫ ε : Fin d → ℝ,
          (Finset.univ.sup' Finset.univ_nonempty fun p ↦ ∑ i : Fin d, w p i * ε i)
          ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  dsimp only
  let d : ℕ := 10 ^ 12
  let w : Fin 2 → Fin d → ℝ := fun p _ ↦ if p = 0 then 0 else 1
  have hsep : ∀ p q : Fin 2, p ≠ q → ((10 ^ 6 : ℝ) / 2) ≤ euclideanDist d (w p) (w q) := by
    intro p q hpq
    rw [euclideanDist_def]
    have hsq : ∑ _i : Fin d, (w p _i - w q _i) ^ 2 = (10 ^ 12 : ℝ) := by
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · simp [w, d]; norm_num
      · simp [w, d]; norm_num
      · exact absurd rfl hpq
    rw [hsq, show (10 ^ 12 : ℝ) = ((10 ^ 6 : ℝ)) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    norm_num
  have hinf : ∀ p : Fin 2, ∀ i : Fin d, |w p i| ≤ (1 : ℝ) := fun p _ ↦ by
    fin_cases p <;> simp [w]
  have hlβ : 12 * ((1 / 100 : ℝ) * 1) ^ 2 * Real.exp (4 * (1 / 100) * 1) ≤ (1 / 8 : ℝ) := by
    have hexp : Real.exp (4 * (1 / 100 : ℝ) * 1) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num : 4 * (1 / 100 : ℝ) * 1 ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    calc 12 * ((1 / 100 : ℝ) * 1) ^ 2 * Real.exp (4 * (1 / 100) * 1)
        ≤ 12 * ((1 / 100 : ℝ) * 1) ^ 2 * 3 := by gcongr
      _ ≤ 1 / 8 := by norm_num
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : (0.64 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_gt : (0.8 : ℝ) ≤ Real.sqrt (Real.log 2) := by
    rw [show (0.8 : ℝ) = Real.sqrt ((0.8 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog : (1 / 100 : ℝ)⁻¹ * Real.log (2 : ℕ) ≤
      ((10 ^ 6 : ℝ) * Real.sqrt (Real.log (2 : ℕ))) / 800 := by
    simp only [Nat.cast_ofNat]
    calc (1 / 100 : ℝ)⁻¹ * Real.log 2 = 100 * Real.log 2 := by norm_num
      _ ≤ 100 * 1 := by gcongr
      _ ≤ (10 ^ 6 : ℝ) * 0.8 / 800 := by norm_num
      _ ≤ (10 ^ 6 : ℝ) * Real.sqrt (Real.log 2) / 800 := by gcongr
  have hpos : 0 < ((10 ^ 6 : ℝ) * Real.sqrt (Real.log (2 : ℕ))) / 1600 := by
    simp only [Nat.cast_ofNat]
    exact div_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
  exact ⟨hsep, hinf, hlβ, hlog, hpos,
    rademacher_pi_sudakov_minoration le_rfl (by positivity) (by norm_num) w hsep hinf hlβ hlog⟩

end FiniteDimInterpolation

end PaperLib.ProbabilityTheory
