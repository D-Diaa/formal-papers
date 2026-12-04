/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost-Analytic Extensions and Scalar Helffer–Sjöstrand Representation

This module constructs smooth almost-analytic extensions of compactly supported smooth functions on
`ℝ` and proves the divergence-theorem strip identity and weighted $\partial_{\bar{z}}$ bounds
used by the Helffer–Sjöstrand functional calculus.

## Main declarations

* `HelfferSjostrand.hsCutoff`, `HelfferSjostrand.hsDerivBound`: standard smooth cutoff on `ℝ` equal
  to `1` on `[-1, 1]` and vanishing outside `(-2, 2)`, together with a uniform derivative bound.
* `HelfferSjostrand.almostAnalyticExt`, `HelfferSjostrand.dbarAlmostAnalyticExt`: order-`m`
  almost-analytic extension $\tilde{f}_m(x + iy)$ and its
  $\partial_{\bar{z}} = \frac{1}{2}(\partial_x + i\partial_y)$ derivative.
* `HelfferSjostrand.two_mul_dbarAlmostAnalyticExt_div_eq`,
  `HelfferSjostrand.strip_integral_dbar_div_pow`: exact divergence identity and strip reduction for
  `∂_z̄ f̃_m(x, y) / (x + iy - λ)^(p+1)`.
* `HelfferSjostrand.norm_dbarAlmostAnalyticExt_mul_inv_pow_le`,
  `HelfferSjostrand.integrable_dbarAlmostAnalyticExt_div_pow`: uniform weighted bound and Bochner
  integrability on `ℝ × ℝ` for `p + 1 ≤ m`.

## Source correspondence

* B. Helffer and J. Sjöstrand (1989), *Équation de Schrödinger avec champ magnétique et équation
  de Harper*, Lecture Notes in Phys. 345, Springer, pp. 118–197.
* E. B. Davies (1995), *Spectral Theory and Differential Operators*, Cambridge Univ. Press, §2.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace HelfferSjostrand

private lemma continuous_sum_range {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {n : ℕ} {f : ℕ → α → E}
    (hf : ∀ j, j < n → Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ Finset.range n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf n (Nat.lt_succ_self n))

section Cutoff

/-- Standard `C^∞` bump on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def hsBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth cutoff function on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def hsCutoff : ℝ → ℝ := hsBump

theorem hsCutoff_def : hsCutoff = (hsBump : ℝ → ℝ) := by rfl

theorem hsCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) hsCutoff := by
  rw [hsCutoff_def]
  exact hsBump.contDiff

theorem hsCutoff_continuous : Continuous hsCutoff := hsBump.continuous

theorem hsCutoff_nonneg (y : ℝ) : 0 ≤ hsCutoff y := hsBump.nonneg

theorem hsCutoff_le_one (y : ℝ) : hsCutoff y ≤ 1 := hsBump.le_one

theorem norm_hsCutoff_le_one (y : ℝ) : ‖hsCutoff y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hsCutoff_nonneg y)]
  exact hsCutoff_le_one y

theorem hsCutoff_eq_one_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) : hsCutoff y = 1 :=
  hsBump.one_of_mem_closedBall (by simpa [hsBump, Metric.mem_closedBall, Real.dist_eq] using hy)

theorem hsCutoff_eq_zero_of_two_le_abs {y : ℝ} (hy : 2 ≤ |y|) : hsCutoff y = 0 :=
  hsBump.zero_of_le_dist (by simpa [hsBump, Real.dist_eq] using hy)

theorem deriv_hsCutoff_eq_zero_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : deriv hsCutoff y = 0 := by
  have hev : hsCutoff =ᶠ[𝓝 y] 1 :=
    hsBump.eventuallyEq_one_of_mem_ball (by simpa [hsBump, Metric.mem_ball, Real.dist_eq] using hy)
  rw [hev.deriv_eq]
  simp

theorem deriv_hsCutoff_eq_zero_of_two_lt_abs {y : ℝ} (hy : 2 < |y|) : deriv hsCutoff y = 0 := by
  have hopen : IsOpen (Metric.closedBall (0 : ℝ) 2)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hymem : y ∈ (Metric.closedBall (0 : ℝ) 2)ᶜ := by
    simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using hy
  have hev : hsCutoff =ᶠ[𝓝 y] 0 := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hymem) fun t ht ↦ ?_
    have ht2 : 2 ≤ |t| := le_of_lt (by simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using ht)
    exact hsCutoff_eq_zero_of_two_le_abs ht2
  rw [hev.deriv_eq]
  simp

theorem continuous_deriv_hsCutoff : Continuous (deriv hsCutoff) := by
  have h1 : ContDiff ℝ (1 + 1 : ℕ) hsCutoff := hsCutoff_contDiff.of_le (by simp)
  exact h1.continuous_deriv (by norm_num)

theorem exists_bound_deriv_hsCutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖deriv hsCutoff y‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_deriv_hsCutoff.continuousOn (s := Set.Icc (-2 : ℝ) 2))
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : |y| ≤ 2
  · have hyIcc : y ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hy
    exact (hM₀ y hyIcc).trans (le_max_left _ _)
  · rw [deriv_hsCutoff_eq_zero_of_two_lt_abs (not_le.mp hy), norm_zero]
    exact le_max_right _ _

/-- Uniform upper bound on `‖deriv hsCutoff y‖` for `y : ℝ`. -/
def hsDerivBound : ℝ := Classical.choose exists_bound_deriv_hsCutoff

theorem hsDerivBound_nonneg : 0 ≤ hsDerivBound :=
  (Classical.choose_spec exists_bound_deriv_hsCutoff).1

theorem norm_deriv_hsCutoff_le (y : ℝ) : ‖deriv hsCutoff y‖ ≤ hsDerivBound :=
  (Classical.choose_spec exists_bound_deriv_hsCutoff).2 y

end Cutoff

section AlmostAnalyticDef

/-- Order-`m` almost-analytic extension of `f : ℝ → ℂ` to `ℂ ≃ ℝ × ℝ`:
`f̃_m(x, y) = hsCutoff(y) * ∑ j ≤ m, ((I * y)^j / j!) * f^{(j)}(x)`. -/
def almostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (hsCutoff y : ℂ) * ∑ j ∈ Finset.range (m + 1),
    ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x

theorem almostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    almostAnalyticExt m f x y =
      (hsCutoff y : ℂ) * ∑ j ∈ Finset.range (m + 1),
        ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x :=
  by rfl

/-- Cauchy–Riemann `∂_z̄ = (1/2)(∂_x + I ∂_y)` derivative of `almostAnalyticExt m f`:
`∂_z̄ f̃_m(x, y) = (1/2) hsCutoff(y) ((I y)^m / m!) f^{(m+1)}(x)`
`+ (I/2) hsCutoff'(y) ∑ j ≤ m, ((I y)^j / j!) f^{(j)}(x)`. -/
def dbarAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (hsCutoff y : ℂ) *
      ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) * iteratedDeriv (m + 1) f x +
    (I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
      ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x

theorem dbarAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dbarAlmostAnalyticExt m f x y =
      (1 / 2 : ℂ) * (hsCutoff y : ℂ) *
          ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) * iteratedDeriv (m + 1) f x +
        (I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x :=
  by rfl

@[simp]
theorem almostAnalyticExt_zero_right (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    almostAnalyticExt m f x 0 = f x := by
  rw [almostAnalyticExt_def, hsCutoff_eq_one_of_abs_le_one (by simp), Complex.ofReal_one,
    one_mul, Finset.sum_range_succ']
  simp

theorem almostAnalyticExt_eq_zero_of_two_le_abs (m : ℕ) (f : ℝ → ℂ) (x : ℝ) {y : ℝ}
    (hy : 2 ≤ |y|) : almostAnalyticExt m f x y = 0 := by
  rw [almostAnalyticExt_def, hsCutoff_eq_zero_of_two_le_abs hy, Complex.ofReal_zero, zero_mul]

theorem dbarAlmostAnalyticExt_eq_zero_of_two_lt_abs (m : ℕ) (f : ℝ → ℂ) (x : ℝ) {y : ℝ}
    (hy : 2 < |y|) : dbarAlmostAnalyticExt m f x y = 0 := by
  rw [dbarAlmostAnalyticExt_def, hsCutoff_eq_zero_of_two_le_abs hy.le,
    deriv_hsCutoff_eq_zero_of_two_lt_abs hy, Complex.ofReal_zero]
  ring

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport f)
    (j : ℕ) : iteratedDeriv j f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(hev.iteratedDeriv j).eq_of_nhds]
  simp

theorem almostAnalyticExt_eq_zero_of_notMem_tsupport (m : ℕ) {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (y : ℝ) : almostAnalyticExt m f x y = 0 := by
  rw [almostAnalyticExt_def]
  simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx]

theorem dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport (m : ℕ) {f : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport f) (y : ℝ) : dbarAlmostAnalyticExt m f x y = 0 := by
  rw [dbarAlmostAnalyticExt_def]
  simp [iteratedDeriv_eq_zero_of_notMem_tsupport hx]

/-- Pointwise partial derivative of `almostAnalyticExt m f` with respect to `x`. -/
def dxAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (hsCutoff y : ℂ) * ∑ j ∈ Finset.range (m + 1),
    ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x

theorem dxAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dxAlmostAnalyticExt m f x y =
      (hsCutoff y : ℂ) * ∑ j ∈ Finset.range (m + 1),
        ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x :=
  by rfl

/-- Pointwise partial derivative of `almostAnalyticExt m f` with respect to `y`. -/
def dyAlmostAnalyticExt (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
      ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x +
    (hsCutoff y : ℂ) * ∑ j ∈ Finset.range m,
      (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x

theorem dyAlmostAnalyticExt_def (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    dyAlmostAnalyticExt m f x y =
      ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x +
        (hsCutoff y : ℂ) * ∑ j ∈ Finset.range m,
          (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x :=
  by rfl

theorem two_mul_dbarAlmostAnalyticExt_eq (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    2 * dbarAlmostAnalyticExt m f x y =
      dxAlmostAnalyticExt m f x y + I * dyAlmostAnalyticExt m f x y := by
  rw [dbarAlmostAnalyticExt_def, dxAlmostAnalyticExt, dyAlmostAnalyticExt]
  have hI : I * I = (-1 : ℂ) := Complex.I_mul_I
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) +
        I * (∑ j ∈ Finset.range m,
          (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) =
      ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) * iteratedDeriv (m + 1) f x := by
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hneg : ∀ j ∈ Finset.range m,
        I * ((I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) =
        -(((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) := by
      intro j _
      calc I * ((I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x)
          = ((I * I) * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) *
              iteratedDeriv (j + 1) f x := by ring
        _ = -(((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) := by
            rw [hI]; ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
    ring
  calc 2 * ((1 / 2 : ℂ) * (hsCutoff y : ℂ) *
          ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) * iteratedDeriv (m + 1) f x +
        (I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x)
      = (hsCutoff y : ℂ) * (((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
          iteratedDeriv (m + 1) f x) +
        I * (((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x) := by ring
    _ = (hsCutoff y : ℂ) * ((∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) +
        I * (∑ j ∈ Finset.range m,
          (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x)) +
        I * (((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x) := by rw [← hsum]
    _ = _ := by ring

theorem hasDerivAt_almostAnalyticExt_fst {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ almostAnalyticExt m f t y) (dxAlmostAnalyticExt m f x y) x := by
  simp only [almostAnalyticExt, dxAlmostAnalyticExt]
  refine HasDerivAt.const_mul (hsCutoff y : ℂ) ?_
  refine HasDerivAt.fun_sum fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj_le) x
      ).hasDerivAt
  exact hd.const_mul ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ))

theorem hasDerivAt_almostAnalyticExt_snd (m : ℕ) (f : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ almostAnalyticExt m f x t) (dyAlmostAnalyticExt m f x y) y := by
  simp only [almostAnalyticExt, dyAlmostAnalyticExt]
  have hχ_diff : DifferentiableAt ℝ hsCutoff y :=
    hsCutoff_contDiff.differentiable (by simp) y
  have hχ : HasDerivAt (fun t : ℝ ↦ (hsCutoff t : ℂ)) ((deriv hsCutoff y : ℝ) : ℂ) y := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hχ_diff.hasDerivAt
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        ((I * (t : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x)
      (∑ j ∈ Finset.range m,
        (I * (I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv (j + 1) f x) y := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        HasDerivAt
          (fun t : ℝ ↦ ((I * (t : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x)
          (if j = 0 then 0 else
            (I * (I * (y : ℂ)) ^ (j - 1) / (Nat.factorial (j - 1) : ℂ)) *
              iteratedDeriv j f x) y := by
      intro j _
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
        exact hasDerivAt_const y (f x)
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have ht : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
            (hasDerivAt_id y)).const_mul I
        have hpow : HasDerivAt (fun t : ℝ ↦ (I * (t : ℂ)) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (I * (y : ℂ)) ^ k * I) y :=
          ht.pow (k + 1)
        have hdiv : HasDerivAt (fun t : ℝ ↦ (I * (t : ℂ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℂ))
            ((((k + 1 : ℕ) : ℂ) * (I * (y : ℂ)) ^ k * I) / (Nat.factorial (k + 1) : ℂ)) y :=
          hpow.div_const (Nat.factorial (k + 1) : ℂ)
        have hmul := hdiv.mul_const (iteratedDeriv (k + 1) f x)
        have hcoeff : (((k + 1 : ℕ) : ℂ) * (I * (y : ℂ)) ^ k * I) /
            (Nat.factorial (k + 1) : ℂ) =
            I * (I * (y : ℂ)) ^ k / (Nat.factorial k : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hk0]
        rwa [hcoeff] at hmul
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_range_succ']
    simp
  exact hχ.mul hsum

theorem continuous_dxAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dxAlmostAnalyticExt m f)) := by
  have hχ : Continuous (fun p : ℝ × ℝ ↦ (hsCutoff p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hsCutoff_continuous.comp continuous_snd)
  refine hχ.mul (continuous_sum_range fun j hj ↦ ?_)
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
  have hc : Continuous (iteratedDeriv (j + 1) f) :=
    hf.continuous_iteratedDeriv (j + 1) (Nat.cast_le.mpr (Nat.succ_le_succ hj_le))
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j).div_const
    _).mul (hc.comp continuous_fst)

theorem continuous_dyAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dyAlmostAnalyticExt m f)) := by
  have hχ : Continuous (fun p : ℝ × ℝ ↦ (hsCutoff p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hsCutoff_continuous.comp continuous_snd)
  have hdχ : Continuous (fun p : ℝ × ℝ ↦ ((deriv hsCutoff p.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_deriv_hsCutoff.comp continuous_snd)
  refine Continuous.add (hdχ.mul (continuous_sum_range fun j hj ↦ ?_))
    (hχ.mul (continuous_sum_range fun j hj ↦ ?_))
  · have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
    have hc : Continuous (iteratedDeriv j f) :=
      hf.continuous_iteratedDeriv j (Nat.cast_le.mpr (hj_le.trans (Nat.le_succ m)))
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).pow j).div_const
      _).mul (hc.comp continuous_fst)
  · have hc : Continuous (iteratedDeriv (j + 1) f) :=
      hf.continuous_iteratedDeriv (j + 1)
        (Nat.cast_le.mpr ((Nat.succ_le_of_lt hj).trans (Nat.le_succ m)))
    exact (((continuous_const.mul ((continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_snd)).pow j)).div_const _).mul
      (hc.comp continuous_fst))

theorem continuous_dbarAlmostAnalyticExt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    Continuous (Function.uncurry (dbarAlmostAnalyticExt m f)) := by
  have heq : Function.uncurry (dbarAlmostAnalyticExt m f) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℂ) * (dxAlmostAnalyticExt m f p.1 p.2 +
        I * dyAlmostAnalyticExt m f p.1 p.2) := by
    ext p
    rw [Function.uncurry_apply_pair, ← two_mul_dbarAlmostAnalyticExt_eq]
    ring
  rw [heq]
  exact continuous_const.mul
    ((continuous_dxAlmostAnalyticExt hf).add
      (continuous_const.mul (continuous_dyAlmostAnalyticExt hf)))

theorem hasDerivAt_almostAnalyticExt_div_fst {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (lam : ℝ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ almostAnalyticExt m f t y / ((t : ℂ) + I * (y : ℂ) - (lam : ℂ)))
      (dxAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) -
        almostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2) x := by
  have hden_ne : (x : ℂ) + I * (y : ℂ) - (lam : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hy] at him
  have hnum := hasDerivAt_almostAnalyticExt_fst hf x y
  have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (y : ℂ) - (lam : ℂ)) 1 x := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const
      (I * (y : ℂ))).sub_const (lam : ℂ)
  convert hnum.div hden hden_ne using 1
  field_simp [hden_ne]

theorem hasDerivAt_I_mul_almostAnalyticExt_div_snd (m : ℕ) (f : ℝ → ℂ)
    (lam : ℝ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ I * almostAnalyticExt m f x t / ((x : ℂ) + I * (t : ℂ) - (lam : ℂ)))
      (I * dyAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) +
        almostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2) y := by
  have hden_ne : (x : ℂ) + I * (y : ℂ) - (lam : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hy] at him
  have hnum := (hasDerivAt_almostAnalyticExt_snd m f x y).const_mul I
  have hden : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + I * (t : ℂ) - (lam : ℂ)) I y := by
    have ht : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul I
    simpa using ((hasDerivAt_const y (x : ℂ)).add ht).sub_const (lam : ℂ)
  convert hnum.div hden hden_ne using 1
  field_simp [hden_ne]
  linear_combination almostAnalyticExt m f x y * Complex.I_mul_I

theorem two_mul_dbarAlmostAnalyticExt_div_eq (m : ℕ) (f : ℝ → ℂ) (lam x y : ℝ) :
    2 * dbarAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) =
      (dxAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) -
        almostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2) +
      (I * dyAlmostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) +
        almostAnalyticExt m f x y / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2) := by
  rw [two_mul_dbarAlmostAnalyticExt_eq]
  ring

end AlmostAnalyticDef

section NormBounds

/-- Uniform upper bound on `‖dbarAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ p` for `p ≤ m`:
`‖dbarAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ p ≤`
`(1 / (2 * m!)) * 2^(m - p) * ‖f^{(m+1)}(x)‖`
`+ (1 / 2) * hsDerivBound * ∑ j ≤ m, (2^j / j!) * ‖f^{(j)}(x)‖`
for all `x : ℝ` and `y ≠ 0` with `|y| ≤ 2` (and `0` when `2 < |y|`). -/
theorem norm_dbarAlmostAnalyticExt_mul_inv_pow_le {m p : ℕ} (hpm : p ≤ m) (f : ℝ → ℂ)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ p ≤
      Set.indicator (Set.Icc (-2 : ℝ) 2) (fun _ ↦
        (1 / (2 * (Nat.factorial m : ℝ))) * (2 : ℝ) ^ (m - p) * ‖iteratedDeriv (m + 1) f x‖ +
        (1 / 2 : ℝ) * hsDerivBound * ∑ j ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖) y := by
  by_cases hy2 : 2 < |y|
  · have hy_not : y ∉ Set.Icc (-2 : ℝ) 2 := fun hmem ↦ by linarith [abs_le.mpr hmem]
    rw [dbarAlmostAnalyticExt_eq_zero_of_two_lt_abs m f x hy2, norm_zero, zero_mul,
      Set.indicator_of_notMem hy_not]
  · have hy_le : |y| ≤ 2 := not_lt.mp hy2
    have hy_mem : y ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hy_le
    rw [Set.indicator_of_mem hy_mem, dbarAlmostAnalyticExt_def]
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    have hIy : ‖I * (y : ℂ)‖ = |y| := by
      simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    have hterm1 :
        ‖(1 / 2 : ℂ) * (hsCutoff y : ℂ) * ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
          iteratedDeriv (m + 1) f x‖ * (|y|⁻¹) ^ p ≤
        (1 / (2 * (Nat.factorial m : ℝ))) * (2 : ℝ) ^ (m - p) * ‖iteratedDeriv (m + 1) f x‖ := by
      simp only [norm_mul, norm_div, norm_pow, hIy, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      have hhalf : ‖(1 : ℂ)‖ / ‖(2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hpow : |y| ^ m * (|y|⁻¹) ^ p = |y| ^ (m - p) := by
        have hm_eq : m = (m - p) + p := (Nat.sub_add_cancel hpm).symm
        conv_lhs => rw [hm_eq, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy_pos.ne',
          one_pow, mul_one]
      have hpow_le : |y| ^ (m - p) ≤ (2 : ℝ) ^ (m - p) :=
        pow_le_pow_left₀ hy_pos.le hy_le (m - p)
      have hχ : |hsCutoff y| ≤ 1 := by
        rw [abs_of_nonneg (hsCutoff_nonneg y)]
        exact hsCutoff_le_one y
      have hprod_le : |hsCutoff y| * (|y| ^ m * (|y|⁻¹) ^ p) ≤ 1 * (2 : ℝ) ^ (m - p) :=
        mul_le_mul hχ (hpow ▸ hpow_le) (by positivity) zero_le_one
      calc (1 / 2 : ℝ) * |hsCutoff y| * (|y| ^ m / (Nat.factorial m : ℝ)) *
            ‖iteratedDeriv (m + 1) f x‖ * (|y|⁻¹) ^ p
          = (1 / (2 * (Nat.factorial m : ℝ))) * (|hsCutoff y| * (|y| ^ m * (|y|⁻¹) ^ p)) *
              ‖iteratedDeriv (m + 1) f x‖ := by ring
        _ ≤ (1 / (2 * (Nat.factorial m : ℝ))) * (1 * (2 : ℝ) ^ (m - p)) *
              ‖iteratedDeriv (m + 1) f x‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (norm_nonneg _)
        _ = (1 / (2 * (Nat.factorial m : ℝ))) * (2 : ℝ) ^ (m - p) *
              ‖iteratedDeriv (m + 1) f x‖ := by ring
    have hterm2 :
        ‖(I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
          ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖ * (|y|⁻¹) ^ p ≤
        (1 / 2 : ℝ) * hsDerivBound * ∑ j ∈ Finset.range (m + 1),
          ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖ := by
      by_cases hy1 : |y| < 1
      · rw [deriv_hsCutoff_eq_zero_of_abs_lt_one hy1]
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
        refine mul_nonneg (mul_nonneg (by norm_num) hsDerivBound_nonneg)
          (Finset.sum_nonneg fun j _ ↦ by positivity)
      · have hy1_ge : 1 ≤ |y| := not_lt.mp hy1
        have hinv_le : (|y|⁻¹) ^ p ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hy_pos.le) (inv_le_one_of_one_le₀ hy1_ge)
        have hI2 : ‖I / 2‖ = 1 / 2 := by
          rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
        have hsum_le :
            ‖∑ j ∈ Finset.range (m + 1),
              ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖ ≤
            ∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          simp only [norm_mul, norm_div, norm_pow, hIy, Complex.norm_natCast]
          gcongr
        have hd_le : ‖deriv hsCutoff y‖ *
            ‖∑ j ∈ Finset.range (m + 1),
              ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖ ≤
            hsDerivBound * ∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖ :=
          mul_le_mul (norm_deriv_hsCutoff_le y) hsum_le (norm_nonneg _) hsDerivBound_nonneg
        have hd_inv : (‖deriv hsCutoff y‖ *
            ‖∑ j ∈ Finset.range (m + 1),
              ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖) *
            (|y|⁻¹) ^ p ≤
            (hsDerivBound * ∑ j ∈ Finset.range (m + 1),
              ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖) * 1 :=
          mul_le_mul hd_le hinv_le (by positivity)
            (mul_nonneg hsDerivBound_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity))
        calc ‖(I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
                ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖ * (|y|⁻¹) ^ p
            = (1 / 2 : ℝ) * ((‖deriv hsCutoff y‖ *
                ‖∑ j ∈ Finset.range (m + 1),
                  ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖) *
                (|y|⁻¹) ^ p) := by
              rw [norm_mul, norm_mul, hI2, Complex.norm_real]; ring
          _ ≤ (1 / 2 : ℝ) * ((hsDerivBound * ∑ j ∈ Finset.range (m + 1),
                ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖) * 1) :=
              mul_le_mul_of_nonneg_left hd_inv (by norm_num)
          _ = (1 / 2 : ℝ) * hsDerivBound * ∑ j ∈ Finset.range (m + 1),
                ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖ := by ring
    calc ‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ p
        ≤ (‖(1 / 2 : ℂ) * (hsCutoff y : ℂ) * ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
              iteratedDeriv (m + 1) f x‖ +
            ‖(I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
              ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖) *
            (|y|⁻¹) ^ p :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ = ‖(1 / 2 : ℂ) * (hsCutoff y : ℂ) * ((I * (y : ℂ)) ^ m / (Nat.factorial m : ℂ)) *
              iteratedDeriv (m + 1) f x‖ * (|y|⁻¹) ^ p +
            ‖(I / 2) * ((deriv hsCutoff y : ℝ) : ℂ) * ∑ j ∈ Finset.range (m + 1),
              ((I * (y : ℂ)) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j f x‖ *
              (|y|⁻¹) ^ p := by ring
      _ ≤ _ := add_le_add hterm1 hterm2

/-- Uniform global bound on `‖dbarAlmostAnalyticExt m f x y‖ * |y|⁻¹ ^ p` for `1 ≤ m`, `p ≤ m`,
and compactly supported `C^{m+1}` functions `f : ℝ → ℂ`. -/
theorem exists_bound_dbarAlmostAnalyticExt_mul_inv_pow {m p : ℕ} (hpm : p ≤ m)
    {f : ℝ → ℂ} (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ) {y : ℝ}, y ≠ 0 →
      ‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ p ≤ M := by
  let g : ℝ → ℝ := fun x ↦
    (1 / (2 * (Nat.factorial m : ℝ))) * (2 : ℝ) ^ (m - p) * ‖iteratedDeriv (m + 1) f x‖ +
    (1 / 2 : ℝ) * hsDerivBound * ∑ j ∈ Finset.range (m + 1),
      ((2 : ℝ) ^ j / (Nat.factorial j : ℝ)) * ‖iteratedDeriv j f x‖
  have hg_cont : Continuous g := by
    refine Continuous.add (continuous_const.mul (hf.continuous_iteratedDeriv (m + 1) le_rfl).norm)
      (continuous_const.mul (continuous_sum_range fun j hj ↦ ?_))
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
    exact continuous_const.mul
      (hf.continuous_iteratedDeriv j (Nat.cast_le.mpr (hj_le.trans (Nat.le_succ m)))).norm
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
    by_contra hx_not
    have h0 : g x = 0 := by
      simp [g, iteratedDeriv_eq_zero_of_notMem_tsupport hx_not]
    exact hx h0
  obtain ⟨M, hM⟩ := hg_cont.bddAbove_range_of_hasCompactSupport hg_supp
  refine ⟨max M 0, le_max_right _ _, fun x y hy ↦ ?_⟩
  refine (norm_dbarAlmostAnalyticExt_mul_inv_pow_le hpm f x hy).trans ?_
  by_cases hy2 : y ∈ Set.Icc (-2 : ℝ) 2
  · rw [Set.indicator_of_mem hy2]
    exact (hM (Set.mem_range_self x)).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hy2]
    exact le_max_right _ _

end NormBounds

section StripHelpers

private lemma exists_radius_tsupport_subset_Icc {f : ℝ → ℂ} (hsupp : HasCompactSupport f)
    (lam : ℝ) :
    ∃ R : ℝ, 0 < R ∧ |lam| ≤ R ∧ tsupport f ⊆ Set.Icc (-R) R := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max (max R₀ |lam|) 1, by positivity,
    (le_max_right R₀ |lam|).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx0 : |x| ≤ R₀ := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hx
  exact abs_le.mp (hx0.trans ((le_max_left R₀ |lam|).trans (le_max_left _ _)))

theorem aestronglyMeasurable_dbarAlmostAnalyticExt_div_pow {m k : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (lam : ℝ) :
    AEStronglyMeasurable
      (Function.uncurry fun x y : ℝ ↦
        dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1))
      ((volume : Measure ℝ).prod volume) := by
  refine Measurable.aestronglyMeasurable ?_
  refine (continuous_dbarAlmostAnalyticExt hf).measurable.mul ?_
  exact (((Complex.continuous_ofReal.comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub
    continuous_const).measurable.inv.pow_const (k + 1)

theorem integrable_dbarAlmostAnalyticExt_div_pow {m k : ℕ} (hkm : k + 1 ≤ m) {f : ℝ → ℂ}
    (hf : ContDiff ℝ (m + 1) f) (hsupp : HasCompactSupport f) (lam : ℝ) :
    Integrable
      (Function.uncurry fun x y : ℝ ↦
        dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1))
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨R, _, _, hsuppR⟩ := exists_radius_tsupport_subset_Icc hsupp lam
  obtain ⟨M, hM_nonneg, hM⟩ := exists_bound_dbarAlmostAnalyticExt_mul_inv_pow hkm hf hsupp
  let B : ℝ × ℝ → ℝ :=
    Set.indicator (Set.Icc (-R) R ×ˢ Set.Icc (-2 : ℝ) 2) (fun _ ↦ M)
  have hB_int : Integrable B ((volume : Measure ℝ).prod volume) := by
    refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const ?_)
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine hB_int.mono' (aestronglyMeasurable_dbarAlmostAnalyticExt_div_pow hf lam) ?_
  have hzero : (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    have hset : {p : ℝ × ℝ | p.2 = 0} = Set.univ ×ˢ ({0} : Set ℝ) := by ext p; simp
    rw [hset, Measure.prod_prod, measure_singleton, mul_zero]
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), p.2 ≠ 0 :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using hzero)
  filter_upwards [hae] with ⟨x, y⟩ hy
  dsimp only [B]
  by_cases hp : (x, y) ∈ Set.Icc (-R) R ×ˢ Set.Icc (-2 : ℝ) 2
  · rw [Function.uncurry_apply_pair, Set.indicator_of_mem hp]
    have him : |((x : ℂ) + I * (y : ℂ) - (lam : ℂ)).im| = |y| := by simp
    have hden_ge : |y| ≤ ‖(x : ℂ) + I * (y : ℂ) - (lam : ℂ)‖ :=
      him ▸ Complex.abs_im_le_norm _
    have hinv_le : ‖((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹‖ ≤ |y|⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (abs_pos.mpr hy) hden_ge
    calc ‖dbarAlmostAnalyticExt m f x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (k + 1)‖
        = ‖dbarAlmostAnalyticExt m f x y‖ *
            ‖((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹‖ ^ (k + 1) := by rw [norm_mul, norm_pow]
      _ ≤ ‖dbarAlmostAnalyticExt m f x y‖ * (|y|⁻¹) ^ (k + 1) := by gcongr
      _ ≤ M := hM x hy
  · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hp]
    rcases not_and_or.mp hp with hx_not | hy_not
    · have hx_supp : x ∉ tsupport f := fun h ↦ hx_not (hsuppR h)
      rw [dbarAlmostAnalyticExt_eq_zero_of_notMem_tsupport m hx_supp y, zero_mul, norm_zero]
    · have hy2 : 2 < |y| := not_le.mp fun h ↦ hy_not (abs_le.mp h)
      rw [dbarAlmostAnalyticExt_eq_zero_of_two_lt_abs m f x hy2, zero_mul, norm_zero]

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  have hint :
      Integrable (Function.uncurry (Function.curry F))
        ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    Function.curry_apply] using MeasureTheory.integral_integral_swap hint

/-- Divergence-theorem strip identity on `[-R-1, R+1] × ([-2, -ε] ∪ [ε, 2])` for any `C^1`
function `g` with partial derivatives `gx, gy` vanishing on the outer boundary `{|x| = R+1} ∪
{|y| = 2}`. -/
theorem strip_integral_dbar_div_pow (p : ℕ) (g gx gy : ℝ → ℝ → ℂ)
    (hg_cont : Continuous (Function.uncurry g))
    (hgx_cont : Continuous (Function.uncurry gx))
    (hgy_cont : Continuous (Function.uncurry gy))
    (hg_fst : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ g t y) (gx x y) x)
    (hg_snd : ∀ x y : ℝ, HasDerivAt (fun t : ℝ ↦ g x t) (gy x y) y)
    (lam R eps : ℝ) (hR : 0 ≤ R) (heps : 0 < eps) (heps1 : eps < 1)
    (hsupp_x : ∀ y : ℝ, g (-(R + 1)) y = 0 ∧ g (R + 1) y = 0)
    (hsupp_y : ∀ x : ℝ, g x (-2) = 0 ∧ g x 2 = 0) :
    (∫ x in -(R + 1)..(R + 1),
      ((∫ y in -2..-eps, (gx x y + I * gy x y) *
          ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) +
        (∫ y in eps..2, (gx x y + I * gy x y) *
          ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)))) =
    ∫ x in -(R + 1)..(R + 1),
      (I * g x (-eps) * ((x : ℂ) + I * (-eps : ℝ) - (lam : ℂ))⁻¹ ^ (p + 1) -
        I * g x eps * ((x : ℂ) + I * (eps : ℝ) - (lam : ℂ))⁻¹ ^ (p + 1)) := by
  have hleR : -(R + 1) ≤ R + 1 := by linarith
  have hswap : ∀ (a b : ℝ), a ≤ b → (0 < a ∨ b < 0) →
      (∫ x in -(R + 1)..(R + 1), ∫ y in a..b,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) =
      ∫ x in -(R + 1)..(R + 1),
        (I * g x b * ((x : ℂ) + I * (b : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
          I * g x a * ((x : ℂ) + I * (a : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) := by
    intro a b hab hab0
    have hy_ne : ∀ y ∈ Set.Icc a b, y ≠ 0 := fun y hy h0 ↦ by
      subst h0; rcases hab0 with ha | hb <;> linarith [hy.1, hy.2]
    have hden_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))
        (Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b) :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub
        continuous_const |>.continuousOn
    have hden_ne : ∀ q ∈ Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b,
        (q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ) ≠ 0 := fun q hq h0 ↦ by
      have him : q.2 = 0 := by simpa using congrArg Complex.im h0
      exact hy_ne q.2 hq.2 him
    have hcont1 : ContinuousOn (fun q : ℝ × ℝ ↦
        (gx q.1 q.2 * ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
          ((p + 1 : ℕ) : ℂ) * g q.1 q.2 *
            ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)))
        (Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b) :=
      ((hgx_cont.continuousOn.mul ((hden_cont.inv₀ hden_ne).pow (p + 1))).sub
        ((continuous_const.continuousOn.mul hg_cont.continuousOn).mul
          ((hden_cont.inv₀ hden_ne).pow (p + 2))))
    have hcont2 : ContinuousOn (fun q : ℝ × ℝ ↦
        (I * gy q.1 q.2 * ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
          ((p + 1 : ℕ) : ℂ) * g q.1 q.2 *
            ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)))
        (Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b) :=
      (((continuous_const.continuousOn.mul hgy_cont.continuousOn).mul
        ((hden_cont.inv₀ hden_ne).pow (p + 1))).add
        ((continuous_const.continuousOn.mul hg_cont.continuousOn).mul
          ((hden_cont.inv₀ hden_ne).pow (p + 2))))
    have hsplit : ∀ x y : ℝ,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) =
        (gx x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
          ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)) +
        (I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
          ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)) := by
      intro x y; ring
    have hFub1 :
        (∫ x in -(R + 1)..(R + 1), ∫ y in a..b,
          (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) =
        ∫ y in a..b, ∫ x in -(R + 1)..(R + 1),
          (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) :=
      intervalIntegral_swap_of_continuousOn hleR hab
        (F := fun q : ℝ × ℝ ↦
          (gx q.1 q.2 + I * gy q.1 q.2) * ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        ((hcont1.add hcont2).congr fun q _ ↦ by
          simpa only [Pi.add_apply, Pi.sub_apply] using hsplit q.1 q.2)
    have hslice1 : ∀ y ∈ Set.Icc a b,
        IntervalIntegrable (fun x : ℝ ↦
          gx x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
          volume (-(R + 1)) (R + 1) := by
      intro y hy
      have hc : ContinuousOn (fun x : ℝ ↦
          gx x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
          (Set.Icc (-(R + 1)) (R + 1)) :=
        hcont1.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hy⟩
      exact (Set.uIcc_of_le hleR ▸ hc.integrableOn_Icc).intervalIntegrable
    have hslice2 : ∀ y ∈ Set.Icc a b,
        IntervalIntegrable (fun x : ℝ ↦
          I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
          volume (-(R + 1)) (R + 1) := by
      intro y hy
      have hc : ContinuousOn (fun x : ℝ ↦
          I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
          (Set.Icc (-(R + 1)) (R + 1)) :=
        hcont2.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, hy⟩
      exact (Set.uIcc_of_le hleR ▸ hc.integrableOn_Icc).intervalIntegrable
    have hx0 : ∀ y ∈ Set.Icc a b,
        (∫ x in -(R + 1)..(R + 1),
          (gx x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) -
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))) = 0 := by
      intro y hy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(R + 1)) (b := R + 1)
        (f := fun x : ℝ ↦ g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        (fun x hx ↦ ?_) (hslice1 y hy)
      · rw [(hsupp_x y).1, (hsupp_x y).2] at hftc
        simpa using hftc
      · rw [Set.uIcc_of_le hleR] at hx
        have hd1 := hg_fst x y
        have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + I * (y : ℂ) - (lam : ℂ)) 1 x := by
          simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const
            (I * (y : ℂ))).sub_const (lam : ℂ)
        have hne : (x : ℂ) + I * (y : ℂ) - (lam : ℂ) ≠ 0 := hden_ne (x, y) ⟨hx, hy⟩
        have hpow : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
            (((p + 1 : ℕ) : ℂ) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ p *
              (-(1 : ℂ) / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2)) x :=
          (hden.inv hne).pow (p + 1)
        convert hd1.mul hpow using 1
        rw [neg_div, one_div, ← inv_pow]
        ring
    have houter :
        (∫ y in a..b, ∫ x in -(R + 1)..(R + 1),
          (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1)) =
        ∫ y in a..b, ∫ x in -(R + 1)..(R + 1),
          (I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hab] at hy
      rw [intervalIntegral.integral_congr (fun x _ ↦ hsplit x y),
        intervalIntegral.integral_add (hslice1 y hy) (hslice2 y hy), hx0 y hy, zero_add]
    have hFub2 := intervalIntegral_swap_of_continuousOn hab hleR
      (F := fun q : ℝ × ℝ ↦
        I * gy q.2 q.1 * ((q.2 : ℂ) + I * (q.1 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
          ((p + 1 : ℕ) : ℂ) * g q.2 q.1 *
            ((q.2 : ℂ) + I * (q.1 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
      (hcont2.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩)
    rw [hFub1, houter, hFub2]
    dsimp only [Function.comp_def, Prod.swap]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hleR] at hx
    have hslice_y : IntervalIntegrable (fun y : ℝ ↦
        I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
          ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
        volume a b := by
      have hc : ContinuousOn (fun y : ℝ ↦
          I * gy x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1) +
            ((p + 1 : ℕ) : ℂ) * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2))
          (Set.Icc a b) :=
        hcont2.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
      exact (Set.uIcc_of_le hab ▸ hc.integrableOn_Icc).intervalIntegrable
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ I * g x y * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
      (fun y hy ↦ ?_) hslice_y
    rw [Set.uIcc_of_le hab] at hy
    have hd1 := (hg_snd x y).const_mul I
    have hden : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + I * (t : ℂ) - (lam : ℂ)) I y := by
      have ht : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I y := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul I
      simpa using ((hasDerivAt_const y (x : ℂ)).add ht).sub_const (lam : ℂ)
    have hne : (x : ℂ) + I * (y : ℂ) - (lam : ℂ) ≠ 0 := hden_ne (x, y) ⟨hx, hy⟩
    have hpow : HasDerivAt (fun t : ℝ ↦ ((x : ℂ) + I * (t : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        (((p + 1 : ℕ) : ℂ) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ p *
          (-I / ((x : ℂ) + I * (y : ℂ) - (lam : ℂ)) ^ 2)) y :=
      (hden.inv hne).pow (p + 1)
    convert hd1.mul hpow using 1
    rw [neg_div, div_eq_mul_inv, ← inv_pow]
    linear_combination (((p + 1 : ℕ) : ℂ) * g x y *
      ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 2)) * Complex.I_mul_I
  have h1 := hswap (-2) (-eps) (by linarith) (Or.inr (by linarith))
  have h2 := hswap eps 2 (by linarith) (Or.inl heps)
  have hint_fn : ∀ (a b : ℝ), a ≤ b → (0 < a ∨ b < 0) →
      IntervalIntegrable (fun x : ℝ ↦ ∫ y in a..b,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        volume (-(R + 1)) (R + 1) := by
    intro a b hab hab0
    have hy_ne : ∀ y ∈ Set.Icc a b, y ≠ 0 := fun y hy h0 ↦ by
      subst h0; rcases hab0 with ha | hb <;> linarith [hy.1, hy.2]
    have hden_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))
        (Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b) :=
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).sub
        continuous_const |>.continuousOn
    have hden_ne : ∀ q ∈ Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b,
        (q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ) ≠ 0 := fun q hq h0 ↦ by
      have him : q.2 = 0 := by simpa using congrArg Complex.im h0
      exact hy_ne q.2 hq.2 him
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦
        (gx q.1 q.2 + I * gy q.1 q.2) * ((q.1 : ℂ) + I * (q.2 : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        (Set.Icc (-(R + 1)) (R + 1) ×ˢ Set.Icc a b) :=
      (hgx_cont.continuousOn.add (continuous_const.continuousOn.mul hgy_cont.continuousOn)).mul
        ((hden_cont.inv₀ hden_ne).pow (p + 1))
    have hint_prod : Integrable (Function.uncurry fun x y : ℝ ↦
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        ((volume.restrict (Set.Icc (-(R + 1)) (R + 1))).prod (volume.restrict (Set.Icc a b))) := by
      rw [Measure.prod_restrict]
      exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_Icc : IntegrableOn (fun x : ℝ ↦ ∫ y in a..b,
        (gx x y + I * gy x y) * ((x : ℂ) + I * (y : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        (Set.Icc (-(R + 1)) (R + 1)) volume := by
      change Integrable _ _
      simpa only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc] using hint_prod.integral_prod_left
    exact (Set.uIcc_of_le hleR ▸ hint_Icc).intervalIntegrable
  have hint_bnd : ∀ e : ℝ, e ≠ 0 →
      IntervalIntegrable (fun x : ℝ ↦
        I * g x e * ((x : ℂ) + I * (e : ℂ) - (lam : ℂ))⁻¹ ^ (p + 1))
        volume (-(R + 1)) (R + 1) := by
    intro e he
    have hden_ne : ∀ x : ℝ, (x : ℂ) + I * (e : ℂ) - (lam : ℂ) ≠ 0 := fun x h0 ↦ by
      have him := congrArg Complex.im h0; simp [he] at him
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.mul (hg_cont.comp (continuous_id.prodMk continuous_const))).mul
      ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀
        hden_ne).pow (p + 1))
  rw [intervalIntegral.integral_add
      (hint_fn (-2) (-eps) (by linarith) (Or.inr (by linarith)))
      (hint_fn eps 2 (by linarith) (Or.inl heps)),
    h1, h2,
    ← intervalIntegral.integral_add
      ((hint_bnd (-eps) (neg_ne_zero.mpr heps.ne')).sub (hint_bnd (-2) (by norm_num)))
      ((hint_bnd 2 (by norm_num)).sub (hint_bnd eps heps.ne'))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [(hsupp_y x).1, (hsupp_y x).2]
  simp only [mul_zero, zero_mul, zero_sub, sub_zero]
  ring

end StripHelpers

end HelfferSjostrand
