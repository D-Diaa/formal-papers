/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Covariance Kernels for Gaussian Processes

This module develops three classical stationary covariance kernel families and their elementary
analytic and positive-semidefiniteness properties:

1. **The $\gamma$-exponential kernel**: `PaperLib.ProbabilityTheory.gammaExpKernel`, normalization,
   symmetry, positivity, continuity, strict off-diagonal decay, and Hölder increment bound.
2. **The normalized 1D Dirichlet cosine kernel**: `PaperLib.ProbabilityTheory.dirichletCosKernel`,
   complex exponential and trigonometric feature expansions, positive semidefiniteness
   (`PaperLib.ProbabilityTheory.posSemidef_dirichletCosKernel`), quadratic increment bound, and
   non-constancy for $n \ge 1$.
3. **The normalized Wendland compactly supported kernel**: `PaperLib.ProbabilityTheory.wendlandRaw`
   and `PaperLib.ProbabilityTheory.wendlandPolyKernel`, compact support, nonnegativity, origin
   positivity, continuity, radial antitonicity, non-constancy, and identification of
   $(d, q) = (3, 1)$ with `Wendland.wendlandPhi31`.

## Main definitions

* `PaperLib.ProbabilityTheory.gammaExpKernel`: powered-exponential stationary kernel on a
  seminormed space.
* `PaperLib.ProbabilityTheory.dirichletCosKernel`: normalized one-dimensional Dirichlet cosine
  kernel of order $n$.
* `PaperLib.ProbabilityTheory.wendlandRaw`: unnormalized iterated dimension-walk Wendland profile.
* `PaperLib.ProbabilityTheory.wendlandPolyKernel`: normalized compactly supported Wendland radial
  kernel on a seminormed space.

## Main results

* `PaperLib.ProbabilityTheory.gammaExpKernel_self`,
  `PaperLib.ProbabilityTheory.gammaExpKernel_symm`,
  `PaperLib.ProbabilityTheory.gammaExpKernel_pos`,
  `PaperLib.ProbabilityTheory.gammaExpKernel_nonneg`,
  `PaperLib.ProbabilityTheory.gammaExpKernel_le_one`,
  `PaperLib.ProbabilityTheory.continuous_gammaExpKernel`,
  `PaperLib.ProbabilityTheory.gammaExpKernel_lt_one_of_ne`,
  `PaperLib.ProbabilityTheory.one_sub_gammaExpKernel_le`.
* `PaperLib.ProbabilityTheory.dirichletCosKernel_self`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_symm`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_le_one`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_ge_neg_one`,
  `PaperLib.ProbabilityTheory.continuous_dirichletCosKernel`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_eq_re_cexp_sum`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_eq_sum_cos_sin`,
  `PaperLib.ProbabilityTheory.posSemidef_dirichletCosKernel`,
  `PaperLib.ProbabilityTheory.one_sub_dirichletCosKernel_le`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_nonconst`,
  `PaperLib.ProbabilityTheory.dirichletCosKernel_zero_eq_one`,
  `PaperLib.ProbabilityTheory.not_dirichletCosKernel_zero_nonconst`.
* `PaperLib.ProbabilityTheory.wendlandRaw_zero_q`,
  `PaperLib.ProbabilityTheory.wendlandRaw_succ_q`,
  `PaperLib.ProbabilityTheory.wendlandRaw_of_one_le`,
  `PaperLib.ProbabilityTheory.wendlandRaw_nonneg`,
  `PaperLib.ProbabilityTheory.wendlandRaw_at_zero_pos`,
  `PaperLib.ProbabilityTheory.continuous_wendlandRaw`,
  `PaperLib.ProbabilityTheory.antitoneOn_wendlandRaw`,
  `PaperLib.ProbabilityTheory.wendlandRaw_three_one`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_self`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_symm`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_nonneg`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_le_one`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_of_one_le`,
  `PaperLib.ProbabilityTheory.continuous_wendlandPolyKernel`,
  `PaperLib.ProbabilityTheory.wendlandPolyKernel_nonconst`.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* H. Wendland, *Piecewise polynomial, positive definite and compactly supported radial functions of
  minimal degree*, Adv. Comput. Math. **4** (1995), 389–396, doi:10.1007/bf02123482.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.

## Tags

Gaussian process, stationary kernel, gamma-exponential kernel, Dirichlet kernel, Wendland kernel,
positive semidefinite
-/

open Finset Matrix
open scoped Topology

public section

namespace PaperLib.ProbabilityTheory

/-! ### 1. The $\gamma$-exponential (powered-exponential) kernel -/

section GammaExp

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The $\gamma$-exponential (powered-exponential) stationary covariance kernel
$k_{\gamma, \ell}(x, y) = \exp(-(\|x - y\| / \ell)^\gamma)$ on a seminormed space `V`. -/
noncomputable def gammaExpKernel (γ ℓ : ℝ) (x y : V) : ℝ :=
  Real.exp (-((‖x - y‖ / ℓ) ^ γ))

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.gammaExpKernel`. -/
@[grind =]
theorem gammaExpKernel_apply (γ ℓ : ℝ) (x y : V) :
    gammaExpKernel γ ℓ x y = Real.exp (-((‖x - y‖ / ℓ) ^ γ)) := by
  rfl

/-- Along the diagonal $x = y$, `gammaExpKernel γ ℓ x x = 1` whenever $\gamma > 0$ (generalized
to arbitrary `ℓ : ℝ` via `0 / ℓ = 0`). -/
@[simp, grind =]
theorem gammaExpKernel_self {γ : ℝ} (hγ : 0 < γ) (ℓ : ℝ) (x : V) :
    gammaExpKernel γ ℓ x x = 1 := by
  simp [gammaExpKernel_apply, Real.zero_rpow hγ.ne']

/-- Symmetry of `PaperLib.ProbabilityTheory.gammaExpKernel`. -/
theorem gammaExpKernel_symm (γ ℓ : ℝ) (x y : V) :
    gammaExpKernel γ ℓ x y = gammaExpKernel γ ℓ y x := by
  simp [gammaExpKernel_apply, norm_sub_rev]

/-- Strict positivity of `PaperLib.ProbabilityTheory.gammaExpKernel`. -/
theorem gammaExpKernel_pos (γ ℓ : ℝ) (x y : V) :
    0 < gammaExpKernel γ ℓ x y :=
  Real.exp_pos _

/-- Nonnegativity of `PaperLib.ProbabilityTheory.gammaExpKernel`. -/
theorem gammaExpKernel_nonneg (γ ℓ : ℝ) (x y : V) :
    0 ≤ gammaExpKernel γ ℓ x y :=
  (gammaExpKernel_pos γ ℓ x y).le

/-- Unit upper bound `gammaExpKernel γ ℓ x y ≤ 1` for $\gamma > 0$ and $\ell > 0$. -/
theorem gammaExpKernel_le_one {γ : ℝ} (hγ : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : V) :
    gammaExpKernel γ ℓ x y ≤ 1 := by
  rw [gammaExpKernel_apply, Real.exp_le_one_iff, neg_nonpos]
  by_cases hnorm : ‖x - y‖ = 0
  · rw [hnorm, zero_div, Real.zero_rpow hγ.ne']
  · exact (Real.rpow_pos_of_pos
      (div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)) hℓ) γ).le

/-- Joint continuity of `PaperLib.ProbabilityTheory.gammaExpKernel` on `V × V` when $\gamma > 0$
and $\ell > 0$. -/
@[fun_prop]
theorem continuous_gammaExpKernel {γ : ℝ} (hγ : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (fun p : V × V ↦ gammaExpKernel γ ℓ p.1 p.2) := by
  have hbase : Continuous (fun p : V × V ↦ ‖p.1 - p.2‖ / ℓ) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).div_const ℓ
  have hrpow : Continuous (fun p : V × V ↦ (‖p.1 - p.2‖ / ℓ) ^ γ) :=
    ((Real.continuous_rpow_const (h := hγ.le)).continuousOn.mono
      (Set.subset_univ (Set.Ici 0))).comp_continuous hbase
      fun p ↦ div_nonneg (norm_nonneg _) hℓ.le
  exact Real.continuous_exp.comp hrpow.neg

/-- On a normed space, `gammaExpKernel γ ℓ x y < 1` whenever $x \ne y$ and $\ell > 0$. -/
theorem gammaExpKernel_lt_one_of_ne {W : Type*} [NormedAddCommGroup W]
    (γ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {x y : W} (hxy : x ≠ y) :
    gammaExpKernel γ ℓ x y < 1 := by
  rw [gammaExpKernel_apply, Real.exp_lt_one_iff, neg_lt_zero]
  have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  exact Real.rpow_pos_of_pos (div_pos hnorm hℓ) γ

/-- Elementary Hölder increment bound $1 - k_{\gamma, \ell}(x, y) \le (\|x - y\| / \ell)^\gamma$
(stated without sign restrictions on `γ, ℓ` since $1 + u \le e^u$ holds on all of `ℝ`). -/
theorem one_sub_gammaExpKernel_le (γ ℓ : ℝ) (x y : V) :
    1 - gammaExpKernel γ ℓ x y ≤ (‖x - y‖ / ℓ) ^ γ := by
  have h := Real.add_one_le_exp (-((‖x - y‖ / ℓ) ^ γ))
  rw [gammaExpKernel_apply]
  linarith

end GammaExp

/-! ### 2. The normalized one-dimensional Dirichlet cosine kernel -/

section DirichletCos

/-- The normalized one-dimensional Dirichlet cosine kernel of order $n \in \mathbb{N}$:
$D_n(x, y) = \frac{1}{2n + 1}\left(1 + 2\sum_{j=1}^n \cos(j(x - y))\right)$. -/
noncomputable def dirichletCosKernel (n : ℕ) (x y : ℝ) : ℝ :=
  (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y))) / (2 * (n : ℝ) + 1)

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.dirichletCosKernel`. -/
@[grind =]
theorem dirichletCosKernel_apply (n : ℕ) (x y : ℝ) :
    dirichletCosKernel n x y =
      (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y))) / (2 * (n : ℝ) + 1) := by
  rfl

/-- Along the diagonal $x = y$, `dirichletCosKernel n x x = 1`. -/
@[simp, grind =]
theorem dirichletCosKernel_self (n : ℕ) (x : ℝ) :
    dirichletCosKernel n x x = 1 := by
  have hsum : ∑ _j ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) = (n : ℝ) := by simp
  rw [dirichletCosKernel_apply]
  simp only [sub_self, mul_zero, Real.cos_zero, hsum]
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show 1 + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 by ring, div_self hden]

/-- Symmetry of `PaperLib.ProbabilityTheory.dirichletCosKernel`. -/
theorem dirichletCosKernel_symm (n : ℕ) (x y : ℝ) :
    dirichletCosKernel n x y = dirichletCosKernel n y x := by
  simp only [dirichletCosKernel_apply]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (j : ℝ) * (x - y) = -((j : ℝ) * (y - x)) := by ring
  rw [harg, Real.cos_neg]

/-- Uniform upper bound `dirichletCosKernel n x y ≤ 1`. -/
theorem dirichletCosKernel_le_one (n : ℕ) (x y : ℝ) :
    dirichletCosKernel n x y ≤ 1 := by
  rw [dirichletCosKernel_apply]
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [div_le_one hden]
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y)) ≤ (n : ℝ) := by
    calc
      ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y))
        ≤ ∑ _j ∈ Finset.Icc (1 : ℕ) n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ Real.cos_le_one _
      _ = (n : ℝ) := by simp
  linarith

/-- Uniform lower bound `-1 ≤ dirichletCosKernel n x y`. -/
theorem dirichletCosKernel_ge_neg_one (n : ℕ) (x y : ℝ) :
    -1 ≤ dirichletCosKernel n x y := by
  rw [dirichletCosKernel_apply]
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hden]
  have hsum : -(n : ℝ) ≤ ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y)) := by
    calc
      -(n : ℝ) = ∑ _j ∈ Finset.Icc (1 : ℕ) n, (-1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y)) :=
          Finset.sum_le_sum fun j _ ↦ Real.neg_one_le_cos _
  linarith

/-- Joint continuity of `PaperLib.ProbabilityTheory.dirichletCosKernel` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_dirichletCosKernel (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ dirichletCosKernel n p.1 p.2) := by
  unfold dirichletCosKernel
  fun_prop

private lemma re_cexp_neg_I_mul_int (k : ℤ) (θ : ℝ) :
    (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))).re = Real.cos ((k : ℝ) * θ) := by
  have harg : -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]

private lemma sum_Icc_int_symm (n : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f k =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℕ) n, f (j : ℤ) + ∑ j ∈ Finset.Icc (1 : ℕ) n, f (-(j : ℤ)) := by
  have hpos_inj : Set.InjOn (fun j : ℕ ↦ (j : ℤ)) (Finset.Icc (1 : ℕ) n : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  have hneg_inj : Set.InjOn (fun j : ℕ ↦ -(j : ℤ)) (Finset.Icc (1 : ℕ) n : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h)
  have hdisj : Disjoint ((Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ (j : ℤ)))
      ((Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨b, hb, hba⟩
    rw [Finset.mem_Icc] at ha hb
    omega
  have hzero_not_mem : (0 : ℤ) ∉ ((Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ (j : ℤ)) ∪
      (Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ -(j : ℤ))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> intro a ha1 _ <;> omega
  have hdecomp : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      insert (0 : ℤ) ((Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ (j : ℤ)) ∪
        (Finset.Icc (1 : ℕ) n).image (fun j : ℕ ↦ -(j : ℤ))) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hk1, hk2⟩
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · right; right
        refine ⟨(-k).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · left; rfl
      · right; left
        refine ⟨k.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
  rw [hdecomp, Finset.sum_insert hzero_not_mem, Finset.sum_union hdisj,
    Finset.sum_image hpos_inj, Finset.sum_image hneg_inj, add_assoc]

/-- Complex exponential representation of `PaperLib.ProbabilityTheory.dirichletCosKernel` as the
real part of the normalized symmetric Fourier sum over $k \in \{-n, \dots, n\}$. -/
theorem dirichletCosKernel_eq_re_cexp_sum (n : ℕ) (x y : ℝ) :
    dirichletCosKernel n x y =
      (((2 * (n : ℂ) + 1)⁻¹ *
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          Complex.exp (-Complex.I * (k : ℂ) * ((x - y : ℝ) : ℂ))).re) := by
  have hscalar : ((2 * (n : ℂ) + 1)⁻¹ : ℂ) = (((2 * (n : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hscalar, Complex.re_ofReal_mul]
  have hre_sum : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      Complex.exp (-Complex.I * (k : ℂ) * ((x - y : ℝ) : ℂ))).re =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.cos ((k : ℝ) * (x - y)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact re_cexp_neg_I_mul_int k (x - y)
  rw [hre_sum, sum_Icc_int_symm]
  have hpos : ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos (((j : ℤ) : ℝ) * (x - y)) =
      ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hneg : ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos (((-(j : ℤ) : ℤ) : ℝ) * (x - y)) =
      ∑ j ∈ Finset.Icc (1 : ℕ) n, Real.cos ((j : ℝ) * (x - y)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.cos_neg]
  rw [hpos, hneg, dirichletCosKernel_apply, div_eq_inv_mul]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero]
  ring

/-- Trigonometric feature expansion of `PaperLib.ProbabilityTheory.dirichletCosKernel`. -/
theorem dirichletCosKernel_eq_sum_cos_sin (n : ℕ) (x y : ℝ) :
    dirichletCosKernel n x y =
      (2 * (n : ℝ) + 1)⁻¹ *
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) n,
          (Real.cos ((j : ℝ) * x) * Real.cos ((j : ℝ) * y) +
            Real.sin ((j : ℝ) * x) * Real.sin ((j : ℝ) * y))) := by
  rw [dirichletCosKernel_apply, div_eq_inv_mul]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (j : ℝ) * (x - y) = (j : ℝ) * x - (j : ℝ) * y := by ring
  rw [harg, Real.cos_sub]

/-- Positive semidefiniteness of `PaperLib.ProbabilityTheory.dirichletCosKernel` on `ℝ` for every
order $n \in \mathbb{N}$. -/
theorem posSemidef_dirichletCosKernel (n : ℕ) :
    Matrix.PosSemidef (dirichletCosKernel n) := by
  let f₀ : ℝ → ℝ := fun _ ↦ 1
  let fc : ℕ → ℝ → ℝ := fun j x ↦ Real.cos ((j : ℝ) * x)
  let fs : ℕ → ℝ → ℝ := fun j x ↦ Real.sin ((j : ℝ) * x)
  let M : Matrix ℝ ℝ ℝ :=
    ((2 * (n : ℝ) + 1)⁻¹) •
      (Matrix.vecMulVec f₀ f₀ +
        ∑ j ∈ Finset.Icc (1 : ℕ) n,
          (2 : ℝ) • (Matrix.vecMulVec (fc j) (fc j) + Matrix.vecMulVec (fs j) (fs j)))
  have hvec (f : ℝ → ℝ) : (Matrix.vecMulVec f f).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star f
  have hM : M.PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (by positivity : (0 : ℝ) ≤ (2 * (n : ℝ) + 1)⁻¹)
    refine (hvec f₀).add ?_
    refine Finset.sum_induction _ (fun A : Matrix ℝ ℝ ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) .zero fun j _ ↦ ?_
    exact ((hvec (fc j)).add (hvec (fs j))).smul (by norm_num : (0 : ℝ) ≤ 2)
  have heq : dirichletCosKernel n = M := by
    ext x y
    rw [dirichletCosKernel_eq_sum_cos_sin]
    simp only [M, f₀, fc, fs, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [mul_one, mul_add, Finset.mul_sum, ← mul_add]
  rwa [heq]

private lemma six_mul_sum_Icc_sq (n : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih]
    push_cast
    ring

/-- Quadratic increment bound $1 - D_n(x, y) \le \frac{n(n + 1)}{6} (x - y)^2$. -/
theorem one_sub_dirichletCosKernel_le (n : ℕ) (x y : ℝ) :
    1 - dirichletCosKernel n x y ≤ ((n : ℝ) * ((n : ℝ) + 1)) / 6 * (x - y) ^ 2 := by
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hcard : ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by simp
  have hdiff : 1 - dirichletCosKernel n x y =
      (2 * ∑ j ∈ Finset.Icc 1 n, (1 - Real.cos ((j : ℝ) * (x - y)))) / (2 * (n : ℝ) + 1) := by
    rw [dirichletCosKernel_apply, one_sub_div hden.ne', Finset.sum_sub_distrib, hcard]
    ring
  rw [hdiff, div_le_iff₀ hden]
  have hsum_le : ∑ j ∈ Finset.Icc 1 n, (1 - Real.cos ((j : ℝ) * (x - y))) ≤
      (∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2) * (x - y) ^ 2 / 2 := by
    calc
      ∑ j ∈ Finset.Icc 1 n, (1 - Real.cos ((j : ℝ) * (x - y)))
        ≤ ∑ j ∈ Finset.Icc 1 n, (((j : ℝ) * (x - y)) ^ 2 / 2) :=
          Finset.sum_le_sum fun _ _ ↦ sub_le_comm.mp Real.one_sub_sq_div_two_le_cos
      _ = (∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ 2) * (x - y) ^ 2 / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq := six_mul_sum_Icc_sq n
  nlinarith [sq_nonneg (x - y)]

/-- For every order $n \ge 1$, `dirichletCosKernel n` is strictly less than $1$ at $(0, \pi)$,
and is therefore non-constant. -/
theorem dirichletCosKernel_nonconst {n : ℕ} (hn : 1 ≤ n) :
    dirichletCosKernel n 0 Real.pi < 1 := by
  have hden : 0 < 2 * (n : ℝ) + 1 := by positivity
  rw [dirichletCosKernel_apply, div_lt_one hden]
  have hlt : ∑ j ∈ Finset.Icc 1 n, Real.cos ((j : ℝ) * (0 - Real.pi)) <
      ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun j _ ↦ Real.cos_le_one _)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
    simp
  have hcard : ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ) := by simp
  linarith

/-- At order $n = 0$, `dirichletCosKernel 0` collapses to the constant function $1$. -/
theorem dirichletCosKernel_zero_eq_one (x y : ℝ) :
    dirichletCosKernel 0 x y = 1 := by
  simp [dirichletCosKernel_apply]

/-- Negative sharpness result showing that $n \ge 1$ is necessary for non-constancy of
`dirichletCosKernel n`: at $n = 0$, `dirichletCosKernel 0` is identically constant. -/
theorem not_dirichletCosKernel_zero_nonconst :
    ¬ ∃ x y : ℝ, dirichletCosKernel 0 x y ≠ dirichletCosKernel 0 x x := by
  push Not
  intro x y
  rw [dirichletCosKernel_zero_eq_one, dirichletCosKernel_self]

end DirichletCos

/-! ### 3. The normalized Wendland compactly supported radial kernel -/

section WendlandKernel

/-- Unnormalized Wendland radial profile $\psi_{d, q} = I^q \phi_{\lfloor d / 2 \rfloor + q + 1}$
obtained by iterating Wendland's dimension-walk operator `Wendland.wendlandWalk` $q$ times on
the truncated power profile `Wendland.wendlandTruncPow`. -/
noncomputable def wendlandRaw (d q : ℕ) : ℝ → ℝ :=
  Wendland.wendlandWalk^[q] (Wendland.wendlandTruncPow (d / 2 + q + 1))

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.wendlandRaw`. -/
@[grind =]
theorem wendlandRaw_apply (d q : ℕ) (r : ℝ) :
    wendlandRaw d q r =
      (Wendland.wendlandWalk^[q] (Wendland.wendlandTruncPow (d / 2 + q + 1))) r := by
  rfl

/-- At smoothness order $q = 0$, `wendlandRaw d 0` reduces to the truncated power profile
$\phi_{\lfloor d / 2 \rfloor + 1}$. -/
theorem wendlandRaw_zero_q (d : ℕ) (r : ℝ) :
    wendlandRaw d 0 r = Wendland.wendlandTruncPow (d / 2 + 1) r := by
  simp [wendlandRaw_apply]

/-- Dimension-walk recurrence for `PaperLib.ProbabilityTheory.wendlandRaw` at $q + 1$:
$\psi_{d, q + 1} = I \psi_{d + 2, q}$. -/
theorem wendlandRaw_succ_q (d q : ℕ) (r : ℝ) :
    wendlandRaw d (q + 1) r = Wendland.wendlandWalk (wendlandRaw (d + 2) q) r := by
  have hidx : d / 2 + (q + 1) + 1 = (d + 2) / 2 + q + 1 := by omega
  rw [wendlandRaw_apply, hidx, Function.iterate_succ_apply']
  rfl

/-- Compact support of `PaperLib.ProbabilityTheory.wendlandRaw`: `wendlandRaw d q r = 0` for all
$r \ge 1$. -/
@[simp, grind =]
theorem wendlandRaw_of_one_le (d q : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    wendlandRaw d q r = 0 := by
  cases q with
  | zero =>
    rw [wendlandRaw_zero_q, Wendland.wendlandTruncPow_def,
      max_eq_right (sub_nonpos.mpr hr)]
    exact zero_pow (Nat.succ_ne_zero _)
  | succ q =>
    rw [wendlandRaw_succ_q]
    exact Wendland.wendlandWalk_of_one_le _ hr

private lemma continuous_wendlandWalk_of_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous (Wendland.wendlandWalk ψ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ t * ψ t) MeasureTheory.volume a b :=
    fun a b ↦ (continuous_id'.mul hψ).intervalIntegrable a b
  have hprim : Continuous (fun r : ℝ ↦ ∫ t in (1 : ℝ)..r, t * ψ t) :=
    intervalIntegral.continuous_primitive hint 1
  have hneg : Continuous (fun r : ℝ ↦ ∫ t in r..(1 : ℝ), t * ψ t) := by
    have heq : (fun r : ℝ ↦ ∫ t in r..(1 : ℝ), t * ψ t) =
        fun r : ℝ ↦ -(∫ t in (1 : ℝ)..r, t * ψ t) := by
      ext r
      exact intervalIntegral.integral_symm 1 r
    rw [heq]
    exact hprim.neg
  have heq : Wendland.wendlandWalk ψ =
      fun r : ℝ ↦ if r ≤ 1 then ∫ t in r..(1 : ℝ), t * ψ t else 0 := by
    ext r
    exact Wendland.wendlandWalk_def ψ r
  rw [heq]
  exact Continuous.if_le hneg continuous_const continuous_id' continuous_const (by simp)

private lemma wendlandWalk_nonneg_of_nonneg {ψ : ℝ → ℝ}
    (hψ : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Wendland.wendlandWalk ψ r := by
  rw [Wendland.wendlandWalk_def]
  split_ifs with hle
  · refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
    exact mul_nonneg (hr.trans ht.1) (hψ t (hr.trans ht.1))
  · exact le_rfl

private lemma wendlandWalk_pos_of_pos {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t)
    (hpos : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 < ψ t)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < Wendland.wendlandWalk ψ r := by
  rw [Wendland.wendlandWalk_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr1.le h)]
  refine intervalIntegral.integral_pos hr1 (continuous_id'.mul hcont).continuousOn
    (fun t ht ↦ mul_nonneg (hr0.trans ht.1.le) (hnonneg t (hr0.trans ht.1.le))) ?_
  refine ⟨(r + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hmid0 : 0 < (r + 1) / 2 := by linarith
  have hmid1 : (r + 1) / 2 < 1 := by linarith
  exact mul_pos hmid0 (hpos _ hmid0.le hmid1)

private lemma iterate_wendlandWalk_props (k ℓ : ℕ) :
    Continuous (Wendland.wendlandWalk^[k] (Wendland.wendlandTruncPow ℓ)) ∧
    (∀ r : ℝ, 0 ≤ r → 0 ≤ (Wendland.wendlandWalk^[k] (Wendland.wendlandTruncPow ℓ)) r) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      0 < (Wendland.wendlandWalk^[k] (Wendland.wendlandTruncPow ℓ)) r) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · have heq : Wendland.wendlandTruncPow ℓ = fun r : ℝ ↦ max (1 - r) 0 ^ ℓ :=
        funext (Wendland.wendlandTruncPow_def ℓ)
      rw [Function.iterate_zero, id_eq, heq]
      exact ((continuous_const.sub continuous_id').max continuous_const).pow ℓ
    · intro r _
      rw [Function.iterate_zero, id_eq, Wendland.wendlandTruncPow_def]
      exact pow_nonneg (le_max_right _ _) ℓ
    · intro r _ hr1
      rw [Function.iterate_zero, id_eq, Wendland.wendlandTruncPow_def]
      exact pow_pos (lt_max_of_lt_left (sub_pos.mpr hr1)) ℓ
  | succ k ih =>
    rcases ih with ⟨hcont, hnonneg, hpos⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact continuous_wendlandWalk_of_continuous hcont
    · intro r hr
      rw [Function.iterate_succ_apply']
      exact wendlandWalk_nonneg_of_nonneg hnonneg hr
    · intro r hr0 hr1
      rw [Function.iterate_succ_apply']
      exact wendlandWalk_pos_of_pos hcont hnonneg hpos hr0 hr1

/-- Global continuity of `PaperLib.ProbabilityTheory.wendlandRaw d q` on `ℝ`. -/
@[fun_prop]
theorem continuous_wendlandRaw (d q : ℕ) :
    Continuous (wendlandRaw d q) :=
  (iterate_wendlandWalk_props q (d / 2 + q + 1)).1

/-- Nonnegativity of `PaperLib.ProbabilityTheory.wendlandRaw d q r` for $r \ge 0$. -/
theorem wendlandRaw_nonneg (d q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ wendlandRaw d q r :=
  (iterate_wendlandWalk_props q (d / 2 + q + 1)).2.1 r hr

/-- Strict positivity of `PaperLib.ProbabilityTheory.wendlandRaw d q r` for $0 \le r < 1$. -/
theorem wendlandRaw_pos_of_lt_one (d q : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < wendlandRaw d q r :=
  (iterate_wendlandWalk_props q (d / 2 + q + 1)).2.2 r hr0 hr1

/-- Strict positivity of `PaperLib.ProbabilityTheory.wendlandRaw d q` at the origin $r = 0$. -/
theorem wendlandRaw_at_zero_pos (d q : ℕ) :
    0 < wendlandRaw d q 0 :=
  wendlandRaw_pos_of_lt_one d q le_rfl zero_lt_one

/-- Radial antitonicity of `PaperLib.ProbabilityTheory.wendlandRaw d q` on $[0, \infty)$. -/
theorem antitoneOn_wendlandRaw (d q : ℕ) :
    AntitoneOn (wendlandRaw d q) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _hr₂ hle
  cases q with
  | zero =>
    rw [wendlandRaw_zero_q, wendlandRaw_zero_q,
      Wendland.wendlandTruncPow_def, Wendland.wendlandTruncPow_def]
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le_max (sub_le_sub_left hle 1) le_rfl
  | succ q =>
    rcases le_or_gt 1 r₂ with hr₂_ge | hr₂_lt
    · rw [wendlandRaw_of_one_le d (q + 1) hr₂_ge]
      exact wendlandRaw_nonneg d (q + 1) hr₁
    · have hr₁_le1 : r₁ ≤ 1 := hle.trans hr₂_lt.le
      rw [wendlandRaw_succ_q, wendlandRaw_succ_q,
        Wendland.wendlandWalk_def, Wendland.wendlandWalk_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hr₁_le1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hr₂_lt.le h)]
      set ψ := wendlandRaw (d + 2) q
      have hcont : Continuous ψ := continuous_wendlandRaw (d + 2) q
      have hint₁ : IntervalIntegrable (fun t : ℝ ↦ t * ψ t) MeasureTheory.volume r₁ r₂ :=
        (continuous_id'.mul hcont).intervalIntegrable r₁ r₂
      have hint₂ : IntervalIntegrable (fun t : ℝ ↦ t * ψ t) MeasureTheory.volume r₂ 1 :=
        (continuous_id'.mul hcont).intervalIntegrable r₂ 1
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
      have hhead : 0 ≤ ∫ t in r₁..r₂, t * ψ t := by
        refine intervalIntegral.integral_nonneg hle fun t ht ↦ ?_
        exact mul_nonneg (hr₁.trans ht.1) (wendlandRaw_nonneg (d + 2) q (hr₁.trans ht.1))
      linarith

/-- Upper bound `wendlandRaw d q r ≤ wendlandRaw d q 0` for all $r \ge 0$. -/
theorem wendlandRaw_le_at_zero (d q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    wendlandRaw d q r ≤ wendlandRaw d q 0 :=
  antitoneOn_wendlandRaw d q le_rfl hr hr

/-- Identification of `PaperLib.ProbabilityTheory.wendlandRaw 3 1` with
`Wendland.wendlandPhi31`. -/
theorem wendlandRaw_three_one :
    wendlandRaw 3 1 = Wendland.wendlandPhi31 := by
  ext r
  simp [wendlandRaw_apply, Wendland.wendlandPhi31_def]

section PolyKernel

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Normalized Wendland compactly supported polynomial radial kernel
$K^{\mathrm{Wend}}_{d, q}(x, y) = \psi_{d, q}(\|x - y\|) / \psi_{d, q}(0)$ on a seminormed space
`V`, normalized so that $K^{\mathrm{Wend}}_{d, q}(x, x) = 1$. -/
noncomputable def wendlandPolyKernel (d q : ℕ) (x y : V) : ℝ :=
  wendlandRaw d q ‖x - y‖ / wendlandRaw d q 0

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.wendlandPolyKernel`. -/
@[grind =]
theorem wendlandPolyKernel_apply (d q : ℕ) (x y : V) :
    wendlandPolyKernel d q x y = wendlandRaw d q ‖x - y‖ / wendlandRaw d q 0 := by
  rfl

/-- Along the diagonal $x = y$, `wendlandPolyKernel d q x x = 1`. -/
@[simp, grind =]
theorem wendlandPolyKernel_self (d q : ℕ) (x : V) :
    wendlandPolyKernel d q x x = 1 := by
  rw [wendlandPolyKernel_apply, sub_self, norm_zero]
  exact div_self (wendlandRaw_at_zero_pos d q).ne'

/-- Symmetry of `PaperLib.ProbabilityTheory.wendlandPolyKernel`. -/
theorem wendlandPolyKernel_symm (d q : ℕ) (x y : V) :
    wendlandPolyKernel d q x y = wendlandPolyKernel d q y x := by
  simp [wendlandPolyKernel_apply, norm_sub_rev]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.wendlandPolyKernel`. -/
theorem wendlandPolyKernel_nonneg (d q : ℕ) (x y : V) :
    0 ≤ wendlandPolyKernel d q x y :=
  div_nonneg (wendlandRaw_nonneg d q (norm_nonneg _)) (wendlandRaw_at_zero_pos d q).le

/-- Unit upper bound `wendlandPolyKernel d q x y ≤ 1`. -/
theorem wendlandPolyKernel_le_one (d q : ℕ) (x y : V) :
    wendlandPolyKernel d q x y ≤ 1 :=
  (div_le_one (wendlandRaw_at_zero_pos d q)).mpr (wendlandRaw_le_at_zero d q (norm_nonneg _))

/-- Compact support of `PaperLib.ProbabilityTheory.wendlandPolyKernel`: it vanishes whenever
$\|x - y\| \ge 1$. -/
@[simp, grind =]
theorem wendlandPolyKernel_of_one_le (d q : ℕ) {x y : V} (hxy : 1 ≤ ‖x - y‖) :
    wendlandPolyKernel d q x y = 0 := by
  rw [wendlandPolyKernel_apply, wendlandRaw_of_one_le d q hxy, zero_div]

/-- Joint continuity of `PaperLib.ProbabilityTheory.wendlandPolyKernel` on `V × V`. -/
@[fun_prop]
theorem continuous_wendlandPolyKernel (d q : ℕ) :
    Continuous (fun p : V × V ↦ wendlandPolyKernel d q p.1 p.2) :=
  ((continuous_wendlandRaw d q).comp
    (continuous_norm.comp (continuous_fst.sub continuous_snd))).div_const _

/-- On any seminormed space containing two points at distance at least $1$,
`wendlandPolyKernel d q` is non-constant. -/
theorem wendlandPolyKernel_nonconst_of_exists_dist_ge_one (d q : ℕ)
    (h : ∃ x y : V, 1 ≤ ‖x - y‖) :
    ∃ x y : V, wendlandPolyKernel d q x y ≠ wendlandPolyKernel d q x x := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨x, y, ?_⟩
  rw [wendlandPolyKernel_of_one_le d q hxy, wendlandPolyKernel_self]
  exact zero_ne_one

/-- On any nontrivial real normed space `W`, `wendlandPolyKernel d q` is non-constant. -/
theorem wendlandPolyKernel_nonconst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Nontrivial W] (d q : ℕ) :
    ∃ x y : W, wendlandPolyKernel d q x y ≠ wendlandPolyKernel d q x x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine wendlandPolyKernel_nonconst_of_exists_dist_ge_one d q ⟨0, (1 / ‖v‖) • v, ?_⟩
  rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnorm),
    one_div_mul_cancel hnorm.ne']

end PolyKernel

end WendlandKernel

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/- Concrete positive witness on `ℝ` for `PaperLib.ProbabilityTheory.gammaExpKernel` at
$\gamma = 1/2$, $\ell = 1$, showing strict interior values in $(0, 1)$ and the Hölder increment
bound. -/
private theorem exists_gammaExpKernel_witness :
    0 < gammaExpKernel (1 / 2) 1 (0 : ℝ) 1 ∧
    gammaExpKernel (1 / 2) 1 (0 : ℝ) 1 < 1 ∧
    1 - gammaExpKernel (1 / 2) 1 (0 : ℝ) 1 ≤ (‖(0 : ℝ) - 1‖ / 1) ^ (1 / 2 : ℝ) :=
  ⟨gammaExpKernel_pos _ _ _ _,
    gammaExpKernel_lt_one_of_ne (1 / 2) zero_lt_one zero_ne_one,
    one_sub_gammaExpKernel_le _ _ _ _⟩

/- Sharpness check for positive length scale $\ell > 0$ using non-zero scale $\ell = -1$:
at $\gamma = 1$, $\ell = -1$, $k_{1, -1}(0, 1) = e^1 > 1$. -/
private theorem one_lt_gammaExpKernel_neg_scale :
    1 < gammaExpKernel 1 (-1) (0 : ℝ) 1 := by
  rw [gammaExpKernel_apply]
  have hnorm : ‖(0 : ℝ) - 1‖ = 1 := by norm_num
  rw [hnorm, div_neg, div_one, Real.rpow_one, neg_neg, Real.one_lt_exp_iff]
  exact zero_lt_one

/- Positive semidefiniteness witness for the first-order Dirichlet cosine kernel
`dirichletCosKernel 1`. -/
private theorem posSemidef_dirichletCosKernel_one :
    Matrix.PosSemidef (dirichletCosKernel 1) :=
  posSemidef_dirichletCosKernel 1

/- Positive non-constancy witness for `dirichletCosKernel 1` at $(0, \pi)$, where
$D_1(0, \pi) = -1/3 < 1$. -/
private theorem exists_dirichletCosKernel_nonconst_witness :
    dirichletCosKernel 1 0 Real.pi = -(1 / 3 : ℝ) ∧
    dirichletCosKernel 1 0 Real.pi < 1 := by
  have hval : dirichletCosKernel 1 0 Real.pi = -(1 / 3 : ℝ) := by
    rw [dirichletCosKernel_apply]
    simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, one_mul, zero_sub,
      Real.cos_neg, Real.cos_pi]
    norm_num
  exact ⟨hval, by linarith⟩

/- Concrete witness for the normalized Wendland $(d, q) = (3, 1)$ kernel on `ℝ`, verifying
$K^{\mathrm{Wend}}_{3, 1}(0, 0) = 1$, $K^{\mathrm{Wend}}_{3, 1}(0, 1/2) = 3/16 \in (0, 1)$, and
compact-support vanishing $K^{\mathrm{Wend}}_{3, 1}(0, 1) = 0$. -/
private theorem exists_wendlandPolyKernel_witness :
    wendlandPolyKernel 3 1 (0 : ℝ) 0 = 1 ∧
    wendlandPolyKernel 3 1 (0 : ℝ) (1 / 2) = 3 / 16 ∧
    0 < wendlandPolyKernel 3 1 (0 : ℝ) (1 / 2) ∧
    wendlandPolyKernel 3 1 (0 : ℝ) (1 / 2) < 1 ∧
    wendlandPolyKernel 3 1 (0 : ℝ) 1 = 0 := by
  have hhalf : wendlandPolyKernel 3 1 (0 : ℝ) (1 / 2) = 3 / 16 := by
    rw [wendlandPolyKernel_apply, wendlandRaw_three_one,
      Wendland.wendlandPhi31_zero, Wendland.wendlandPhi31_eq]
    have hnorm : ‖(0 : ℝ) - 1 / 2‖ = 1 / 2 := by norm_num
    rw [hnorm]
    have hmax : max (1 - (1 / 2 : ℝ)) 0 = 1 / 2 := by norm_num
    rw [hmax]
    norm_num
  refine ⟨wendlandPolyKernel_self 3 1 0, hhalf, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · exact wendlandPolyKernel_of_one_le 3 1 (by norm_num)

end Witnesses

end PaperLib.ProbabilityTheory
