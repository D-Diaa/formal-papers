/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Green Kernel and $m$-Fold Symmetrization for $(k^2 + \partial_{\theta\theta})^{-1}$

Exact $2\pi$-periodic base Green kernel `PaperLib.Fourier.helmholtzKernel` and its $m$-fold
rotational symmetrization `PaperLib.Fourier.helmholtzKernelSymm` ($0 < k < m$) for the periodic
Helmholtz operator $k^2 + \partial_{\theta\theta}$ on $\mathbb{R}$ at arbitrary positive integer
frequency $k \in \mathbb{N}$ ($k \ne 0$), together with the piecewise derivative
`PaperLib.Fourier.helmholtzKernelSymmDeriv`, closed-form trigonometric representation, global
Lipschitz regularity, normalized average, sign dichotomy across the threshold $m = 2k$, and the
$k = 2$ specializations for $(4 + \partial_{\theta\theta})^{-1}$. All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Fourier.helmholtzKernel`: base $2\pi$-periodic Green kernel for
  $(k^2 + \partial_{\theta\theta})^{-1}$ (returning $0$ when $k = 0$).
* `PaperLib.Fourier.helmholtzKernelSymm`: $m$-fold rotationally symmetrized $(2\pi/m)$-periodic
  Green kernel (returning $0$ outside the non-resonant regime $0 < k < m$).
* `PaperLib.Fourier.helmholtzKernelSymmDeriv`: piecewise derivative of
  `PaperLib.Fourier.helmholtzKernelSymm` away from $(2\pi/m)\mathbb{Z}$.

## Main results

* `PaperLib.Fourier.helmholtzKernel_def`, `PaperLib.Fourier.helmholtzKernel_add_two_pi`,
  `PaperLib.Fourier.periodic_helmholtzKernel`, `PaperLib.Fourier.helmholtzKernel_zero`,
  `PaperLib.Fourier.helmholtzKernel_pi`, `PaperLib.Fourier.helmholtzKernel_eq_on_Icc`,
  `PaperLib.Fourier.even_helmholtzKernel`, `PaperLib.Fourier.continuous_helmholtzKernel`:
  periodicity, nodal evaluations, closed form on $[0, 2\pi]$, symmetry, and continuity of the base
  kernel.
* `PaperLib.Fourier.helmholtzKernelSymm_def`, `PaperLib.Fourier.helmholtzKernelSymm_add_period`,
  `PaperLib.Fourier.periodic_helmholtzKernelSymm`, `PaperLib.Fourier.helmholtzKernelSymm_eq_cos`,
  `PaperLib.Fourier.helmholtzKernelSymm_eq_avg`, `PaperLib.Fourier.helmholtzKernelSymm_two_mul`,
  `PaperLib.Fourier.even_helmholtzKernelSymm`, `PaperLib.Fourier.continuous_helmholtzKernelSymm`:
  closed form, $m$-fold rotational average identity, critical $m = 2k$ formula, symmetry, and
  continuity.
* `PaperLib.Fourier.helmholtzKernelSymmDeriv_def`,
  `PaperLib.Fourier.helmholtzKernelSymmDeriv_add_period`,
  `PaperLib.Fourier.periodic_helmholtzKernelSymmDeriv`,
  `PaperLib.Fourier.norm_helmholtzKernelSymmDeriv_le`,
  `PaperLib.Fourier.hasDerivAt_helmholtzKernelSymm_of_notMem`,
  `PaperLib.Fourier.lipschitzWith_helmholtzKernelSymm`,
  `PaperLib.Fourier.integral_helmholtzKernelSymm`: piecewise derivative, global Lipschitz
  regularity, and normalized integral $1/k^2$.
* `PaperLib.Fourier.helmholtzKernelSymm_ge`, `PaperLib.Fourier.helmholtzKernelSymm_nonneg`,
  `PaperLib.Fourier.helmholtzKernelSymm_pos_of_two_mul_lt`,
  `PaperLib.Fourier.helmholtzKernelSymm_two_mul_eq_zero_iff`,
  `PaperLib.Fourier.helmholtzKernelSymm_pos_ae`,
  `PaperLib.Fourier.helmholtzKernelSymm_zero_neg_of_lt_two_mul`: sharp uniform lower bounds and sign
  dichotomy across $m = 2k$.
* `PaperLib.Fourier.helmholtzKernel_two_eq_on_Icc`,
  `PaperLib.Fourier.helmholtzKernelSymm_two_four`,
  `PaperLib.Fourier.helmholtzKernelSymm_two_three_zero_neg`,
  `PaperLib.Fourier.helmholtzKernelSymm_two_pos_of_ge_five`: $k = 2$ specializations.

## References

* M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences, vol. 115,
  Springer, 2010, DOI `10.1007/978-1-4419-7055-8`.
* Ph. Clément and L. A. Peletier, *An anti-maximum principle for second-order elliptic operators*,
  J. Differential Equations **34** (1979), no. 2, 218–229,
  DOI `10.1016/0022-0396(79)90006-8`.
* A. Constantin and J. Escher, *Wave breaking for nonlinear nonlocal shallow water equations*,
  Acta Math. **181** (1998), no. 2, 229–243, DOI `10.1007/BF02392586`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Interval Real Topology NNReal

namespace PaperLib.Fourier

/-! ### 1. Base Green Kernel -/

section BaseKernel

private lemma exists_add_int_mul_mem_Ioc {p : ℝ} (hp : 0 < p) (x a : ℝ) :
    ∃ n : ℤ, x + n * p ∈ Set.Ioc a (a + p) := by
  refine ⟨-toIocDiv hp a x, ?_⟩
  have hmem := toIocMod_mem_Ioc hp a x
  have hsum : toIocMod hp a x + (toIocDiv hp a x : ℝ) * p = x := by
    have := toIocMod_add_toIocDiv_zsmul hp a x
    rwa [zsmul_eq_mul] at this
  have heq : x + ((-toIocDiv hp a x : ℤ) : ℝ) * p = toIocMod hp a x := by
    push_cast; linarith
  rwa [heq]

private lemma exists_add_int_mul_mem_Ico {p : ℝ} (hp : 0 < p) (x a : ℝ) :
    ∃ n : ℤ, x + n * p ∈ Set.Ico a (a + p) := by
  refine ⟨-toIcoDiv hp a x, ?_⟩
  have hmem := toIcoMod_mem_Ico hp a x
  have hsum : toIcoMod hp a x + (toIcoDiv hp a x : ℝ) * p = x := by
    have := toIcoMod_add_toIcoDiv_zsmul hp a x
    rwa [zsmul_eq_mul] at this
  have heq : x + ((-toIcoDiv hp a x : ℤ) : ℝ) * p = toIcoMod hp a x := by
    push_cast; linarith
  rwa [heq]

private lemma toIocMod_two_pi_eq_self {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    toIocMod Real.two_pi_pos (-Real.pi) θ = θ :=
  (toIocMod_eq_self Real.two_pi_pos).mpr <| by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hθ

private lemma toIocMod_two_pi_eq_sub_two_pi {θ : ℝ} (hθ : θ ∈ Set.Ioc Real.pi (3 * Real.pi)) :
    toIocMod Real.two_pi_pos (-Real.pi) θ = θ - 2 * Real.pi := by
  have h : θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ.left], by linarith [hθ.right]⟩
  calc
    toIocMod Real.two_pi_pos (-Real.pi) θ
        = toIocMod Real.two_pi_pos (-Real.pi) ((θ - 2 * Real.pi) + 2 * Real.pi) := by ring_nf
    _ = toIocMod Real.two_pi_pos (-Real.pi) (θ - 2 * Real.pi) :=
        toIocMod_add_right Real.two_pi_pos (-Real.pi) _
    _ = θ - 2 * Real.pi := toIocMod_two_pi_eq_self h

private lemma sin_nat_mul_toIocMod_two_pi (k : ℕ) (θ : ℝ) :
    Real.sin (k * toIocMod Real.two_pi_pos (-Real.pi) θ) = Real.sin (k * θ) := by
  have h : toIocMod Real.two_pi_pos (-Real.pi) θ +
      (toIocDiv Real.two_pi_pos (-Real.pi) θ : ℝ) * (2 * Real.pi) = θ := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ
    rwa [zsmul_eq_mul] at this
  calc
    Real.sin (k * toIocMod Real.two_pi_pos (-Real.pi) θ)
        = Real.sin (k * toIocMod Real.two_pi_pos (-Real.pi) θ +
            (((k : ℤ) * toIocDiv Real.two_pi_pos (-Real.pi) θ : ℤ) : ℝ) * (2 * Real.pi)) :=
          (Real.sin_add_int_mul_two_pi _ _).symm
    _ = Real.sin (k * θ) := by
      congr 1; push_cast; linear_combination (k : ℝ) * h

private lemma cos_nat_mul_toIocMod_two_pi (k : ℕ) (θ : ℝ) :
    Real.cos (k * toIocMod Real.two_pi_pos (-Real.pi) θ) = Real.cos (k * θ) := by
  have h : toIocMod Real.two_pi_pos (-Real.pi) θ +
      (toIocDiv Real.two_pi_pos (-Real.pi) θ : ℝ) * (2 * Real.pi) = θ := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) θ
    rwa [zsmul_eq_mul] at this
  calc
    Real.cos (k * toIocMod Real.two_pi_pos (-Real.pi) θ)
        = Real.cos (k * toIocMod Real.two_pi_pos (-Real.pi) θ +
            (((k : ℤ) * toIocDiv Real.two_pi_pos (-Real.pi) θ : ℤ) : ℝ) * (2 * Real.pi)) :=
          (Real.cos_add_int_mul_two_pi _ _).symm
    _ = Real.cos (k * θ) := by
      congr 1; push_cast; linear_combination (k : ℝ) * h

/-- The $2\pi$-periodic Green kernel for $(k^2 + \partial_{\theta\theta})^{-1}$ ($k \ne 0$) on
functions orthogonal to $\sin(k\theta)$ and $\cos(k\theta)$, extending
$K_k(\theta) = \frac{\pi}{k}\sin(k\theta)\,\mathrm{sgn}(\theta)
  - \frac{1}{k}\theta\sin(k\theta) - \frac{1}{2k^2}\cos(k\theta)$ from $(-\pi, \pi]$ to
$\mathbb{R}$ (and returning $0$ when $k = 0$). -/
def helmholtzKernel (k : ℕ) (θ : ℝ) : ℝ :=
  if k = 0 then 0
  else
    let u := toIocMod Real.two_pi_pos (-Real.pi) θ
    (Real.pi / k) * Real.sin (k * u) * Real.sign u - (1 / (k : ℝ)) * u * Real.sin (k * u) -
      (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * u)

/-- Unfolding formula for `helmholtzKernel k θ` when `k ≠ 0`. -/
theorem helmholtzKernel_def {k : ℕ} (hk : k ≠ 0) (θ : ℝ) :
    helmholtzKernel k θ =
      (Real.pi / k) * Real.sin (k * toIocMod Real.two_pi_pos (-Real.pi) θ) *
          Real.sign (toIocMod Real.two_pi_pos (-Real.pi) θ) -
        (1 / (k : ℝ)) * toIocMod Real.two_pi_pos (-Real.pi) θ *
          Real.sin (k * toIocMod Real.two_pi_pos (-Real.pi) θ) -
        (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * toIocMod Real.two_pi_pos (-Real.pi) θ) := by
  simp only [helmholtzKernel, ite_eq_right hk]

/-- Shifting by `2 * π` preserves `helmholtzKernel k`. -/
@[simp]
theorem helmholtzKernel_add_two_pi (k : ℕ) (θ : ℝ) :
    helmholtzKernel k (θ + 2 * Real.pi) = helmholtzKernel k θ := by
  by_cases hk : k = 0
  · simp only [helmholtzKernel, ite_eq_left hk]
  · simp only [helmholtzKernel_def hk, toIocMod_add_right]

/-- `helmholtzKernel k` is `(2 * π)`-periodic on `ℝ`. -/
theorem periodic_helmholtzKernel (k : ℕ) : Function.Periodic (helmholtzKernel k) (2 * Real.pi) :=
  helmholtzKernel_add_two_pi k

/-- Evaluation at `0`: `helmholtzKernel k 0 = -1 / (2 * k ^ 2)` for `k ≠ 0`. -/
@[simp]
theorem helmholtzKernel_zero {k : ℕ} (hk : k ≠ 0) :
    helmholtzKernel k 0 = -1 / (2 * (k : ℝ) ^ 2) := by
  have h0 : toIocMod Real.two_pi_pos (-Real.pi) 0 = 0 :=
    toIocMod_two_pi_eq_self ⟨by linarith [Real.pi_pos], Real.pi_nonneg⟩
  rw [helmholtzKernel_def hk, h0]
  simp [neg_div]

/-- Evaluation at `π`: `helmholtzKernel k π = -((-1 : ℝ) ^ k) / (2 * k ^ 2)` for `k ≠ 0`. -/
@[simp]
theorem helmholtzKernel_pi {k : ℕ} (hk : k ≠ 0) :
    helmholtzKernel k Real.pi = -((-1 : ℝ) ^ k) / (2 * (k : ℝ) ^ 2) := by
  have hpi : toIocMod Real.two_pi_pos (-Real.pi) Real.pi = Real.pi :=
    toIocMod_two_pi_eq_self ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [helmholtzKernel_def hk, hpi, Real.sign_of_pos Real.pi_pos, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi]
  ring

/-- On the entire closed period `[0, 2 * π]`, `helmholtzKernel k θ` (`k ≠ 0`) simplifies without
any sign or `π`-breakpoint case split to
`(π - θ) / k * sin (k * θ) - (1 / (2 * k ^ 2)) * cos (k * θ)`. -/
theorem helmholtzKernel_eq_on_Icc {k : ℕ} (hk : k ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    helmholtzKernel k θ =
      (Real.pi - θ) / k * Real.sin (k * θ) - (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * θ) := by
  rcases eq_or_lt_of_le hθ.left with rfl | h0
  · simp [hk, neg_div]
  · rcases le_or_gt θ Real.pi with hpi | hpi
    · have hu := toIocMod_two_pi_eq_self ⟨by linarith [Real.pi_pos], hpi⟩
      rw [helmholtzKernel_def hk, hu, Real.sign_of_pos h0]
      ring
    · rcases eq_or_lt_of_le hθ.right with rfl | h2pi
      · have h2 : helmholtzKernel k (2 * Real.pi) = -1 / (2 * (k : ℝ) ^ 2) := by
          rw [← zero_add (2 * Real.pi), helmholtzKernel_add_two_pi, helmholtzKernel_zero hk]
        rw [h2]
        have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
          rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℕ) * (2 * Real.pi) by ring,
            Real.sin_add_nat_mul_two_pi, Real.sin_zero]
        have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
          rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℕ) * (2 * Real.pi) by ring,
            Real.cos_add_nat_mul_two_pi, Real.cos_zero]
        rw [hsin, hcos]
        ring
      · have hu := toIocMod_two_pi_eq_sub_two_pi ⟨hpi, by linarith [Real.pi_pos]⟩
        have hneg : θ - 2 * Real.pi < 0 := by linarith
        rw [helmholtzKernel_def hk, sin_nat_mul_toIocMod_two_pi, cos_nat_mul_toIocMod_two_pi,
          hu, Real.sign_of_neg hneg]
        ring

/-- `helmholtzKernel k` is an even function on `ℝ` for every `k : ℕ`. -/
theorem even_helmholtzKernel (k : ℕ) (θ : ℝ) :
    helmholtzKernel k (-θ) = helmholtzKernel k θ := by
  by_cases hk : k = 0
  · simp only [helmholtzKernel, ite_eq_left hk]
  · have hp := periodic_helmholtzKernel k
    obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc Real.two_pi_pos θ 0
    rw [zero_add] at hn
    set x := θ + n * (2 * Real.pi)
    have hx0 : x ∈ Set.Icc 0 (2 * Real.pi) := Set.Ioc_subset_Icc_self hn
    have hx1 : 2 * Real.pi - x ∈ Set.Icc 0 (2 * Real.pi) :=
      ⟨by linarith [hn.right], by linarith [hn.left]⟩
    have h1 : helmholtzKernel k θ = helmholtzKernel k x := (hp.int_mul n θ).symm
    have h2 : helmholtzKernel k (-θ) = helmholtzKernel k (2 * Real.pi - x) := by
      calc
        helmholtzKernel k (-θ) = helmholtzKernel k (-θ + ((1 - n : ℤ) : ℝ) * (2 * Real.pi)) :=
          (hp.int_mul (1 - n) (-θ)).symm
        _ = helmholtzKernel k (2 * Real.pi - x) := by
          congr 1; push_cast; simp only [x]; ring
    rw [h1, h2, helmholtzKernel_eq_on_Icc hk hx0, helmholtzKernel_eq_on_Icc hk hx1]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi - x)) = -Real.sin (k * x) := by
      rw [show (k : ℝ) * (2 * Real.pi - x) = -(k * x) + (k : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg]
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi - x)) = Real.cos (k * x) := by
      rw [show (k : ℝ) * (2 * Real.pi - x) = -(k * x) + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hsin, hcos]
    ring

/-- Global continuity of `helmholtzKernel k` on `ℝ` for every `k : ℕ`. -/
@[fun_prop]
theorem continuous_helmholtzKernel (k : ℕ) : Continuous (helmholtzKernel k) := by
  by_cases hk : k = 0
  · have hzero : helmholtzKernel k = fun _ ↦ 0 := funext fun θ ↦ by
      simp only [helmholtzKernel, ite_eq_left hk]
    rw [hzero]
    exact continuous_const
  · let g : ℝ → ℝ := fun θ ↦
      (Real.pi - θ) / k * Real.sin (k * θ) - (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * θ)
    have hg_cont : Continuous g := by fun_prop
    have hshift_eq : ∀ (n : ℤ) {θ : ℝ},
        θ ∈ Set.Icc (n * (2 * Real.pi)) ((n + 1) * (2 * Real.pi)) →
        helmholtzKernel k θ = g (θ - n * (2 * Real.pi)) := by
      intro n θ hθ
      have hsub : θ - n * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨by linarith [hθ.left], by linarith [hθ.right]⟩
      dsimp only [g]
      rw [← helmholtzKernel_eq_on_Icc hk hsub]
      exact ((periodic_helmholtzKernel k).sub_int_mul_eq n).symm
    rw [continuous_iff_continuousAt]
    intro θ₀
    by_cases h0 : ∃ n : ℤ, θ₀ = n * (2 * Real.pi)
    · rcases h0 with ⟨n, rfl⟩
      have hright : ContinuousWithinAt (helmholtzKernel k) (Set.Ici (n * (2 * Real.pi)))
          (n * (2 * Real.pi)) := by
        have hnhds : Set.Icc (n * (2 * Real.pi)) ((n + 1) * (2 * Real.pi)) ∈
            𝓝[Set.Ici (n * (2 * Real.pi))] (n * (2 * Real.pi)) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Iio ((n + 1) * (2 * Real.pi)), Iio_mem_nhds (by linarith [Real.pi_pos]),
            fun x hx ↦ ⟨hx.right, hx.left.le⟩⟩
        have hcont_r : ContinuousWithinAt (fun x ↦ g (x - n * (2 * Real.pi)))
            (Set.Ici (n * (2 * Real.pi))) (n * (2 * Real.pi)) := by fun_prop
        exact hcont_r.congr_of_eventuallyEq
          (eventually_of_mem hnhds fun x hx ↦ hshift_eq n hx)
          (hshift_eq n ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      have hleft : ContinuousWithinAt (helmholtzKernel k) (Set.Iic (n * (2 * Real.pi)))
          (n * (2 * Real.pi)) := by
        have hnhds : Set.Icc (((n - 1 : ℤ) : ℝ) * (2 * Real.pi))
            ((((n - 1 : ℤ) : ℝ) + 1) * (2 * Real.pi)) ∈
            𝓝[Set.Iic (n * (2 * Real.pi))] (n * (2 * Real.pi)) := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Set.Ioi (((n - 1 : ℤ) : ℝ) * (2 * Real.pi)),
            Ioi_mem_nhds (by push_cast; linarith [Real.pi_pos]), fun x hx ↦ ?_⟩
          refine ⟨hx.left.le, ?_⟩
          have hle : x ≤ (n : ℝ) * (2 * Real.pi) := hx.right
          push_cast; linarith
        have hcont_l : ContinuousWithinAt (fun x ↦ g (x - ((n - 1 : ℤ) : ℝ) * (2 * Real.pi)))
            (Set.Iic (n * (2 * Real.pi))) (n * (2 * Real.pi)) := by fun_prop
        exact hcont_l.congr_of_eventuallyEq
          (eventually_of_mem hnhds fun x hx ↦ hshift_eq (n - 1) hx)
          (hshift_eq (n - 1) ⟨by push_cast; linarith [Real.pi_pos], by push_cast; linarith⟩)
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc Real.two_pi_pos θ₀ 0
      rw [zero_add] at hn
      have hn_ioo : θ₀ + n * (2 * Real.pi) ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨hn.left, lt_of_le_of_ne hn.right fun heq ↦ h0 ⟨1 - n, by push_cast; linarith⟩⟩
      have hopen : IsOpen ((fun θ : ℝ ↦ θ + n * (2 * Real.pi)) ⁻¹' Set.Ioo 0 (2 * Real.pi)) :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      have hg_shift : ContinuousAt (fun θ : ℝ ↦ g (θ + n * (2 * Real.pi))) θ₀ := by fun_prop
      refine hg_shift.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hn_ioo] with θ hθ
      dsimp only [g]
      rw [← helmholtzKernel_eq_on_Icc hk (Set.Ioo_subset_Icc_self hθ)]
      exact ((periodic_helmholtzKernel k).int_mul n θ).symm

end BaseKernel

/-! ### 2. $m$-Fold Symmetrized Kernel and Closed-Form Trigonometric Formula -/

section SymmetrizedKernel

private lemma two_pi_div_pos {k m : ℕ} (hkm : k < m) : 0 < 2 * Real.pi / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  positivity

private lemma k_pi_div_pos {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) : 0 < k * Real.pi / m := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  positivity

private lemma k_pi_div_lt_pi {k m : ℕ} (hkm : k < m) : k * Real.pi / m < Real.pi := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  have hkm_real : (k : ℝ) < m := by exact_mod_cast hkm
  rw [div_lt_iff₀ hm0]
  nlinarith [Real.pi_pos]

private lemma sin_k_pi_div_pos {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    0 < Real.sin (k * Real.pi / m) :=
  Real.sin_pos_of_pos_of_lt_pi (k_pi_div_pos hk hkm) (k_pi_div_lt_pi hkm)

/-- The $m$-fold symmetrized periodic Green kernel for $(k^2 + \partial_{\theta\theta})^{-1}$
on $(2\pi / m)$-periodic functions ($0 < k < m$), defined as the $(2\pi / m)$-periodic extension
of $\frac{\pi}{k m \sin(k\pi / m)} \cos\bigl(k(\theta - \pi / m)\bigr)$ from $(0, 2\pi / m]$ to
$\mathbb{R}$ (and returning $0$ when $\neg(0 < k < m)$). -/
def helmholtzKernelSymm (k m : ℕ) (θ : ℝ) : ℝ :=
  if h : 0 < k ∧ k < m then
    let hk_pos : 0 < 2 * Real.pi / m :=
      div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.right))
    let u := toIocMod hk_pos 0 θ
    (Real.pi / (k * m * Real.sin (k * Real.pi / m))) * Real.cos (k * (u - Real.pi / m))
  else 0

/-- Unfolding formula for `helmholtzKernelSymm k m θ` in the non-resonant regime `0 < k < m`. -/
theorem helmholtzKernelSymm_def {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    helmholtzKernelSymm k m θ =
      (Real.pi / (k * m * Real.sin (k * Real.pi / m))) *
        Real.cos (k * (toIocMod (div_pos Real.two_pi_pos
          (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm))) 0 θ - Real.pi / m)) := by
  have h : 0 < k ∧ k < m := ⟨Nat.pos_of_ne_zero hk, hkm⟩
  simp only [helmholtzKernelSymm, dite_eq_left h]

/-- Shifting by `2 * π / m` preserves `helmholtzKernelSymm k m`. -/
@[simp]
theorem helmholtzKernelSymm_add_period (k m : ℕ) (θ : ℝ) :
    helmholtzKernelSymm k m (θ + 2 * Real.pi / m) = helmholtzKernelSymm k m θ := by
  by_cases h : 0 < k ∧ k < m
  · simp only [helmholtzKernelSymm, dite_eq_left h, toIocMod_add_right]
  · simp only [helmholtzKernelSymm, dite_eq_right h]

/-- `helmholtzKernelSymm k m` is `(2 * π / m)`-periodic on `ℝ`. -/
theorem periodic_helmholtzKernelSymm (k m : ℕ) :
    Function.Periodic (helmholtzKernelSymm k m) (2 * Real.pi / m) :=
  helmholtzKernelSymm_add_period k m

/-- Exact closed form on `[0, 2 * π / m]` for `0 < k < m`:
`helmholtzKernelSymm k m θ = (π / (k * m * sin (k * π / m))) * cos (k * (θ - π / m))`. -/
theorem helmholtzKernelSymm_eq_cos {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi / m)) :
    helmholtzKernelSymm k m θ =
      (Real.pi / (k * m * Real.sin (k * Real.pi / m))) * Real.cos (k * (θ - Real.pi / m)) := by
  rw [helmholtzKernelSymm_def hk hkm]
  rcases eq_or_lt_of_le hθ.left with rfl | hpos
  · have hmod : toIocMod (two_pi_div_pos hkm) 0 0 = 2 * Real.pi / m := by
      simp [toIocMod_apply_left]
    rw [hmod]
    congr 1
    rw [show (k : ℝ) * (2 * Real.pi / m - Real.pi / m) = k * Real.pi / m by ring,
      show (k : ℝ) * (0 - Real.pi / m) = -(k * Real.pi / m) by ring, Real.cos_neg]
  · have hmod : toIocMod (two_pi_div_pos hkm) 0 θ = θ :=
      (toIocMod_eq_self (two_pi_div_pos hkm)).mpr (by simpa [zero_add] using ⟨hpos, hθ.right⟩)
    rw [hmod]

private lemma complex_exp_pow_m (k m : ℕ) (hm : m ≠ 0) :
    Complex.exp (2 * k * Real.pi * Complex.I / m) ^ m = 1 := by
  have harg :
      (m : ℂ) * (2 * k * Real.pi * Complex.I / m) = (k : ℕ) * (2 * Real.pi * Complex.I) := by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [hm0]
  rw [← Complex.exp_nat_mul, harg]
  exact Complex.exp_nat_mul_two_pi_mul_I k

private lemma complex_sum_range_geom_eq_zero {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    ∑ j ∈ Finset.range m, Complex.exp (2 * k * Real.pi * Complex.I / m) ^ j = 0 := by
  have hm0_nat : m ≠ 0 := Nat.ne_zero_of_lt hkm
  set w : ℂ := Complex.exp (2 * k * Real.pi * Complex.I / m)
  have hw_ne : w ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0_nat
    have hre : 2 * k * Real.pi / m = n * (2 * Real.pi) := by
      have hL : (2 * k * Real.pi * Complex.I / m : ℂ) =
          ((2 * k * Real.pi / m : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hR : (n : ℂ) * (2 * Real.pi * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hL, hR] at hn
      have him := congrArg Complex.im hn
      simpa using him
    have hk_eq : (n : ℝ) * m = k := by
      field_simp [hm0] at hre
      nlinarith [Real.pi_pos]
    have hk_int : n * (m : ℤ) = k := by exact_mod_cast hk_eq
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hkm_int : (k : ℤ) < m := by exact_mod_cast hkm
    rcases le_or_gt n 0 with hn_le | hn_pos
    · have hle : n * (m : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn_le (by omega)
      omega
    · have hge : (m : ℤ) ≤ n * (m : ℤ) := le_mul_of_one_le_left (by omega) hn_pos
      omega
  have hsum := geom_sum_mul w m
  rw [complex_exp_pow_m k m hm0_nat, sub_self] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hw_ne)

private lemma complex_sum_range_mul_geom {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    (Complex.exp (2 * k * Real.pi * Complex.I / m) - 1) *
      ∑ j ∈ Finset.range m, (j : ℂ) * Complex.exp (2 * k * Real.pi * Complex.I / m) ^ j = m := by
  have hm0_nat : m ≠ 0 := Nat.ne_zero_of_lt hkm
  set w : ℂ := Complex.exp (2 * k * Real.pi * Complex.I / m)
  have htelesc : (w - 1) * ∑ j ∈ Finset.range m, (j : ℂ) * w ^ j =
      ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℂ) * w ^ (j + 1) - (j : ℂ) * w ^ j) -
        ∑ j ∈ Finset.range m, w ^ (j + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hshift : ∑ j ∈ Finset.range m, w ^ (j + 1) = w * ∑ j ∈ Finset.range m, w ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ pow_succ' w j
  rw [htelesc, Finset.sum_range_sub (fun j ↦ (j : ℂ) * w ^ j) m, complex_exp_pow_m k m hm0_nat,
    mul_one, Nat.cast_zero, zero_mul, sub_zero, hshift, complex_sum_range_geom_eq_zero hk hkm,
    mul_zero, sub_zero]

private lemma complex_sum_exp_shift {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    ∑ j ∈ Finset.range m,
      Complex.exp (((k * (θ + j * (2 * Real.pi / m)) : ℝ) : ℂ) * Complex.I) = 0 := by
  have hmul : Complex.exp (k * θ * Complex.I) *
      ∑ j ∈ Finset.range m, Complex.exp (2 * k * Real.pi * Complex.I / m) ^ j = 0 := by
    rw [complex_sum_range_geom_eq_zero hk hkm, mul_zero]
  rw [Finset.mul_sum] at hmul
  refine Eq.trans ?_ hmul
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma sum_range_sin_add_mul {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    ∑ j ∈ Finset.range m, Real.sin (k * (θ + j * (2 * Real.pi / m))) = 0 := by
  have him := congrArg Complex.im (complex_sum_exp_shift hk hkm θ)
  rw [Complex.zero_im, Complex.im_sum] at him
  convert him using 2 with j _
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma sum_range_cos_add_mul {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    ∑ j ∈ Finset.range m, Real.cos (k * (θ + j * (2 * Real.pi / m))) = 0 := by
  have hre := congrArg Complex.re (complex_sum_exp_shift hk hkm θ)
  rw [Complex.zero_re, Complex.re_sum] at hre
  convert hre using 2 with j _
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma sum_range_natCast_mul_sin {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    ∑ j ∈ Finset.range m, (j : ℝ) * Real.sin (k * (θ + j * (2 * Real.pi / m))) =
      -(m / (2 * Real.sin (k * Real.pi / m))) * Real.cos (k * (θ - Real.pi / m)) := by
  set α : ℝ := k * Real.pi / m
  have hsin_pos : 0 < Real.sin α := sin_k_pi_div_pos hk hkm
  set w : ℂ := Complex.exp (2 * k * Real.pi * Complex.I / m)
  set S : ℂ := ∑ j ∈ Finset.range m, (j : ℂ) * w ^ j
  have hw_eq : w - 1 = 2 * Complex.I * Real.sin α * Complex.exp (α * Complex.I) := by
    have h1 : (2 * k * Real.pi * Complex.I / m : ℂ) = α * Complex.I + α * Complex.I := by
      simp only [α]; push_cast; ring
    have hdiff : Complex.exp (α * Complex.I) - Complex.exp (-(α * Complex.I)) =
        2 * Complex.I * Real.sin α := by
      rw [show -(↑α * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    calc
      w - 1 = Complex.exp (α * Complex.I) * Complex.exp (α * Complex.I) - 1 := by
        rw [show w = Complex.exp (α * Complex.I + α * Complex.I) from congrArg Complex.exp h1,
          Complex.exp_add]
      _ = (Complex.exp (α * Complex.I) - Complex.exp (-(α * Complex.I))) *
            Complex.exp (α * Complex.I) := by
        rw [sub_mul, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
      _ = 2 * Complex.I * Real.sin α * Complex.exp (α * Complex.I) := by rw [hdiff]
  have hES : Complex.exp (k * θ * Complex.I) * S =
      -(m / (2 * Real.sin α) : ℝ) * Complex.I *
        Complex.exp (((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I) := by
    have hs_ne : (2 * Complex.I * Real.sin α : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
    have h2 : (k * θ * Complex.I : ℂ) =
        α * Complex.I + ((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I := by
      simp only [α]; push_cast; ring
    apply mul_left_cancel₀ hs_ne
    calc
      (2 * Complex.I * Real.sin α) * (Complex.exp (k * θ * Complex.I) * S)
          = Complex.exp (((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I) * ((w - 1) * S) := by
        rw [h2, Complex.exp_add, hw_eq]; ring
      _ = (m : ℂ) * Complex.exp (((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I) := by
        rw [complex_sum_range_mul_geom hk hkm]; ring
      _ = (2 * Complex.I * Real.sin α) * (-(m / (2 * Real.sin α) : ℝ) * Complex.I *
            Complex.exp (((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I)) := by
        have hsin0 : Complex.sin (α : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
        have hmul : (2 * Complex.I * (Real.sin α : ℂ)) *
            (-(m / (2 * Real.sin α) : ℝ) * Complex.I) = (m : ℂ) := by
          push_cast; field_simp [hsin0]
          rw [Complex.I_sq]; ring
        rw [← mul_assoc, hmul]
  have him := congrArg Complex.im hES
  rw [Finset.mul_sum, Complex.im_sum] at him
  have hlhs : ∑ j ∈ Finset.range m, (Complex.exp (k * θ * Complex.I) * ((j : ℂ) * w ^ j)).im =
      ∑ j ∈ Finset.range m, (j : ℝ) * Real.sin (k * (θ + j * (2 * Real.pi / m))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : k * θ * Complex.I + (j : ℂ) * (2 * k * Real.pi * Complex.I / m) =
        ((k * (θ + j * (2 * Real.pi / m)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.add_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have hrhs : (-(m / (2 * Real.sin α) : ℝ) * Complex.I *
      Complex.exp (((k * (θ - Real.pi / m) : ℝ) : ℂ) * Complex.I)).im =
      -(m / (2 * Real.sin α)) * Real.cos (k * (θ - Real.pi / m)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
    ring
  rwa [hlhs, hrhs] at him

/-- Equivalence of `helmholtzKernelSymm k m θ` with the `m`-fold rotational average
`(m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (θ + j * (2 * π / m))` for `0 < k < m`. -/
theorem helmholtzKernelSymm_eq_avg {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    helmholtzKernelSymm k m θ =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (θ + j * (2 * Real.pi / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hkm)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hper_rhs : Function.Periodic
      (fun t ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (t + j * (2 * Real.pi / m)))
      (2 * Real.pi / m) := by
    intro t
    dsimp only
    congr 1
    let f : ℕ → ℝ := fun j ↦ helmholtzKernel k (t + j * (2 * Real.pi / m))
    have hsplit :
        ∑ j ∈ Finset.range m, helmholtzKernel k (t + 2 * Real.pi / m + j * (2 * Real.pi / m)) =
        ∑ j ∈ Finset.range m, f (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; congr 1; push_cast; ring
    have hsucc := Finset.sum_range_succ f m
    have hsucc' := Finset.sum_range_succ' f m
    have hlast : f m = f 0 := by
      dsimp only [f]
      rw [mul_div_cancel₀ _ hm0, Nat.cast_zero, zero_mul, add_zero]
      exact helmholtzKernel_add_two_pi k t
    rw [hsplit]
    linarith
  obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc (two_pi_div_pos hkm) θ 0
  rw [zero_add] at hn
  set u := θ + n * (2 * Real.pi / m)
  have hmem : u ∈ Set.Icc 0 (2 * Real.pi / m) := Set.Ioc_subset_Icc_self hn
  have hlhs_per : helmholtzKernelSymm k m θ = helmholtzKernelSymm k m u :=
    ((periodic_helmholtzKernelSymm k m).int_mul n θ).symm
  have hrhs_per :
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (θ + j * (2 * Real.pi / m)) =
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (u + j * (2 * Real.pi / m)) :=
    (hper_rhs.int_mul n θ).symm
  rw [hlhs_per, hrhs_per, helmholtzKernelSymm_eq_cos hk hkm hmem]
  have hterms : ∀ j ∈ Finset.range m,
      helmholtzKernel k (u + j * (2 * Real.pi / m)) =
        (Real.pi - u - j * (2 * Real.pi / m)) / k * Real.sin (k * (u + j * (2 * Real.pi / m))) -
          (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * (u + j * (2 * Real.pi / m))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have hbd : u + j * (2 * Real.pi / m) ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨add_nonneg hmem.left (by positivity), ?_⟩
      calc
        u + j * (2 * Real.pi / m) ≤ 2 * Real.pi / m + j * (2 * Real.pi / m) := by
          linarith [hmem.right]
        _ = (j + 1) * (2 * Real.pi / m) := by ring
        _ ≤ m * (2 * Real.pi / m) := by gcongr
        _ = 2 * Real.pi := by field_simp [hm0]
    rw [helmholtzKernel_eq_on_Icc hk hbd]
    ring_nf
  rw [Finset.sum_congr rfl hterms]
  have hdecomp :
      ∑ j ∈ Finset.range m,
          ((Real.pi - u - j * (2 * Real.pi / m)) / k *
              Real.sin (k * (u + j * (2 * Real.pi / m))) -
            (1 / (2 * (k : ℝ) ^ 2)) * Real.cos (k * (u + j * (2 * Real.pi / m)))) =
        ((Real.pi - u) / k) *
            ∑ j ∈ Finset.range m, Real.sin (k * (u + j * (2 * Real.pi / m))) -
          (2 * Real.pi / (k * m)) *
            ∑ j ∈ Finset.range m, (j : ℝ) * Real.sin (k * (u + j * (2 * Real.pi / m))) -
          (1 / (2 * (k : ℝ) ^ 2)) *
            ∑ j ∈ Finset.range m, Real.cos (k * (u + j * (2 * Real.pi / m))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp, sum_range_sin_add_mul hk hkm u, sum_range_cos_add_mul hk hkm u,
    sum_range_natCast_mul_sin hk hkm u]
  have hsin0 : Real.sin (k * Real.pi / m) ≠ 0 := (sin_k_pi_div_pos hk hkm).ne'
  field_simp [hk0, hm0, hsin0]
  ring

/-- At the critical threshold `m = 2 * k` (`k ≠ 0`), the symmetrized kernel reduces everywhere to
`(π / (2 * k ^ 2)) * |sin (k * θ)|`. -/
theorem helmholtzKernelSymm_two_mul {k : ℕ} (hk : k ≠ 0) (θ : ℝ) :
    helmholtzKernelSymm k (2 * k) θ = (Real.pi / (2 * (k : ℝ) ^ 2)) * |Real.sin (k * θ)| := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hkm : k < 2 * k := by omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hper_rhs :
      Function.Periodic (fun t ↦ (Real.pi / (2 * (k : ℝ) ^ 2)) * |Real.sin (k * t)|)
        (2 * Real.pi / (2 * k : ℕ)) := by
    intro t
    dsimp only
    have hsin : Real.sin ((k : ℝ) * (t + 2 * Real.pi / (2 * k : ℕ))) = -Real.sin (k * t) := by
      have harg : (k : ℝ) * (t + 2 * Real.pi / (2 * k : ℕ)) = k * t + Real.pi := by
        push_cast; field_simp [hk0]
      rw [harg, Real.sin_add_pi]
    rw [hsin, abs_neg]
  obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc (two_pi_div_pos hkm) θ 0
  rw [zero_add] at hn
  set u := θ + n * (2 * Real.pi / (2 * k : ℕ))
  have hmem : u ∈ Set.Icc 0 (2 * Real.pi / (2 * k : ℕ)) := Set.Ioc_subset_Icc_self hn
  have hlhs_per : helmholtzKernelSymm k (2 * k) θ = helmholtzKernelSymm k (2 * k) u :=
    ((periodic_helmholtzKernelSymm k (2 * k)).int_mul n θ).symm
  have hrhs_per :
      (Real.pi / (2 * (k : ℝ) ^ 2)) * |Real.sin (k * θ)| =
        (Real.pi / (2 * (k : ℝ) ^ 2)) * |Real.sin (k * u)| := by
    have := (hper_rhs.int_mul n θ).symm
    simpa [u] using this
  rw [hlhs_per, hrhs_per, helmholtzKernelSymm_eq_cos hk hkm hmem]
  have hcos : Real.cos (k * (u - Real.pi / (2 * k : ℕ))) = Real.sin (k * u) := by
    have harg : (k : ℝ) * (u - Real.pi / (2 * k : ℕ)) = k * u - Real.pi / 2 := by
      push_cast; field_simp [hk0]
    rw [harg, Real.cos_sub_pi_div_two]
  have hku_le : (k : ℝ) * u ≤ Real.pi := by
    calc
      (k : ℝ) * u ≤ (k : ℝ) * (2 * Real.pi / (2 * k : ℕ)) :=
        mul_le_mul_of_nonneg_left hmem.right (Nat.cast_nonneg k)
      _ = Real.pi := by push_cast; field_simp [hk0]
  have hsin_nn : 0 ≤ Real.sin (k * u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (Nat.cast_nonneg k) hmem.left) hku_le
  have hkpi : (k : ℝ) * Real.pi / (2 * k : ℕ) = Real.pi / 2 := by
    push_cast; field_simp [hk0]
  rw [hcos, abs_of_nonneg hsin_nn, hkpi, Real.sin_pi_div_two]
  push_cast
  ring

/-- `helmholtzKernelSymm k m` is an even function on `ℝ` for `0 < k < m`. -/
theorem even_helmholtzKernelSymm {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    helmholtzKernelSymm k m (-θ) = helmholtzKernelSymm k m θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hkm)
  rw [helmholtzKernelSymm_eq_avg hk hkm, helmholtzKernelSymm_eq_avg hk hkm]
  congr 1
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hsplit := Finset.sum_range_succ'
    (fun j ↦ helmholtzKernel k (-θ + j * (2 * Real.pi / m))) (m - 1)
  have hsplit2 := Finset.sum_range_succ'
    (fun j ↦ helmholtzKernel k (θ + j * (2 * Real.pi / m))) (m - 1)
  rw [hm1] at hsplit hsplit2
  have hrev : ∑ j ∈ Finset.range (m - 1),
      helmholtzKernel k (-θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) =
      ∑ j ∈ Finset.range (m - 1),
        helmholtzKernel k (θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hidx : m - 1 - 1 - j + 1 = m - (j + 1) := by omega
    rw [hidx, Nat.cast_sub (by omega : j + 1 ≤ m)]
    have harg : -θ + ((m : ℝ) - ((j + 1 : ℕ) : ℝ)) * (2 * Real.pi / m) =
        -(θ + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / m)) + 2 * Real.pi := by
      field_simp [hm0]; ring
    rw [harg, helmholtzKernel_add_two_pi, even_helmholtzKernel]
  rw [hsplit, hsplit2, hrev]
  simp [even_helmholtzKernel]

/-- Global continuity of `helmholtzKernelSymm k m` on `ℝ` for all `k, m : ℕ`. -/
@[fun_prop]
theorem continuous_helmholtzKernelSymm (k m : ℕ) : Continuous (helmholtzKernelSymm k m) := by
  by_cases h : 0 < k ∧ k < m
  · have hk : k ≠ 0 := h.left.ne'
    have hkm : k < m := h.right
    have heq : helmholtzKernelSymm k m =
        fun θ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, helmholtzKernel k (θ + j * (2 * Real.pi / m)) :=
      funext (helmholtzKernelSymm_eq_avg hk hkm)
    rw [heq]
    have hterm : ∀ j ∈ Finset.range m,
        Continuous (fun θ : ℝ ↦ helmholtzKernel k (θ + j * (2 * Real.pi / m))) :=
      fun j _ ↦ (continuous_helmholtzKernel k).comp (continuous_id.add continuous_const)
    fun_prop
  · have hzero : helmholtzKernelSymm k m = fun _ ↦ 0 := funext fun θ ↦ by
      simp only [helmholtzKernelSymm, dite_eq_right h]
    rw [hzero]
    exact continuous_const

/-- Piecewise derivative of `helmholtzKernelSymm k m` away from `(2 * π / m) * ℤ`, given by the
`(2 * π / m)`-periodic extension of
`-(π / (m * sin (k * π / m))) * sin (k * (θ - π / m))` from `(0, 2 * π / m]` (and returning `0`
when `¬(0 < k < m)`). -/
def helmholtzKernelSymmDeriv (k m : ℕ) (θ : ℝ) : ℝ :=
  if h : 0 < k ∧ k < m then
    let hk_pos : 0 < 2 * Real.pi / m :=
      div_pos Real.two_pi_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h.right))
    let u := toIocMod hk_pos 0 θ
    (-(Real.pi / (m * Real.sin (k * Real.pi / m))) * Real.sin (k * (u - Real.pi / m)))
  else 0

/-- Unfolding formula for `helmholtzKernelSymmDeriv k m θ` in the non-resonant regime
`0 < k < m`. -/
theorem helmholtzKernelSymmDeriv_def {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    helmholtzKernelSymmDeriv k m θ =
      -(Real.pi / (m * Real.sin (k * Real.pi / m))) *
        Real.sin (k * (toIocMod (div_pos Real.two_pi_pos
          (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm))) 0 θ - Real.pi / m)) := by
  have h : 0 < k ∧ k < m := ⟨Nat.pos_of_ne_zero hk, hkm⟩
  simp only [helmholtzKernelSymmDeriv, dite_eq_left h]

/-- Shifting by `2 * π / m` preserves `helmholtzKernelSymmDeriv k m`. -/
@[simp]
theorem helmholtzKernelSymmDeriv_add_period (k m : ℕ) (θ : ℝ) :
    helmholtzKernelSymmDeriv k m (θ + 2 * Real.pi / m) = helmholtzKernelSymmDeriv k m θ := by
  by_cases h : 0 < k ∧ k < m
  · simp only [helmholtzKernelSymmDeriv, dite_eq_left h, toIocMod_add_right]
  · simp only [helmholtzKernelSymmDeriv, dite_eq_right h]

/-- `helmholtzKernelSymmDeriv k m` is `(2 * π / m)`-periodic on `ℝ`. -/
theorem periodic_helmholtzKernelSymmDeriv (k m : ℕ) :
    Function.Periodic (helmholtzKernelSymmDeriv k m) (2 * Real.pi / m) :=
  helmholtzKernelSymmDeriv_add_period k m

/-- Uniform bound on `helmholtzKernelSymmDeriv k m` for `0 < k < m`. -/
theorem norm_helmholtzKernelSymmDeriv_le {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    ‖helmholtzKernelSymmDeriv k m θ‖ ≤ Real.pi / (m * Real.sin (k * Real.pi / m)) := by
  rw [helmholtzKernelSymmDeriv_def hk hkm, Real.norm_eq_abs, abs_mul, abs_neg]
  have hC : 0 ≤ Real.pi / (m * Real.sin (k * Real.pi / m)) := by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
    have hsin := sin_k_pi_div_pos hk hkm
    positivity
  rw [abs_of_nonneg hC]
  exact mul_le_of_le_one_right hC (Real.abs_sin_le_one _)

/-- Pointwise differentiability of `helmholtzKernelSymm k m` away from `(2 * π / m) * ℤ` for
`0 < k < m`. -/
theorem hasDerivAt_helmholtzKernelSymm_of_notMem {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) {θ : ℝ}
    (hθ : ∀ n : ℤ, θ ≠ n * (2 * Real.pi / m)) :
    HasDerivAt (helmholtzKernelSymm k m) (helmholtzKernelSymmDeriv k m θ) θ := by
  obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc (two_pi_div_pos hkm) θ 0
  rw [zero_add] at hn
  have hmem : θ + n * (2 * Real.pi / m) ∈ Set.Ioo 0 (2 * Real.pi / m) :=
    ⟨hn.left, lt_of_le_of_ne hn.right fun heq ↦ hθ (1 - n) (by push_cast; linarith)⟩
  set C : ℝ := Real.pi / (k * m * Real.sin (k * Real.pi / m))
  let f : ℝ → ℝ := fun t ↦ C * Real.cos (k * ((t + n * (2 * Real.pi / m)) - Real.pi / m))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hf_deriv : HasDerivAt f
      (-((k : ℝ) * C) * Real.sin (k * ((θ + n * (2 * Real.pi / m)) - Real.pi / m))) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * ((t + n * (2 * Real.pi / m)) - Real.pi / m))
        (k : ℝ) θ := by
      simpa using (((hasDerivAt_id θ).add_const (n * (2 * Real.pi / m))).sub_const
        (Real.pi / m)).const_mul (k : ℝ)
    convert (hlin.cos).const_mul C using 1
    ring
  have hf'_eq : -((k : ℝ) * C) * Real.sin (k * ((θ + n * (2 * Real.pi / m)) - Real.pi / m)) =
      helmholtzKernelSymmDeriv k m θ := by
    have hmod : toIocMod (two_pi_div_pos hkm) 0 θ = θ + n * (2 * Real.pi / m) := by
      rw [← toIocMod_add_zsmul (two_pi_div_pos hkm) 0 θ n, zsmul_eq_mul]
      exact (toIocMod_eq_self (two_pi_div_pos hkm)).mpr
        (by simpa [zero_add] using Set.Ioo_subset_Ioc_self hmem)
    rw [helmholtzKernelSymmDeriv_def hk hkm, hmod]
    simp only [C]
    field_simp [hk0]
  rw [hf'_eq] at hf_deriv
  refine hf_deriv.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((fun t : ℝ ↦ t + n * (2 * Real.pi / m)) ⁻¹' Set.Ioo 0 (2 * Real.pi / m)) :=
    isOpen_Ioo.preimage (continuous_id.add continuous_const)
  filter_upwards [hopen.mem_nhds hmem] with t ht
  calc
    helmholtzKernelSymm k m t = helmholtzKernelSymm k m (t + n * (2 * Real.pi / m)) :=
      ((periodic_helmholtzKernelSymm k m).int_mul n t).symm
    _ = f t := helmholtzKernelSymm_eq_cos hk hkm (Set.Ioo_subset_Icc_self ht)

private lemma notMem_period_of_mem_Ioo {k m : ℕ} (hkm : k < m) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m))) :
    ∀ j : ℤ, θ ≠ j * (2 * Real.pi / m) := by
  intro j heq
  have hpos := two_pi_div_pos hkm
  have h1 : n < j := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith [hθ.left] : (n : ℝ) * (2 * Real.pi / m) <
      (j : ℝ) * (2 * Real.pi / m)) hpos.le)
  have h2 : j < n + 1 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith [hθ.right] : (j : ℝ) * (2 * Real.pi / m) <
      ((n : ℝ) + 1) * (2 * Real.pi / m)) hpos.le)
  omega

private lemma lipschitzOn_Icc_helmholtzKernelSymm {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (n : ℤ) :
    LipschitzOnWith ⟨Real.pi / (m * Real.sin (k * Real.pi / m)), by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
        have hsin := sin_k_pi_div_pos hk hkm
        positivity⟩
      (helmholtzKernelSymm k m)
      (Set.Icc (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m))) := by
  set L : ℝ≥0 := ⟨Real.pi / (m * Real.sin (k * Real.pi / m)), by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
    have hsin := sin_k_pi_div_pos hk hkm
    positivity⟩
  have hIoo : LipschitzOnWith L (helmholtzKernelSymm k m)
      (Set.Ioo (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m))) := by
    refine (convex_Ioo _ _).lipschitzOnWith_of_nnNorm_derivWithin_le
      (fun θ hθ ↦ (hasDerivAt_helmholtzKernelSymm_of_notMem hk hkm
        (notMem_period_of_mem_Ioo hkm hθ)).differentiableAt.differentiableWithinAt)
      fun θ hθ ↦ ?_
    have hderiv := (hasDerivAt_helmholtzKernelSymm_of_notMem hk hkm
      (notMem_period_of_mem_Ioo hkm hθ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioo (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m)) θ hθ)
    rw [hderiv, ← NNReal.coe_le_coe, coe_nnNorm]
    exact norm_helmholtzKernelSymmDeriv_le hk hkm θ
  have hcl : closure (Set.Ioo (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m))) =
      Set.Icc (n * (2 * Real.pi / m)) ((n + 1) * (2 * Real.pi / m)) :=
    closure_Ioo (by linarith [two_pi_div_pos hkm] :
      (n : ℝ) * (2 * Real.pi / m) ≠ (n + 1) * (2 * Real.pi / m))
  rw [← hcl]
  exact hIoo.closure (continuous_helmholtzKernelSymm k m).continuousOn

/-- Global Lipschitz bound for `helmholtzKernelSymm k m` (`0 < k < m`) with constant
`π / (m * sin (k * π / m))`. -/
theorem lipschitzWith_helmholtzKernelSymm {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    LipschitzWith ⟨Real.pi / (m * Real.sin (k * Real.pi / m)), by
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
        have hsin := sin_k_pi_div_pos hk hkm
        positivity⟩
      (helmholtzKernelSymm k m) := by
  set L : ℝ≥0 := ⟨Real.pi / (m * Real.sin (k * Real.pi / m)), by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
    have hsin := sin_k_pi_div_pos hk hkm
    positivity⟩
  have hp := two_pi_div_pos hkm
  have hper_le : ∀ a b : ℝ, a ≤ b → b - a ≤ 2 * Real.pi / m →
      dist (helmholtzKernelSymm k m a) (helmholtzKernelSymm k m b) ≤ L * dist a b := by
    intro a b hab hdiff
    obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ico hp a 0
    rw [zero_add] at hn
    have ha_mem : a ∈ Set.Icc (((-n : ℤ) : ℝ) * (2 * Real.pi / m))
        ((((-n : ℤ) : ℝ) + 1) * (2 * Real.pi / m)) := by
      push_cast; exact ⟨by linarith [hn.left], by linarith [hn.right]⟩
    by_cases hb_le : b ≤ (((-n : ℤ) : ℝ) + 1) * (2 * Real.pi / m)
    · exact (lipschitzOn_Icc_helmholtzKernelSymm hk hkm (-n)).dist_le_mul a ha_mem b
        ⟨ha_mem.left.trans hab, hb_le⟩
    · push Not at hb_le
      set c : ℝ := (((-n : ℤ) : ℝ) + 1) * (2 * Real.pi / m)
      have hc_eq : c = (((-n + 1 : ℤ) : ℝ)) * (2 * Real.pi / m) := by
        simp only [c]; push_cast; ring
      have hb_hi : b ≤ (((-n + 1 : ℤ) : ℝ) + 1) * (2 * Real.pi / m) := by
        have ha2 : a ≤ c := ha_mem.right
        simp only [c] at ha2
        push_cast at ha2 ⊢
        linarith
      have h1 := (lipschitzOn_Icc_helmholtzKernelSymm hk hkm (-n)).dist_le_mul a ha_mem c
        ⟨by simp only [c]; linarith [hp], le_rfl⟩
      have h2 := (lipschitzOn_Icc_helmholtzKernelSymm hk hkm (-n + 1)).dist_le_mul c
        ⟨hc_eq.ge, by rw [hc_eq]; linarith [hp]⟩ b ⟨hc_eq ▸ hb_le.le, hb_hi⟩
      calc
        dist (helmholtzKernelSymm k m a) (helmholtzKernelSymm k m b)
            ≤ dist (helmholtzKernelSymm k m a) (helmholtzKernelSymm k m c) +
                dist (helmholtzKernelSymm k m c) (helmholtzKernelSymm k m b) :=
          dist_triangle _ _ _
        _ ≤ L * dist a c + L * dist c b := add_le_add h1 h2
        _ = L * dist a b := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha_mem.right),
            abs_of_nonpos (sub_nonpos.mpr hb_le.le), abs_of_nonpos (sub_nonpos.mpr hab)]
          ring
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]
    exact this b a (le_of_not_ge hab)
  have hstep : ∀ N : ℕ, ∀ x y : ℝ, x ≤ y → y - x ≤ (N + 1 : ℝ) * (2 * Real.pi / m) →
      dist (helmholtzKernelSymm k m x) (helmholtzKernelSymm k m y) ≤ L * dist x y := by
    intro N
    induction N with
    | zero => intro x y hxy hlen; exact hper_le x y hxy (by simpa using hlen)
    | succ N ih =>
      intro x y hxy hlen
      by_cases hshort : y - x ≤ 2 * Real.pi / m
      · exact hper_le x y hxy hshort
      · push Not at hshort
        set z : ℝ := x + 2 * Real.pi / m
        have hxz : x ≤ z := by linarith [hp]
        have hzy : z ≤ y := by linarith
        have h1 := hper_le x z hxz (by simp [z])
        have h2 := ih z y hzy (by simp only [z]; push_cast at hlen ⊢; linarith)
        calc
          dist (helmholtzKernelSymm k m x) (helmholtzKernelSymm k m y)
              ≤ dist (helmholtzKernelSymm k m x) (helmholtzKernelSymm k m z) +
                  dist (helmholtzKernelSymm k m z) (helmholtzKernelSymm k m y) :=
            dist_triangle _ _ _
          _ ≤ L * dist x z + L * dist z y := add_le_add h1 h2
          _ = L * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxz),
              abs_of_nonpos (sub_nonpos.mpr hzy), abs_of_nonpos (sub_nonpos.mpr hxy)]
            ring
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / (2 * Real.pi / m))
  refine hstep N a b hab ?_
  have hle : b - a ≤ (N : ℝ) * (2 * Real.pi / m) := (div_le_iff₀ hp).mp hN
  linarith [hp]

/-- Normalized integral of `helmholtzKernelSymm k m`:
`(m / (2 * π)) * ∫ ω in (-π / m)..(π / m), helmholtzKernelSymm k m ω = 1 / k ^ 2`
for `0 < k < m`. -/
theorem integral_helmholtzKernelSymm {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) :
    (m / (2 * Real.pi)) * ∫ ω in (-Real.pi / m)..(Real.pi / m), helmholtzKernelSymm k m ω =
      1 / (k : ℝ) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hkm)
  have hper := (periodic_helmholtzKernelSymm k m).intervalIntegral_add_eq (-Real.pi / m) 0
  rw [show (-Real.pi / m : ℝ) + 2 * Real.pi / m = Real.pi / m by ring, zero_add] at hper
  rw [hper]
  set C : ℝ := Real.pi / (k * m * Real.sin (k * Real.pi / m))
  have heq : ∫ ω in (0 : ℝ)..(2 * Real.pi / m), helmholtzKernelSymm k m ω =
      ∫ ω in (0 : ℝ)..(2 * Real.pi / m), C * Real.cos (k * (ω - Real.pi / m)) := by
    refine intervalIntegral.integral_congr fun ω hω ↦ ?_
    rw [uIcc_of_le (two_pi_div_pos hkm).le] at hω
    exact helmholtzKernelSymm_eq_cos hk hkm hω
  rw [heq, intervalIntegral.integral_const_mul]
  have hint : ∫ ω in (0 : ℝ)..(2 * Real.pi / m), Real.cos (k * (ω - Real.pi / m)) =
      (2 / (k : ℝ)) * Real.sin (k * Real.pi / m) := by
    have hsub := intervalIntegral.integral_comp_mul_sub (f := Real.cos) (a := 0)
      (b := 2 * Real.pi / m) hk0 (k * Real.pi / m)
    have heq2 : ∀ ω : ℝ, (k : ℝ) * (ω - Real.pi / m) = k * ω - k * Real.pi / m := fun ω ↦ by ring
    simp_rw [heq2]
    rw [hsub, integral_cos, smul_eq_mul]
    rw [show (k : ℝ) * (2 * Real.pi / m) - k * Real.pi / m = k * Real.pi / m by ring,
      show (k : ℝ) * (0 : ℝ) - k * Real.pi / m = -(k * Real.pi / m) by ring, Real.sin_neg]
    ring
  rw [hint]
  have hsin0 : Real.sin (k * Real.pi / m) ≠ 0 := (sin_k_pi_div_pos hk hkm).ne'
  simp only [C]
  generalize Real.sin (k * Real.pi / m) = s at hsin0 ⊢
  field_simp [hk0, hm0, hsin0, Real.pi_ne_zero]

end SymmetrizedKernel

/-! ### 3. General $m = 2k$ Sign Dichotomy and $k = 2$ Specializations -/

section SignProperties

/-- Sharp uniform lower bound for `0 < k < m`:
`π / (k * m * tan (k * π / m)) ≤ helmholtzKernelSymm k m θ` for all `θ ∈ ℝ`
(agreeing with `0 ≤ helmholtzKernelSymm k (2 * k) θ` at the critical threshold `m = 2 * k`). -/
theorem helmholtzKernelSymm_ge {k m : ℕ} (hk : k ≠ 0) (hkm : k < m) (θ : ℝ) :
    Real.pi / (k * m * Real.tan (k * Real.pi / m)) ≤ helmholtzKernelSymm k m θ := by
  obtain ⟨n, hn⟩ := exists_add_int_mul_mem_Ioc (two_pi_div_pos hkm) θ 0
  rw [zero_add] at hn
  set u := θ + n * (2 * Real.pi / m)
  have hmem : u ∈ Set.Icc 0 (2 * Real.pi / m) := Set.Ioc_subset_Icc_self hn
  have hper : helmholtzKernelSymm k m θ = helmholtzKernelSymm k m u :=
    ((periodic_helmholtzKernelSymm k m).int_mul n θ).symm
  rw [hper, helmholtzKernelSymm_eq_cos hk hkm hmem]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  have habs : |k * (u - Real.pi / m)| ≤ k * Real.pi / m := by
    have h2m : Real.pi / m + Real.pi / m = 2 * Real.pi / m := by ring
    calc
      |k * (u - Real.pi / m)| = (k : ℝ) * |u - Real.pi / m| := by
        rw [abs_mul, abs_of_nonneg hk_nn]
      _ ≤ (k : ℝ) * (Real.pi / m) :=
        mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hmem.left], by linarith [hmem.right, h2m]⟩) hk_nn
      _ = k * Real.pi / m := by ring
  have hkpi_lt : k * Real.pi / m < Real.pi := k_pi_div_lt_pi hkm
  have hkpi_pos : 0 < k * Real.pi / m := k_pi_div_pos hk hkm
  have hcos_le : Real.cos (k * Real.pi / m) ≤ Real.cos (k * (u - Real.pi / m)) := by
    rw [← Real.cos_abs (k * (u - Real.pi / m))]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hkpi_lt.le⟩
      ⟨hkpi_pos.le, hkpi_lt.le⟩ habs
  have hsin_pos : 0 < Real.sin (k * Real.pi / m) := sin_k_pi_div_pos hk hkm
  have htan_eq : Real.pi / (k * m * Real.tan (k * Real.pi / m)) =
      (Real.pi / (k * m * Real.sin (k * Real.pi / m))) * Real.cos (k * Real.pi / m) := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_div_eq_mul_div, ← div_mul_eq_mul_div]
  rw [htan_eq]
  exact mul_le_mul_of_nonneg_left hcos_le (by positivity)

/-- Nonnegativity of `helmholtzKernelSymm k m` for all `k ≠ 0` and `2 * k ≤ m`. -/
theorem helmholtzKernelSymm_nonneg {k m : ℕ} (hk : k ≠ 0) (hm : 2 * k ≤ m) (θ : ℝ) :
    0 ≤ helmholtzKernelSymm k m θ := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hkm : k < m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  have hm_real : 2 * (k : ℝ) ≤ m := by exact_mod_cast hm
  have hangle_le : k * Real.pi / m ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm0 two_pos]
    nlinarith [Real.pi_pos]
  have htan_nn : 0 ≤ Real.tan (k * Real.pi / m) := by
    rcases eq_or_lt_of_le hangle_le with hpi2 | hlt
    · rw [hpi2, Real.tan_pi_div_two]
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (k_pi_div_pos hk hkm) hlt).le
  exact le_trans (by positivity) (helmholtzKernelSymm_ge hk hkm θ)

/-- Uniform strict positivity of `helmholtzKernelSymm k m` for all `k ≠ 0` and `2 * k < m`. -/
theorem helmholtzKernelSymm_pos_of_two_mul_lt {k m : ℕ} (hk : k ≠ 0) (hm : 2 * k < m) (θ : ℝ) :
    0 < Real.pi / (k * m * Real.tan (k * Real.pi / m)) ∧
      Real.pi / (k * m * Real.tan (k * Real.pi / m)) ≤ helmholtzKernelSymm k m θ := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hkm : k < m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  have hm_real : 2 * (k : ℝ) < m := by exact_mod_cast hm
  have hangle_lt : k * Real.pi / m < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm0 two_pos]
    nlinarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (k * Real.pi / m) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (k_pi_div_pos hk hkm) hangle_lt
  exact ⟨by positivity, helmholtzKernelSymm_ge hk hkm θ⟩

/-- Exact zero set at the critical threshold `m = 2 * k` (`k ≠ 0`):
`helmholtzKernelSymm k (2 * k) θ = 0 ↔ ∃ n : ℤ, (k : ℝ) * θ = n * π`. -/
theorem helmholtzKernelSymm_two_mul_eq_zero_iff {k : ℕ} (hk : k ≠ 0) (θ : ℝ) :
    helmholtzKernelSymm k (2 * k) θ = 0 ↔ ∃ n : ℤ, (k : ℝ) * θ = n * Real.pi := by
  rw [helmholtzKernelSymm_two_mul hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simp only [mul_eq_zero, div_eq_zero_iff, Real.pi_ne_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, pow_eq_zero_iff, hk0, or_self, false_or, abs_eq_zero,
    Real.sin_eq_zero_iff]
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, hn.symm⟩

/-- Almost-everywhere strict positivity of `helmholtzKernelSymm k m` for all `k ≠ 0` and
`2 * k ≤ m`. -/
theorem helmholtzKernelSymm_pos_ae {k m : ℕ} (hk : k ≠ 0) (hm : 2 * k ≤ m) :
    ∀ᵐ θ ∂(volume : Measure ℝ), 0 < helmholtzKernelSymm k m θ := by
  by_cases hm_lt : 2 * k < m
  · exact Filter.Eventually.of_forall fun θ ↦
      (helmholtzKernelSymm_pos_of_two_mul_lt hk hm_lt θ).left.trans_le
        (helmholtzKernelSymm_pos_of_two_mul_lt hk hm_lt θ).right
  · have hm_eq : m = 2 * k := by omega
    subst hm_eq
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hcount : ({θ : ℝ | ∃ n : ℤ, (k : ℝ) * θ = n * Real.pi} : Set ℝ).Countable := by
      refine (Set.countable_range (fun n : ℤ ↦ (n : ℝ) * Real.pi / k)).mono ?_
      rintro θ ⟨n, hn⟩
      refine ⟨n, ?_⟩
      field_simp [hk0]
      linarith
    filter_upwards [compl_mem_ae_iff.mpr (hcount.measure_zero (volume : Measure ℝ))] with θ hθ
    have hne : helmholtzKernelSymm k (2 * k) θ ≠ 0 := by
      rwa [ne_eq, helmholtzKernelSymm_two_mul_eq_zero_iff hk]
    exact lt_of_le_of_ne (helmholtzKernelSymm_nonneg hk le_rfl θ) hne.symm

/-- Failure of nonnegativity below the critical threshold `m = 2 * k`: for `0 < k < m < 2 * k`,
`helmholtzKernelSymm k m 0 = π / (k * m * tan (k * π / m)) < 0`. -/
theorem helmholtzKernelSymm_zero_neg_of_lt_two_mul {k m : ℕ} (hk : k ≠ 0) (hkm : k < m)
    (hm : m < 2 * k) :
    helmholtzKernelSymm k m 0 = Real.pi / (k * m * Real.tan (k * Real.pi / m)) ∧
      helmholtzKernelSymm k m 0 < 0 := by
  have hcos := helmholtzKernelSymm_eq_cos hk hkm ⟨le_rfl, (two_pi_div_pos hkm).le⟩
  rw [zero_sub, mul_neg, Real.cos_neg, mul_div_assoc'] at hcos
  have hval : helmholtzKernelSymm k m 0 = Real.pi / (k * m * Real.tan (k * Real.pi / m)) := by
    rw [hcos, Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkm)
  have hm_real : (m : ℝ) < 2 * k := by exact_mod_cast hm
  have hgt : Real.pi / 2 < k * Real.pi / m := by
    rw [div_lt_div_iff₀ two_pos hm0]
    nlinarith [Real.pi_pos]
  have hlt : k * Real.pi / m < Real.pi := k_pi_div_lt_pi hkm
  have hcos_neg : Real.cos (k * Real.pi / m) < 0 := by
    have hlt_cos := Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hlt.le⟩ hgt
    rwa [Real.cos_pi_div_two] at hlt_cos
  have hsin_pos : 0 < Real.sin (k * Real.pi / m) := sin_k_pi_div_pos hk hkm
  have hC_pos : 0 < Real.pi / (k * m * Real.sin (k * Real.pi / m)) := by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    positivity
  refine ⟨hval, ?_⟩
  rw [hcos]
  exact mul_neg_of_pos_of_neg hC_pos hcos_neg

/-- Specialization at `k = 2`: closed form on `[0, 2 * π]` for `(4 + ∂_θθ)⁻¹`. -/
theorem helmholtzKernel_two_eq_on_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    helmholtzKernel 2 θ =
      (Real.pi - θ) / 2 * Real.sin (2 * θ) - (1 / 8) * Real.cos (2 * θ) := by
  simpa using (helmholtzKernel_eq_on_Icc (k := 2) (by decide) hθ).trans (by norm_num)

/-- Specialization at `k = 2, m = 4`:
`helmholtzKernelSymm 2 4 θ = (π / 8) * |sin (2 * θ)|`. -/
theorem helmholtzKernelSymm_two_four (θ : ℝ) :
    helmholtzKernelSymm 2 4 θ = (Real.pi / 8) * |Real.sin (2 * θ)| := by
  simpa using (helmholtzKernelSymm_two_mul (k := 2) (by decide) θ).trans (by norm_num)

/-- Specialization at `k = 2, m = 3`:
`helmholtzKernelSymm 2 3 0 = -(π / (6 * √3)) < 0`. -/
theorem helmholtzKernelSymm_two_three_zero_neg :
    helmholtzKernelSymm 2 3 0 = -(Real.pi / (6 * Real.sqrt 3)) ∧
      helmholtzKernelSymm 2 3 0 < 0 := by
  obtain ⟨hval, hneg⟩ :=
    helmholtzKernelSymm_zero_neg_of_lt_two_mul (k := 2) (m := 3) (by decide) (by decide) (by decide)
  have htan : Real.tan ((2 : ℕ) * Real.pi / (3 : ℕ)) = -Real.sqrt 3 := by
    push_cast
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.tan_pi_sub,
      Real.tan_pi_div_three]
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hval' : helmholtzKernelSymm 2 3 0 = -(Real.pi / (6 * Real.sqrt 3)) := by
    rw [hval, htan]
    push_cast
    field_simp [hsq]
    ring
  exact ⟨hval', hneg⟩

/-- Specialization at `k = 2`: uniform strict positivity of `helmholtzKernelSymm 2 m` for all
`m ≥ 5`. -/
theorem helmholtzKernelSymm_two_pos_of_ge_five {m : ℕ} (hm : 5 ≤ m) (θ : ℝ) :
    0 < Real.pi / (2 * m * Real.tan (2 * Real.pi / m)) ∧
      Real.pi / (2 * m * Real.tan (2 * Real.pi / m)) ≤ helmholtzKernelSymm 2 m θ := by
  simpa using helmholtzKernelSymm_pos_of_two_mul_lt (k := 2) (by decide) (by omega : 2 * 2 < m) θ

end SignProperties

end PaperLib.Fourier
