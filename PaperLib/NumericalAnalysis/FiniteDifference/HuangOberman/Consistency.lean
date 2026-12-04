/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.HuangOberman.Weights

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Discrete Fractional Laplacian and Consistency of the Huang–Oberman Scheme

The Huang–Oberman discrete fractional Laplacian `(-Δ)_h^θ` on `ℤ → ℝ`, its symmetry,
linearity, discrete maximum principles, uniform `ℓ^∞` bound, symmetric second-difference
representation, bridge to the continuous pointwise fractional Laplacian
`TauCeti.RealFracSobolev.fracLaplacianPointwise` on `ℝ`, and quantitative `O(h^{3 - 2θ})`
consistency error estimates on `C^4_b(ℝ)` and `C_c^4(ℝ)` functions.

## Main definitions

* `PaperLib.NumericalAnalysis.discreteFracLaplacian`:
  discrete fractional Laplacian `[(−Δ)_h^θ f]_i = ∑' j, w_j^h (f i - f (i - j))`.

## Main results

* `PaperLib.NumericalAnalysis.discreteFracLaplacian_zero`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_const`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_add`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_translate`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_reflect`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_nonneg_of_isMax`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_nonpos_of_isMin`,
  `PaperLib.NumericalAnalysis.abs_discreteFracLaplacian_le_of_bdd`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_eq_tsum_nat`: algebraic, symmetry,
  maximum-principle, `ℓ^∞` stability, and symmetric second-difference properties.
* `PaperLib.NumericalAnalysis.integrable_fracLaplacianPointwise_kernel_of_bdd`,
  `PaperLib.NumericalAnalysis.fracLaplacianPointwise_eq_integral_Ioi`: one-dimensional bridge
  identifying `TauCeti.RealFracSobolev.fracLaplacianPointwise θ f x` with the folded `(0, ∞)`
  integral `C_{1, θ} ∫_{0}^{∞} (2 f x - f (x + t) - f (x - t)) t^{-1 - 2θ} dt`.
* `PaperLib.NumericalAnalysis.discreteFracLaplacian_consistency_explicit`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_consistency_of_le_one`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_consistency`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_consistency_uniform_const`,
  `PaperLib.NumericalAnalysis.discreteFracLaplacian_consistency_hasCompactSupport`: quantitative
  `O(h^{3 - 2θ})` consistency estimates between `discreteFracLaplacian` and
  `TauCeti.RealFracSobolev.fracLaplacianPointwise`.

## References

* Yanghong Huang and Adam Oberman, *Numerical Methods for the Fractional Laplacian:
  A Finite Difference-Quadrature Approach*, SIAM J. Numer. Anal. 52 (2014), 3056–3084,
  DOI `10.1137/140954040`.
* Mateusz Kwaśnicki, *Ten Equivalent Definitions of the Fractional Laplace Operator*,
  Fract. Calc. Appl. Anal. 20 (2017), 7–51, DOI `10.1515/fca-2017-0002`.
* Claudia Bucur and Enrico Valdinoci, *Nonlocal Diffusion and Applications*, Springer, 2016,
  DOI `10.1007/978-3-319-28739-3`.
* Constantine Pozrikidis, *The Fractional Laplacian*, CRC Press, 2016,
  DOI `10.1201/b19666`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Discrete Fractional Laplacian and Operator Properties -/

section DiscreteOperator

/-- Huang–Oberman discrete fractional Laplacian `(-Δ)_h^θ` acting on a grid sequence `f : ℤ → ℝ`
with step size `h : ℝ`: `[(−Δ)_h^θ f]_i = ∑' j : ℤ, w_j^h (f i - f (i - j))`. -/
def discreteFracLaplacian (θ h : ℝ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, huangObermanWeight θ h j * (f i - f (i - j))

/-- Definitional formula for `discreteFracLaplacian`. -/
theorem discreteFracLaplacian_def (θ h : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    discreteFracLaplacian θ h f i =
      ∑' j : ℤ, huangObermanWeight θ h j * (f i - f (i - j)) := by
  rfl

@[simp, grind =]
theorem discreteFracLaplacian_zero (θ h : ℝ) (i : ℤ) :
    discreteFracLaplacian θ h (0 : ℤ → ℝ) i = 0 := by
  simp [discreteFracLaplacian_def]

@[simp]
theorem discreteFracLaplacian_const (θ h c : ℝ) (i : ℤ) :
    discreteFracLaplacian θ h (fun _ ↦ c) i = 0 := by
  simp [discreteFracLaplacian_def]

@[simp]
theorem discreteFracLaplacian_neg (θ h : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    discreteFracLaplacian θ h (-f) i = -discreteFracLaplacian θ h f i := by
  rw [discreteFracLaplacian_def, discreteFracLaplacian_def, ← tsum_neg]
  congr 1; ext j
  simp only [Pi.neg_apply]
  ring

@[simp]
theorem discreteFracLaplacian_smul (θ h c : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    discreteFracLaplacian θ h (fun k ↦ c * f k) i = c * discreteFracLaplacian θ h f i := by
  simp_rw [discreteFracLaplacian_def, show ∀ j : ℤ, huangObermanWeight θ h j *
    (c * f i - c * f (i - j)) = c * (huangObermanWeight θ h j * (f i - f (i - j))) from
    fun j ↦ by ring, tsum_mul_left]

/-- Summability of the defining series of `discreteFracLaplacian θ h f i` for bounded `f` when
`0 < θ < 1`. -/
theorem summable_huangObermanWeight_mul_diff_of_bdd {θ h M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh : 0 ≤ h) {f : ℤ → ℝ} (hf : ∀ k : ℤ, |f k| ≤ M) (i : ℤ) :
    Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (f i - f (i - j))) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0)
  have hdom : Summable (fun j : ℤ ↦ (2 * M) * huangObermanWeight θ h j) :=
    (summable_huangObermanWeight hθ0 hθ1 h).mul_left (2 * M)
  refine Summable.of_norm_bounded hdom fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (huangObermanWeight_nonneg hθ0 hθ1 hh j)]
  have hdiff : |f i - f (i - j)| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hf i, hf (i - j)])
  nlinarith [huangObermanWeight_nonneg hθ0 hθ1 hh j]

/-- Additivity of `discreteFracLaplacian` under summability of the defining series. -/
theorem discreteFracLaplacian_add {θ h : ℝ} {f g : ℤ → ℝ} {i : ℤ}
    (hf : Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (f i - f (i - j))))
    (hg : Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (g i - g (i - j)))) :
    discreteFracLaplacian θ h (fun k ↦ f k + g k) i =
      discreteFracLaplacian θ h f i + discreteFracLaplacian θ h g i := by
  simp_rw [discreteFracLaplacian_def, show ∀ j : ℤ, huangObermanWeight θ h j *
    (f i + g i - (f (i - j) + g (i - j))) =
    huangObermanWeight θ h j * (f i - f (i - j)) + huangObermanWeight θ h j * (g i - g (i - j))
    from fun j ↦ by ring]
  exact hf.tsum_add hg

/-- Subtractivity of `discreteFracLaplacian` under summability of the defining series. -/
theorem discreteFracLaplacian_sub {θ h : ℝ} {f g : ℤ → ℝ} {i : ℤ}
    (hf : Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (f i - f (i - j))))
    (hg : Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (g i - g (i - j)))) :
    discreteFracLaplacian θ h (fun k ↦ f k - g k) i =
      discreteFracLaplacian θ h f i - discreteFracLaplacian θ h g i := by
  simp_rw [discreteFracLaplacian_def, show ∀ j : ℤ, huangObermanWeight θ h j *
    (f i - g i - (f (i - j) - g (i - j))) =
    huangObermanWeight θ h j * (f i - f (i - j)) - huangObermanWeight θ h j * (g i - g (i - j))
    from fun j ↦ by ring]
  exact hf.tsum_sub hg

@[simp]
theorem discreteFracLaplacian_translate (θ h : ℝ) (f : ℤ → ℝ) (m i : ℤ) :
    discreteFracLaplacian θ h (fun k ↦ f (k + m)) i = discreteFracLaplacian θ h f (i + m) := by
  simp_rw [discreteFracLaplacian_def, show ∀ j : ℤ, i - j + m = i + m - j from fun j ↦ by ring]

@[simp]
theorem discreteFracLaplacian_reflect (θ h : ℝ) (f : ℤ → ℝ) (i : ℤ) :
    discreteFracLaplacian θ h (fun k ↦ f (-k)) i = discreteFracLaplacian θ h f (-i) := by
  rw [discreteFracLaplacian_def, discreteFracLaplacian_def,
    ← Equiv.tsum_eq (Equiv.neg ℤ) (fun j ↦ huangObermanWeight θ h j * (f (-i) - f (-i - j)))]
  congr 1; ext j
  simp only [Equiv.neg_apply, huangObermanWeight_neg, show -(i - j) = -i - -j by ring]

/-- Preservation of even parity: if `f (-k) = f k` for all `k : ℤ`, then
`discreteFracLaplacian θ h f (-i) = discreteFracLaplacian θ h f i` for all `i : ℤ`. -/
theorem discreteFracLaplacian_even_symm (θ h : ℝ) {f : ℤ → ℝ} (heven : ∀ k : ℤ, f (-k) = f k)
    (i : ℤ) :
    discreteFracLaplacian θ h f (-i) = discreteFracLaplacian θ h f i := by
  rw [← discreteFracLaplacian_reflect, show (fun k : ℤ ↦ f (-k)) = f from funext heven]

/-- Discrete maximum principle (sign at global maximizer): if `f k ≤ f i` for all `k : ℤ`,
then `0 ≤ discreteFracLaplacian θ h f i`. -/
theorem discreteFracLaplacian_nonneg_of_isMax {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 ≤ h)
    {f : ℤ → ℝ} {i : ℤ} (hmax : ∀ k : ℤ, f k ≤ f i) :
    0 ≤ discreteFracLaplacian θ h f i := by
  rw [discreteFracLaplacian_def]
  exact tsum_nonneg fun j ↦
    mul_nonneg (huangObermanWeight_nonneg hθ0 hθ1 hh j) (sub_nonneg.mpr (hmax (i - j)))

/-- Discrete minimum principle (sign at global minimizer): if `f i ≤ f k` for all `k : ℤ`,
then `discreteFracLaplacian θ h f i ≤ 0`. -/
theorem discreteFracLaplacian_nonpos_of_isMin {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 ≤ h)
    {f : ℤ → ℝ} {i : ℤ} (hmin : ∀ k : ℤ, f i ≤ f k) :
    discreteFracLaplacian θ h f i ≤ 0 := by
  rw [discreteFracLaplacian_def]
  exact tsum_nonpos fun j ↦
    mul_nonpos_of_nonneg_of_nonpos (huangObermanWeight_nonneg hθ0 hθ1 hh j)
      (sub_nonpos.mpr (hmin (i - j)))

/-- Uniform `ℓ^∞` operator bound using the exact weight sum `tsum_huangObermanWeight`. -/
theorem abs_discreteFracLaplacian_le_of_bdd {θ h M : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    {f : ℤ → ℝ} (hf : ∀ k : ℤ, |f k| ≤ M) (i : ℤ) :
    |discreteFracLaplacian θ h f i| ≤
      2 * M * ((2 : ℝ) ^ (2 * θ) * Real.Gamma ((2 * θ + 1) / 2) /
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (2 - θ)) * h ^ (-2 * θ)) := by
  have hs := summable_huangObermanWeight_mul_diff_of_bdd hθ0 hθ1 hh.le hf i
  have hs_dom : Summable (fun j : ℤ ↦ (2 * M) * huangObermanWeight θ h j) :=
    (summable_huangObermanWeight hθ0 hθ1 h).mul_left (2 * M)
  rw [discreteFracLaplacian_def]
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  calc ∑' j : ℤ, ‖huangObermanWeight θ h j * (f i - f (i - j))‖
      ≤ ∑' j : ℤ, (2 * M) * huangObermanWeight θ h j := by
        refine hs.norm.tsum_le_tsum (fun j ↦ ?_) hs_dom
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (huangObermanWeight_nonneg hθ0 hθ1 hh.le j)]
        have hdiff : |f i - f (i - j)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hf i, hf (i - j)])
        nlinarith [huangObermanWeight_nonneg hθ0 hθ1 hh.le j]
    _ = 2 * M * ∑' j : ℤ, huangObermanWeight θ h j := tsum_mul_left
    _ = _ := by rw [tsum_huangObermanWeight hθ0 hθ1 hh]

/-- Symmetric second-difference `ℕ`-series representation of `discreteFracLaplacian` under
summability of the defining series. -/
theorem discreteFracLaplacian_eq_tsum_nat {θ h : ℝ} {f : ℤ → ℝ} {i : ℤ}
    (hs : Summable (fun j : ℤ ↦ huangObermanWeight θ h j * (f i - f (i - j)))) :
    discreteFracLaplacian θ h f i =
      ∑' j : ℕ, huangObermanWeight θ h (j + 1) *
        (2 * f i - f (i + (j + 1)) - f (i - (j + 1))) := by
  have hs_pos : Summable (fun j : ℕ ↦
      huangObermanWeight θ h ((j : ℤ) + 1) * (f i - f (i - ((j : ℤ) + 1)))) := by
    let F : ℕ → ℝ := fun n ↦ huangObermanWeight θ h (n : ℤ) * (f i - f (i - (n : ℤ)))
    have hF : Summable F := hs.comp_injective Nat.cast_injective
    have heq : (fun j : ℕ ↦ huangObermanWeight θ h ((j : ℤ) + 1) *
        (f i - f (i - ((j : ℤ) + 1)))) = fun j ↦ F (j + 1) := by
      ext j; simp [F]
    rwa [heq, summable_nat_add_iff 1]
  have hs_neg : Summable (fun j : ℕ ↦
      huangObermanWeight θ h (-((j : ℤ) + 1)) * (f i - f (i - -((j : ℤ) + 1)))) :=
    hs.comp_injective (fun a b hab ↦ by omega)
  rw [discreteFracLaplacian_def, tsum_of_add_one_of_neg_add_one hs_pos hs_neg]
  simp only [huangObermanWeight_zero, zero_mul, add_zero]
  rw [← hs_pos.tsum_add hs_neg]
  refine tsum_congr fun j ↦ ?_
  rw [huangObermanWeight_neg, sub_neg_eq_add]
  ring

end DiscreteOperator

/-! ### 2. Continuous 1D Pointwise Fractional Laplacian Bridge -/

section PointwiseBridge

private lemma second_diff_bound_near {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x M₂ : ℝ}
    (hM₂ : ∀ y ∈ Set.Icc (x - 1) (x + 1), |iteratedDeriv 2 f y| ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |2 * f x - f (x + t) - f (x - t)| ≤ M₂ * t ^ 2 := by
  have hf_on : ∀ z ∈ Set.Icc (x - 1) (x + 1),
      |f z - f x - deriv f x * (z - x)| ≤ M₂ / 2 * (z - x) ^ 2 := fun z hz ↦ by
    rcases eq_or_ne x z with rfl | hxz
    · simp
    · obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxz
        (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc x z))
      have htay : taylorWithinEval f 1 (Set.uIcc x z) x z = f x + deriv f x * (z - x) := by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
          iteratedDerivWithin_zero, smul_eq_mul, one_mul, Nat.factorial_one, pow_one,
          iteratedDerivWithin_one]
        have hd_within : derivWithin f (Set.uIcc x z) x = deriv f x :=
          ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
            |>.hasDerivWithinAt).derivWithin (uniqueDiffOn_uIcc hxz _ Set.left_mem_uIcc)
        rw [hd_within, mul_comm (z - x) (deriv f x)]
      rw [htay] at hrem
      have hx_mem : x ∈ Set.Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
      have hc_mem : c ∈ Set.Icc (x - 1) (x + 1) :=
        Set.uIcc_subset_Icc hx_mem hz
          (Set.Ioo_subset_Icc_self (by simpa [Set.uIcc, Set.uIoo] using hc))
      rw [show f z - f x - deriv f x * (z - x) = f z - (f x + deriv f x * (z - x)) by ring,
        hrem, show ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 by norm_num, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show |(z - x) ^ (1 + 1 : ℕ)| = (z - x) ^ 2 from abs_of_nonneg (sq_nonneg _)]
      calc |iteratedDeriv (1 + 1) f c| * (z - x) ^ 2 / 2
          ≤ M₂ * (z - x) ^ 2 / 2 := by gcongr; exact hM₂ c hc_mem
        _ = M₂ / 2 * (z - x) ^ 2 := by ring
  have h1 := hf_on (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := hf_on (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [show 2 * f x - f (x + t) - f (x - t) =
      -(f (x + t) - f x - deriv f x * (x + t - x)) -
        (f (x - t) - f x - deriv f x * (x - t - x)) by ring]
  have habs_sub := abs_sub (-(f (x + t) - f x - deriv f x * (x + t - x)))
    (f (x - t) - f x - deriv f x * (x - t - x))
  rw [abs_neg] at habs_sub
  exact habs_sub.trans (by linarith [h1, h2, show M₂ / 2 * (x + t - x) ^ 2 +
    M₂ / 2 * (x - t - x) ^ 2 = M₂ * t ^ 2 by ring])

private lemma second_diff_taylor4_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {x M₄ : ℝ}
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) (t : ℝ) :
    |2 * f x - f (x + t) - f (x - t) + iteratedDeriv 2 f x * t ^ 2| ≤ M₄ / 12 * t ^ 4 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [show 2 * f x - f x - f x = 0 by ring]
  have htay_err : ∀ s : ℝ, s ≠ 0 →
      |f (x + s) - (f x + deriv f x * s + iteratedDeriv 2 f x / 2 * s ^ 2 +
          iteratedDeriv 3 f x / 6 * s ^ 3)| ≤ M₄ / 24 * s ^ 4 := fun s hs0 ↦ by
    have hxs : x ≠ x + s := fun heq ↦ hs0 (by linarith)
    obtain ⟨c, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxs
      (hf.contDiffOn : ContDiffOn ℝ ((3 : ℕ) + 1) f (Set.uIcc x (x + s)))
    have hu : UniqueDiffOn ℝ (Set.uIcc x (x + s)) := uniqueDiffOn_uIcc hxs
    have hmem : x ∈ Set.uIcc x (x + s) := Set.left_mem_uIcc
    have htay : taylorWithinEval f 3 (Set.uIcc x (x + s)) x (x + s) =
        f x + deriv f x * s + iteratedDeriv 2 f x / 2 * s ^ 2 +
          iteratedDeriv 3 f x / 6 * s ^ 3 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have hcd : ∀ k : ℕ, k ≤ 3 → ContDiffAt ℝ k f x := fun k hk ↦
        (hf.of_le (by exact_mod_cast (by omega : k ≤ 4))).contDiffAt
      have heq1 : iteratedDerivWithin 1 f (Set.uIcc x (x + s)) x = deriv f x := by
        rw [iteratedDerivWithin_one]
        exact ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
          |>.hasDerivWithinAt).derivWithin (hu _ hmem)
      have heq2 : iteratedDerivWithin 2 f (Set.uIcc x (x + s)) x = iteratedDeriv 2 f x := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv hu (hcd 2 (by omega)) hmem]
      have heq3 : iteratedDerivWithin 3 f (Set.uIcc x (x + s)) x = iteratedDeriv 3 f x := by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
          iteratedFDerivWithin_eq_iteratedFDeriv hu (hcd 3 (by omega)) hmem]
      simp only [Nat.factorial, Nat.cast_succ, Nat.cast_zero, iteratedDerivWithin_zero, heq1,
        heq2, heq3, add_sub_cancel_left, pow_zero, mul_one, smul_eq_mul]
      ring
    rw [htay, add_sub_cancel_left] at hrem
    rw [hrem, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24), show |s ^ 4| = s ^ 4 from abs_of_nonneg
      (by positivity)]
    calc |iteratedDeriv 4 f c| * s ^ 4 / 24
        ≤ M₄ * s ^ 4 / 24 := by gcongr; exact hM₄ c
      _ = M₄ / 24 * s ^ 4 := by ring
  have hp := htay_err t ht0
  have hm := htay_err (-t) (neg_ne_zero.mpr ht0)
  rw [← sub_eq_add_neg] at hm
  rw [show 2 * f x - f (x + t) - f (x - t) + iteratedDeriv 2 f x * t ^ 2 =
      -(f (x + t) - (f x + deriv f x * t + iteratedDeriv 2 f x / 2 * t ^ 2 +
          iteratedDeriv 3 f x / 6 * t ^ 3)) -
        (f (x - t) - (f x + deriv f x * (-t) + iteratedDeriv 2 f x / 2 * (-t) ^ 2 +
          iteratedDeriv 3 f x / 6 * (-t) ^ 3)) by ring]
  have habs_sub := abs_sub
    (-(f (x + t) - (f x + deriv f x * t + iteratedDeriv 2 f x / 2 * t ^ 2 +
        iteratedDeriv 3 f x / 6 * t ^ 3)))
    (f (x - t) - (f x + deriv f x * (-t) + iteratedDeriv 2 f x / 2 * (-t) ^ 2 +
        iteratedDeriv 3 f x / 6 * (-t) ^ 3))
  rw [abs_neg] at habs_sub
  calc _ ≤ M₄ / 24 * t ^ 4 + M₄ / 24 * (-t) ^ 4 := habs_sub.trans (add_le_add hp hm)
    _ = M₄ / 12 * t ^ 4 := by ring

/-- Integrability of the symmetric second-difference kernel for `fracLaplacianPointwise` on `ℝ`
whenever `0 < θ < 1`, `f ∈ C^2(ℝ)`, and `f` is bounded. -/
theorem integrable_fracLaplacianPointwise_kernel_of_bdd {θ M₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : ∀ y : ℝ, |f y| ≤ M₀) (x : ℝ) :
    Integrable (fun t : ℝ ↦ (f (x + t) + f (x - t) - 2 * f x) / |t| ^ (1 + 2 * θ)) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hbdd 0)
  have hcont_d2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_d2.continuousOn (s := Set.Icc (x - 1) (x + 1)))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ x ⟨by linarith, by linarith⟩)
  have hnear : IntegrableOn (fun t : ℝ ↦ M₂ * |t| ^ (1 - 2 * θ))
      (Metric.ball (0 : ℝ) 1) volume := by
    have hball : IntegrableOn (fun t : ℝ ↦ ‖t‖ ^ (-(2 * θ - 1))) (Metric.ball (0 : ℝ) 1) volume :=
      integrableOn_ball_of_norm_le_rpow (E := ℝ)
        (by simp [Module.finrank_self]) (C := 1) (α := 2 * θ - 1)
        (by simp [Module.finrank_self]; linarith)
        (.of_forall fun t ↦ by rw [one_mul, Real.norm_of_nonneg (by positivity)])
        (measurable_norm.pow_const _).aestronglyMeasurable
    have hmul : IntegrableOn (fun t : ℝ ↦ M₂ * ‖t‖ ^ (-(2 * θ - 1)))
        (Metric.ball (0 : ℝ) 1) volume := hball.const_mul M₂
    simpa only [Real.norm_eq_abs, neg_sub] using hmul
  have hfar : IntegrableOn (fun t : ℝ ↦ (4 * M₀) * |t| ^ (-(1 + 2 * θ)))
      (Metric.ball (0 : ℝ) 1)ᶜ volume := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ 2 ^ (1 + 2 * θ) * (1 + |t|) ^ (-(1 + 2 * θ)))
        (Metric.ball (0 : ℝ) 1)ᶜ volume :=
      ((integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 1 + 2 * θ)
        (by simp [Module.finrank_self]; linarith)).const_mul _).integrableOn
    have hsub : IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 + 2 * θ)))
        (Metric.ball (0 : ℝ) 1)ᶜ volume := by
      refine hcomp.mono' (continuous_abs.measurable.pow_const _).aestronglyMeasurable.restrict
        ((ae_restrict_iff' Metric.isOpen_ball.isClosed_compl.measurableSet).mpr
          (.of_forall fun t ht ↦ ?_))
      have hge1 : 1 ≤ |t| := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have h1 : (2 * |t|) ^ (-(1 + 2 * θ)) ≤ (1 + |t|) ^ (-(1 + 2 * θ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.mul_rpow zero_le_two (abs_nonneg t), Real.rpow_neg zero_le_two] at h1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      calc |t| ^ (-(1 + 2 * θ))
          = 2 ^ (1 + 2 * θ) * ((2 ^ (1 + 2 * θ))⁻¹ * |t| ^ (-(1 + 2 * θ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 2 ^ (1 + 2 * θ) * (1 + |t|) ^ (-(1 + 2 * θ)) := mul_le_mul_of_nonneg_left h1
            (by positivity)
    exact hsub.const_mul (4 * M₀)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (f (x + t) + f (x - t) - 2 * f x) / |t| ^ (1 + 2 * θ)) volume := by
    have hc : Continuous (fun t : ℝ ↦ f (x + t) + f (x - t) - 2 * f x) :=
      ((hf.continuous.comp (continuous_const.add continuous_id)).add
        (hf.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
    exact (hc.measurable.div (continuous_abs.measurable.pow_const _)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine hnear.mono' hmeas.restrict ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
      (.of_forall fun t ht ↦ ?_))
    have ht1 : |t| ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using ht : |t| < 1).le
    have hbd := second_diff_bound_near hf (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₂ y hy)
      (abs_le.mp ht1)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [add_zero, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + 2 * θ ≠ 0),
        div_zero]
      exact mul_nonneg hM₂_nn (Real.rpow_nonneg (le_refl 0) (1 - 2 * θ))
    · have hnum : |f (x + t) + f (x - t) - 2 * f x| ≤ M₂ * t ^ 2 := by
        simpa only [show f (x + t) + f (x - t) - 2 * f x =
          -(2 * f x - f (x + t) - f (x - t)) by ring, abs_neg] using hbd
      calc |f (x + t) + f (x - t) - 2 * f x| / |t| ^ (1 + 2 * θ)
          ≤ (M₂ * |t| ^ 2) / |t| ^ (1 + 2 * θ) := by
            rw [sq_abs]; exact div_le_div_of_nonneg_right hnum (by positivity)
        _ = M₂ * |t| ^ (1 - 2 * θ) := by
            rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub (abs_pos.mpr ht0),
              show (2 : ℝ) - (1 + 2 * θ) = 1 - 2 * θ by ring]
  · refine hfar.mono' hmeas.restrict
      ((ae_restrict_iff' Metric.isOpen_ball.isClosed_compl.measurableSet).mpr
        (.of_forall fun t _ ↦ ?_))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
      div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg t)]
    have hnum : |f (x + t) + f (x - t) - 2 * f x| ≤ 4 * M₀ := by
      have h2fx : |2 * f x| = 2 * |f x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |f (x + t) + f (x - t) - 2 * f x|
          ≤ |f (x + t) + f (x - t)| + |2 * f x| := abs_sub _ _
        _ ≤ |f (x + t)| + |f (x - t)| + 2 * |f x| := by
            linarith [abs_add_le (f (x + t)) (f (x - t)), h2fx]
        _ ≤ 4 * M₀ := by linarith [hbdd (x + t), hbdd (x - t), hbdd x]
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (abs_nonneg t) _)

/-- Exact folded `(0, ∞)` integral representation of
`TauCeti.RealFracSobolev.fracLaplacianPointwise` on `ℝ` for bounded `C^2` functions. -/
theorem fracLaplacianPointwise_eq_integral_Ioi {θ M₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : ∀ y : ℝ, |f y| ≤ M₀) (x : ℝ) :
    TauCeti.RealFracSobolev.fracLaplacianPointwise θ f x =
      huangObermanConst θ *
        ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) * t ^ (-1 - 2 * θ) := by
  have hint := integrable_fracLaplacianPointwise_kernel_of_bdd hθ0 hθ1 hf hbdd x
  have hint_neg :
      Integrable (fun t : ℝ ↦ (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) := by
    refine hint.neg.congr (.of_forall fun t ↦ ?_)
    simp only [Pi.neg_apply]; ring
  have heven : ∀ t : ℝ, (2 * f x - f (x + (-t)) - f (x - (-t))) / |(-t)| ^ (1 + 2 * θ) =
      (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ) := fun t ↦ by
    rw [abs_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring
  have hfold :
      (∫ t : ℝ, (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) =
        2 * ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / t ^ (1 + 2 * θ) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext t; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (subset_univ _), measure_empty], ?_⟩
      refine measure_mono_null (t := ({0} : Set ℝ)) (fun t ht ↦ ?_) (by simp)
      simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
        mem_singleton_iff] at ht ⊢
      exact le_antisymm ht.2 ht.1
    have hneg_int :
        (∫ t in Set.Iio (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) =
          ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun t : ℝ ↦ (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) (Set.Ioi 0)
      rw [hpre] at hmp
      rw [← hmp]
      exact setIntegral_congr_fun measurableSet_Iio fun t _ ↦ (heven t).symm
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.le h2
    calc ∫ t : ℝ, (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)
        = ∫ t in (Set.univ : Set ℝ),
            (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ) := setIntegral_univ.symm
      _ = ∫ t in Set.Iio (0 : ℝ) ∪ Set.Ioi 0,
            (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ) :=
            (setIntegral_congr_set hae).symm
      _ = (∫ t in Set.Iio (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) +
            (∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) :=
            setIntegral_union hdisj measurableSet_Ioi hint_neg.integrableOn hint_neg.integrableOn
      _ = 2 * ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ) := by
            rw [hneg_int]; ring
      _ = 2 * ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / t ^ (1 + 2 * θ) := by
            congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
              rw [abs_of_pos ht]
  rw [TauCeti.RealFracSobolev.fracLaplacianPointwise_def, Module.finrank_self,
    ← huangObermanConst_def]
  have hneg_int :
      (∫ t : ℝ, (f (x + t) + f (x - t) - 2 * f x) / ‖t‖ ^ (((1 : ℕ) : ℝ) + 2 * θ)) =
        -(∫ t : ℝ, (2 * f x - f (x + t) - f (x - t)) / |t| ^ (1 + 2 * θ)) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [Nat.cast_one, Real.norm_eq_abs]; ring
  rw [hneg_int, hfold, show (1 + 2 * θ : ℝ) = -(-1 - 2 * θ) by ring]
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) / t ^ (-(-1 - 2 * θ))) =
        ∫ t in Set.Ioi (0 : ℝ), (2 * f x - f (x + t) - f (x - t)) * t ^ (-1 - 2 * θ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [div_eq_mul_inv, Real.rpow_neg ht.le, inv_inv]
  rw [hcongr]; ring

end PointwiseBridge

/-! ### 3. Piecewise Quadratic Quadrature and O(h^{3 - 2θ}) Consistency -/

section ConsistencyError

private def lagrangeQuad (g : ℝ → ℝ) (a h t : ℝ) : ℝ :=
  g (a - h) * ((t - a) * (t - (a + h)) / (2 * h ^ 2)) +
    g a * ((h ^ 2 - (t - a) ^ 2) / h ^ 2) +
    g (a + h) * ((t - a) * (t - (a - h)) / (2 * h ^ 2))

private lemma lagrangeQuad_sub_left {g : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0) :
    lagrangeQuad g a h (a - h) = g (a - h) := by
  dsimp only [lagrangeQuad]; field_simp [hh]; ring

private lemma lagrangeQuad_center {g : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0) :
    lagrangeQuad g a h a = g a := by
  dsimp only [lagrangeQuad]; field_simp [hh]; ring

private lemma lagrangeQuad_add_right {g : ℝ → ℝ} {a h : ℝ} (hh : h ≠ 0) :
    lagrangeQuad g a h (a + h) = g (a + h) := by
  dsimp only [lagrangeQuad]; field_simp [hh]; ring

private lemma lagrangeQuad_error_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {a h K₃ : ℝ} (hh : 0 < h)
    (hK₃ : ∀ s ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 3 g s| ≤ K₃)
    {t : ℝ} (ht : t ∈ Set.Icc (a - h) (a + h)) :
    |lagrangeQuad g a h t - g t| ≤ K₃ / 6 * h ^ 3 := by
  have hK₃_nn : 0 ≤ K₃ := (abs_nonneg _).trans (hK₃ a ⟨by linarith, by linarith⟩)
  by_cases hleft : t = a - h
  · subst hleft; rw [lagrangeQuad_sub_left hh.ne', sub_self, abs_zero]; positivity
  by_cases hmid : t = a
  · subst hmid; rw [lagrangeQuad_center hh.ne', sub_self, abs_zero]; positivity
  by_cases hright : t = a + h
  · subst hright; rw [lagrangeQuad_add_right hh.ne', sub_self, abs_zero]; positivity
  have ht_oo : a - h < t ∧ t < a + h :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hleft), lt_of_le_of_ne ht.2 hright⟩
  let w : ℝ → ℝ := fun s ↦ (s - a) ^ 3 - h ^ 2 * (s - a)
  have hw_eq : ∀ s : ℝ, w s = (s - (a - h)) * (s - a) * (s - (a + h)) := fun s ↦ by
    dsimp [w]; ring
  let Φ : ℝ → ℝ := fun s ↦ (g s - lagrangeQuad g a h s) * w t - (g t - lagrangeQuad g a h t) * w s
  let c₁ : ℝ := (g (a + h) - g (a - h)) / (2 * h)
  let c₂ : ℝ := (g (a + h) - 2 * g a + g (a - h)) / (2 * h ^ 2)
  have hlag_eq : ∀ s : ℝ, lagrangeQuad g a h s = g a + c₁ * (s - a) + c₂ * (s - a) ^ 2 := fun s ↦ by
    dsimp only [lagrangeQuad, c₁, c₂]; field_simp [hh.ne']; ring
  let Φ' : ℝ → ℝ := fun s ↦
    (deriv g s - (c₁ + 2 * c₂ * (s - a))) * w t -
      (g t - lagrangeQuad g a h t) * (3 * (s - a) ^ 2 - h ^ 2)
  let Φ'' : ℝ → ℝ := fun s ↦
    (iteratedDeriv 2 g s - 2 * c₂) * w t - (g t - lagrangeQuad g a h t) * (6 * (s - a))
  let Φ''' : ℝ → ℝ := fun s ↦ iteratedDeriv 3 g s * w t - (g t - lagrangeQuad g a h t) * 6
  have hd_g0 : ∀ s : ℝ, HasDerivAt g (deriv g s) s := fun s ↦
    (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd_g1 : ∀ s : ℝ, HasDerivAt (deriv g) (iteratedDeriv 2 g s) s := fun s ↦ by
    have hdiff1 : Differentiable ℝ (deriv g) := by
      rw [← iteratedDeriv_one]
      have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
      exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg2).2.differentiable
        (by norm_num)
    have heq : iteratedDeriv 2 g s = deriv (deriv g) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    exact hdiff1.differentiableAt.hasDerivAt
  have hd_g2 : ∀ s : ℝ, HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g s) s := fun s ↦ by
    have hdiff2 : Differentiable ℝ (iteratedDeriv 2 g) :=
      ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg).2.differentiable (by norm_num))
    have heq : iteratedDeriv 3 g s = deriv (iteratedDeriv 2 g) s := by rw [iteratedDeriv_succ]
    rw [heq]
    exact hdiff2.differentiableAt.hasDerivAt
  have hΦ : ∀ s : ℝ, HasDerivAt Φ (Φ' s) s := fun s ↦ by
    have hlag_fn : lagrangeQuad g a h = fun y : ℝ ↦ g a + c₁ * (y - a) + c₂ * (y - a) ^ 2 :=
      funext hlag_eq
    have hsub := (hasDerivAt_id s).sub_const a
    have dlag : HasDerivAt (lagrangeQuad g a h) (c₁ + 2 * c₂ * (s - a)) s := by
      rw [hlag_fn]
      exact (((hasDerivAt_const s (g a)).fun_add (hsub.const_mul c₁)).fun_add
        ((hsub.fun_pow 2).const_mul c₂)).congr_deriv (by norm_num; ring)
    have dw : HasDerivAt w (3 * (s - a) ^ 2 - h ^ 2) s := by
      dsimp only [w]
      exact ((hsub.fun_pow 3).fun_sub (hsub.const_mul (h ^ 2))).congr_deriv (by norm_num)
    exact (((hd_g0 s).fun_sub dlag).mul_const (w t)).fun_sub (dw.const_mul _)
  have hΦ' : ∀ s : ℝ, HasDerivAt Φ' (Φ'' s) s := fun s ↦ by
    have hsub := (hasDerivAt_id s).sub_const a
    have dlin : HasDerivAt (fun y : ℝ ↦ c₁ + 2 * c₂ * (y - a)) (2 * c₂) s := by
      simpa using (hasDerivAt_const s c₁).fun_add (hsub.const_mul (2 * c₂))
    have dpoly : HasDerivAt (fun y : ℝ ↦ 3 * (y - a) ^ 2 - h ^ 2) (6 * (s - a)) s :=
      (((hsub.fun_pow 2).const_mul 3).sub_const (h ^ 2)).congr_deriv (by norm_num; ring)
    exact (((hd_g1 s).fun_sub dlin).mul_const (w t)).fun_sub (dpoly.const_mul _)
  have hΦ'' : ∀ s : ℝ, HasDerivAt Φ'' (Φ''' s) s := fun s ↦ by
    have dpoly : HasDerivAt (fun y : ℝ ↦ 6 * (y - a)) 6 s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul 6
    exact (((hd_g2 s).sub_const (2 * c₂)).mul_const (w t)).fun_sub (dpoly.const_mul _)
  have hΦ_zeros : Φ (a - h) = 0 ∧ Φ a = 0 ∧ Φ (a + h) = 0 ∧ Φ t = 0 :=
    ⟨by simp [Φ, lagrangeQuad_sub_left hh.ne', hw_eq],
     by simp [Φ, lagrangeQuad_center hh.ne', hw_eq],
     by simp [Φ, lagrangeQuad_add_right hh.ne', hw_eq], by simp [Φ]⟩
  have hrolle_Φ : ∀ {p q : ℝ}, p < q → Φ p = 0 → Φ q = 0 →
      ∃ r ∈ Set.Ioo p q, Φ' r = 0 := fun {p q} hpq hp hq ↦
    exists_hasDerivAt_eq_zero hpq (fun y _ ↦ (hΦ y).continuousAt.continuousWithinAt)
      (hp.trans hq.symm) (fun y _ ↦ hΦ y)
  have hΦ'_zeros : ∃ c₁ c₂ c₃ : ℝ, a - h < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < a + h ∧
      Φ' c₁ = 0 ∧ Φ' c₂ = 0 ∧ Φ' c₃ = 0 := by
    rcases lt_or_gt_of_ne hmid with hta | hat
    · obtain ⟨u₁, hu₁, hΦu₁⟩ := hrolle_Φ ht_oo.1 hΦ_zeros.1 hΦ_zeros.2.2.2
      obtain ⟨u₂, hu₂, hΦu₂⟩ := hrolle_Φ hta hΦ_zeros.2.2.2 hΦ_zeros.2.1
      obtain ⟨u₃, hu₃, hΦu₃⟩ := hrolle_Φ (by linarith : a < a + h) hΦ_zeros.2.1 hΦ_zeros.2.2.1
      exact ⟨u₁, u₂, u₃, hu₁.1, hu₁.2.trans hu₂.1, hu₂.2.trans hu₃.1, hu₃.2, hΦu₁, hΦu₂, hΦu₃⟩
    · obtain ⟨u₁, hu₁, hΦu₁⟩ := hrolle_Φ (by linarith : a - h < a) hΦ_zeros.1 hΦ_zeros.2.1
      obtain ⟨u₂, hu₂, hΦu₂⟩ := hrolle_Φ hat hΦ_zeros.2.1 hΦ_zeros.2.2.2
      obtain ⟨u₃, hu₃, hΦu₃⟩ := hrolle_Φ ht_oo.2 hΦ_zeros.2.2.2 hΦ_zeros.2.2.1
      exact ⟨u₁, u₂, u₃, hu₁.1, hu₁.2.trans hu₂.1, hu₂.2.trans hu₃.1, hu₃.2, hΦu₁, hΦu₂, hΦu₃⟩
  obtain ⟨u₁, u₂, u₃, hu₁_lo, hu₁₂, hu₂₃, hu₃_hi, hΦu₁, hΦu₂, hΦu₃⟩ := hΦ'_zeros
  obtain ⟨d₁, hd₁, hΦd₁⟩ := exists_hasDerivAt_eq_zero hu₁₂
    (fun y _ ↦ (hΦ' y).continuousAt.continuousWithinAt) (hΦu₁.trans hΦu₂.symm)
    (fun y _ ↦ hΦ' y)
  obtain ⟨d₂, hd₂, hΦd₂⟩ := exists_hasDerivAt_eq_zero hu₂₃
    (fun y _ ↦ (hΦ' y).continuousAt.continuousWithinAt) (hΦu₂.trans hΦu₃.symm)
    (fun y _ ↦ hΦ' y)
  obtain ⟨ξ, hξ, hΦξ⟩ := exists_hasDerivAt_eq_zero (hd₁.2.trans hd₂.1)
    (fun y _ ↦ (hΦ'' y).continuousAt.continuousWithinAt) (hΦd₁.trans hΦd₂.symm)
    (fun y _ ↦ hΦ'' y)
  have hξ_mem : ξ ∈ Set.Icc (a - h) (a + h) :=
    ⟨by linarith [hu₁_lo, hd₁.1, hξ.1], by linarith [hu₃_hi, hd₂.2, hξ.2]⟩
  have hrem : lagrangeQuad g a h t - g t = -(iteratedDeriv 3 g ξ * w t / 6) := by
    dsimp only [Φ'''] at hΦξ; linarith
  have hw_bd : |w t| ≤ h ^ 3 := by
    have hta : |t - a| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff_nn : 0 ≤ h ^ 2 - (t - a) ^ 2 :=
      sub_nonneg.mpr (by nlinarith [sq_abs (t - a), sq_nonneg h])
    have habs_w : |(t - a) ^ 2 - h ^ 2| = h ^ 2 - (t - a) ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    calc |w t| = |t - a| * |(t - a) ^ 2 - h ^ 2| := by
          rw [show w t = (t - a) * ((t - a) ^ 2 - h ^ 2) by dsimp [w]; ring, abs_mul]
      _ = |t - a| * (h ^ 2 - (t - a) ^ 2) := by rw [habs_w]
      _ ≤ |t - a| * h ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (t - a)] :
            h ^ 2 - (t - a) ^ 2 ≤ h ^ 2) (abs_nonneg _)
      _ ≤ h * h ^ 2 := mul_le_mul_of_nonneg_right hta (sq_nonneg h)
      _ = h ^ 3 := by ring
  rw [hrem, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc |iteratedDeriv 3 g ξ| * |w t| / 6
      ≤ K₃ * h ^ 3 / 6 := div_le_div_of_nonneg_right
          (mul_le_mul (hK₃ ξ hξ_mem) hw_bd (abs_nonneg _) hK₃_nn) (by norm_num)
    _ = K₃ / 6 * h ^ 3 := by ring

private lemma continuousOn_lagrangeQuad_rpow (g : ℝ → ℝ) {a h p c d : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ ↦ lagrangeQuad g a h t * t ^ p) (Set.Icc c d) := by
  have hlag : Continuous (lagrangeQuad g a h) := by unfold lagrangeQuad; fun_prop
  exact hlag.continuousOn.fun_mul (continuousOn_id.rpow_const fun t ht ↦
    Or.inl (by change t ≠ 0; linarith [ht.1]))

private lemma integral_lagrangeQuad_panel {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    (g : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    huangObermanConst θ *
        (∫ t in ((2 * (m : ℝ) - 1) * h)..((2 * (m : ℝ) + 1) * h),
          lagrangeQuad g (2 * (m : ℝ) * h) h t * t ^ (-1 - 2 * θ)) =
      huangObermanWeight θ h (2 * m) * g (2 * (m : ℝ) * h) +
        huangObermanConst θ * h ^ (-2 * θ) *
          (g ((2 * (m : ℝ) - 1) * h) * (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (m : ℝ) - 1 + v) ^ (-1 - 2 * θ))) +
        huangObermanConst θ * h ^ (-2 * θ) *
          (g ((2 * (m : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (m : ℝ) + 1 - v) ^ (-1 - 2 * θ))) := by
  set a : ℝ := 2 * (m : ℝ) * h
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hch :
      ∫ t in ((2 * (m : ℝ) - 1) * h)..((2 * (m : ℝ) + 1) * h),
          lagrangeQuad g a h t * t ^ (-1 - 2 * θ) =
        h * ∫ u in (-1 : ℝ)..1,
          lagrangeQuad g a h (a + h * u) * (a + h * u) ^ (-1 - 2 * θ) := by
    have hmul := intervalIntegral.mul_integral_comp_add_mul
      (f := fun t : ℝ ↦ lagrangeQuad g a h t * t ^ (-1 - 2 * θ)) (a := -1) (b := 1) h a
    rw [show a + h * (-1) = (2 * (m : ℝ) - 1) * h by dsimp [a]; ring,
      show a + h * 1 = (2 * (m : ℝ) + 1) * h by dsimp [a]; ring] at hmul
    exact hmul.symm
  have hint_fn : ∀ φ : ℝ → ℝ, Continuous φ →
      IntervalIntegrable (fun u : ℝ ↦ φ u * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ))
        MeasureTheory.volume (-1) 1 := fun φ hφ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (hφ.continuousOn.fun_mul (ContinuousOn.rpow_const
      (by fun_prop : ContinuousOn (fun u : ℝ ↦ 2 * (m : ℝ) + u) (Set.Icc (-1) 1))
      fun u hu ↦ Or.inl (by linarith [hu.1, hm_ge1]))).integrableOn_Icc
  have hint1 := (hint_fn (fun u ↦ u * (u - 1) / 2) (by fun_prop)).const_mul
    (g ((2 * (m : ℝ) - 1) * h))
  have hint2 := (hint_fn (fun u ↦ 1 - u ^ 2) (by fun_prop)).const_mul
    (g (2 * (m : ℝ) * h))
  have hint3 := (hint_fn (fun u ↦ u * (u + 1) / 2) (by fun_prop)).const_mul
    (g ((2 * (m : ℝ) + 1) * h))
  have hrew : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      h * (lagrangeQuad g a h (a + h * u) * (a + h * u) ^ (-1 - 2 * θ)) =
        h ^ (-2 * θ) *
          (g ((2 * (m : ℝ) - 1) * h) * ((u * (u - 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
            g (2 * (m : ℝ) * h) * ((1 - u ^ 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
            g ((2 * (m : ℝ) + 1) * h) * ((u * (u + 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ))) :=
    fun u hu ↦ by
      have hpos_m : 0 < 2 * (m : ℝ) + u := by linarith [hu.1, hm_ge1]
      have hpow : (a + h * u) ^ (-1 - 2 * θ) =
          h ^ (-1 - 2 * θ) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ) := by
        rw [show a + h * u = h * (2 * (m : ℝ) + u) by dsimp [a]; ring,
          Real.mul_rpow hh.le hpos_m.le]
      have hpow_h : h * h ^ (-1 - 2 * θ) = h ^ (-2 * θ) := by
        nth_rw 1 [← Real.rpow_one h]
        rw [← Real.rpow_add hh]
        congr 1; ring
      have hlag : lagrangeQuad g a h (a + h * u) =
          g ((2 * (m : ℝ) - 1) * h) * (u * (u - 1) / 2) +
            g (2 * (m : ℝ) * h) * (1 - u ^ 2) +
            g ((2 * (m : ℝ) + 1) * h) * (u * (u + 1) / 2) := by
        dsimp only [lagrangeQuad, a]
        have h1 : (2 * (m : ℝ) * h - h) = (2 * (m : ℝ) - 1) * h := by ring
        have h2 : (2 * (m : ℝ) * h + h) = (2 * (m : ℝ) + 1) * h := by ring
        rw [h1, h2]
        field_simp [hh.ne']; ring
      rw [hlag, hpow]
      have hid : h * ((g ((2 * (m : ℝ) - 1) * h) * (u * (u - 1) / 2) +
              g (2 * (m : ℝ) * h) * (1 - u ^ 2) +
              g ((2 * (m : ℝ) + 1) * h) * (u * (u + 1) / 2)) *
            (h ^ (-1 - 2 * θ) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ))) =
          (h * h ^ (-1 - 2 * θ)) *
            (g ((2 * (m : ℝ) - 1) * h) * ((u * (u - 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
              g (2 * (m : ℝ) * h) * ((1 - u ^ 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
              g ((2 * (m : ℝ) + 1) * h) *
                ((u * (u + 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ))) := by
        ring
      rw [hid, hpow_h]
  have hsplit :
      h * ∫ u in (-1 : ℝ)..1, lagrangeQuad g a h (a + h * u) * (a + h * u) ^ (-1 - 2 * θ) =
        h ^ (-2 * θ) * (
          g ((2 * (m : ℝ) - 1) * h) * (∫ u in (-1 : ℝ)..1,
            (u * (u - 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
          g (2 * (m : ℝ) * h) * (∫ u in (-1 : ℝ)..1,
            (1 - u ^ 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) +
          g ((2 * (m : ℝ) + 1) * h) * (∫ u in (-1 : ℝ)..1,
            (u * (u + 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ))) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
      (fun u hu ↦ hrew u (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hu)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hleft :
      ∫ u in (-1 : ℝ)..1, (u * (u - 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ) =
        ∫ v in (0 : ℝ)..2,
          (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (m : ℝ) - 1 + v) ^ (-1 - 2 * θ) := by
    have hcomp := intervalIntegral.integral_comp_add_left (a := 0) (b := 2)
      (fun u : ℝ ↦ (u * (u - 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) (-1)
    rw [show (-1 : ℝ) + 0 = -1 by norm_num, show (-1 : ℝ) + 2 = 1 by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [show ((-1 + v) * (-1 + v - 1) / 2 : ℝ) = 1 - 3 / 2 * v + 1 / 2 * v ^ 2 by ring,
      show (2 * (m : ℝ) + (-1 + v) : ℝ) = 2 * (m : ℝ) - 1 + v by ring]
  have hright :
      ∫ u in (-1 : ℝ)..1, (u * (u + 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ) =
        ∫ v in (0 : ℝ)..2,
          (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (m : ℝ) + 1 - v) ^ (-1 - 2 * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2)
      (fun u : ℝ ↦ (u * (u + 1) / 2) * (2 * (m : ℝ) + u) ^ (-1 - 2 * θ)) 1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [show ((1 - v) * (1 - v + 1) / 2 : ℝ) = 1 - 3 / 2 * v + 1 / 2 * v ^ 2 by ring,
      show (2 * (m : ℝ) + (1 - v) : ℝ) = 2 * (m : ℝ) + 1 - v by ring]
  rw [hch, hsplit, hleft, hright, huangObermanWeight_def, huangObermanUnitWeight_even_eq_integral
    hθ0 hθ1 hm]
  ring

private lemma integral_near_panel {θ h : ℝ} (hθ1 : θ < 1) (hh : 0 < h)
    (g : ℝ → ℝ) :
    huangObermanConst θ * ∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ) =
      huangObermanConst θ * h ^ (-2 * θ) * g h * (1 / (2 - 2 * θ)) := by
  rw [intervalIntegral.integral_of_le hh.le]
  have hcongr :
      ∫ t in Set.Ioc (0 : ℝ) h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ) =
        ∫ t in Set.Ioc (0 : ℝ) h, (g h / h ^ 2) * t ^ (1 - 2 * θ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    rw [div_pow, show g h * (t ^ 2 / h ^ 2) * t ^ (-1 - 2 * θ) =
        (g h / h ^ 2) * (t ^ 2 * t ^ (-1 - 2 * θ)) by ring, ← Real.rpow_two t,
      ← Real.rpow_add ht_pos, show (2 : ℝ) + (-1 - 2 * θ) = 1 - 2 * θ by ring]
  rw [hcongr, ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * θ)),
    Real.zero_rpow (by linarith : (1 - 2 * θ) + 1 ≠ 0), sub_zero,
    show (1 - 2 * θ) + 1 = 2 - 2 * θ by ring]
  have hpow : h ^ (2 - 2 * θ) / h ^ 2 = h ^ (-2 * θ) := by
    rw [← Real.rpow_two h, ← Real.rpow_sub hh, show (2 - 2 * θ) - 2 = -2 * θ by ring]
  calc huangObermanConst θ * ((g h / h ^ 2) * (h ^ (2 - 2 * θ) / (2 - 2 * θ)))
      = huangObermanConst θ * (h ^ (2 - 2 * θ) / h ^ 2) * g h * (1 / (2 - 2 * θ)) := by ring
    _ = huangObermanConst θ * h ^ (-2 * θ) * g h * (1 / (2 - 2 * θ)) := by rw [hpow]

private lemma quad_partial_sum_identity {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    (g : ℝ → ℝ) (K : ℕ) :
    huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) +
      ∑ m ∈ Finset.range K, huangObermanConst θ *
        (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
          lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) =
      ∑ j ∈ Finset.range (2 * K + 1),
          huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h) -
        huangObermanConst θ * h ^ (-2 * θ) *
          (g ((2 * (K : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ))) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, Nat.cast_one, one_mul]
    rw [integral_near_panel hθ1 hh g, huangObermanWeight_def,
      huangObermanUnitWeight_one_eq_integral hθ0 hθ1]
    ring
  | succ K ih =>
    have hsum_succ :
        huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) +
          ∑ m ∈ Finset.range (K + 1), huangObermanConst θ *
            (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
              lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) =
          (huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) +
            ∑ m ∈ Finset.range K, huangObermanConst θ *
              (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
                lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ))) +
            huangObermanConst θ *
              (∫ t in ((2 * ((K + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((K + 1 : ℕ) : ℝ) + 1) * h),
                lagrangeQuad g (2 * ((K + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) := by
      rw [Finset.sum_range_succ, add_assoc]
    rw [hsum_succ, ih]
    conv_rhs =>
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hpan := integral_lagrangeQuad_panel hθ0 hθ1 hh g (m := K + 1) (by omega)
    have hm1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hidx1 : huangObermanWeight θ h (((2 * K + 1 : ℕ) : ℤ) + 1) =
        huangObermanWeight θ h (2 * ((K + 1 : ℕ) : ℤ)) := congrArg _ (by omega)
    have hidx2 : huangObermanWeight θ h (((2 * K + 1 + 1 : ℕ) : ℤ) + 1) =
        huangObermanWeight θ h (2 * (K + 1 : ℕ) + 1) := congrArg _ (by omega)
    have hg1 : g (((2 * K + 1 + 1 : ℕ) : ℝ) * h) = g (2 * ((K + 1 : ℕ) : ℝ) * h) := by
      congr 1; push_cast; ring
    have hg2 : g (((2 * K + 1 + 1 + 1 : ℕ) : ℝ) * h) = g ((2 * (K + 1 : ℝ) + 1) * h) := by
      congr 1; push_cast; ring
    have hodd_w : huangObermanWeight θ h (2 * (K + 1 : ℕ) + 1) =
        huangObermanConst θ * h ^ (-2 * θ) * (∫ v in (0 : ℝ)..2,
          (1 - 3 / 2 * v + 1 / 2 * v ^ 2) *
            ((2 * ((K + 1 : ℕ) : ℝ) + 1 + v) ^ (-1 - 2 * θ) +
              (2 * ((K + 1 : ℕ) : ℝ) + 1 - v) ^ (-1 - 2 * θ))) := by
      rw [huangObermanWeight_def, huangObermanUnitWeight_odd_eq_integral hθ0 hθ1 (m := K + 1)
        (by omega)]
      ring
    have hsplit_odd :
        ∫ v in (0 : ℝ)..2, (1 - 3 / 2 * v + 1 / 2 * v ^ 2) *
            ((2 * ((K + 1 : ℕ) : ℝ) + 1 + v) ^ (-1 - 2 * θ) +
              (2 * ((K + 1 : ℕ) : ℝ) + 1 - v) ^ (-1 - 2 * θ)) =
          (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * ((K + 1 : ℕ) : ℝ) + 1 + v) ^ (-1 - 2 * θ)) +
          (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * ((K + 1 : ℕ) : ℝ) + 1 - v) ^ (-1 - 2 * θ)) := by
      have hpos1 : ∀ v ∈ Set.Icc (0 : ℝ) 2, 0 < 2 * ((K + 1 : ℕ) : ℝ) + 1 + v := fun v hv ↦ by
        linarith [hv.1, show (0 : ℝ) ≤ (K + 1 : ℕ) by positivity]
      have hpos2 : ∀ v ∈ Set.Icc (0 : ℝ) 2, 0 < 2 * ((K + 1 : ℕ) : ℝ) + 1 - v := fun v hv ↦ by
        have : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        linarith [hv.2]
      have hi1 : IntervalIntegrable (fun v : ℝ ↦
          (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * ((K + 1 : ℕ) : ℝ) + 1 + v) ^ (-1 - 2 * θ))
          MeasureTheory.volume 0 2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
        exact ((by fun_prop :
          ContinuousOn (fun v : ℝ ↦ 1 - 3 / 2 * v + 1 / 2 * v ^ 2) (Set.Icc 0 2)).fun_mul
          (ContinuousOn.rpow_const
            (by fun_prop : ContinuousOn (fun v : ℝ ↦ 2 * ((K + 1 : ℕ) : ℝ) + 1 + v) (Set.Icc 0 2))
            fun v hv ↦ Or.inl (hpos1 v hv).ne')).integrableOn_Icc
      have hi2 : IntervalIntegrable (fun v : ℝ ↦
          (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * ((K + 1 : ℕ) : ℝ) + 1 - v) ^ (-1 - 2 * θ))
          MeasureTheory.volume 0 2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
        exact ((by fun_prop :
          ContinuousOn (fun v : ℝ ↦ 1 - 3 / 2 * v + 1 / 2 * v ^ 2) (Set.Icc 0 2)).fun_mul
          (ContinuousOn.rpow_const
            (by fun_prop : ContinuousOn (fun v : ℝ ↦ 2 * ((K + 1 : ℕ) : ℝ) + 1 - v) (Set.Icc 0 2))
            fun v hv ↦ Or.inl (hpos2 v hv).ne')).integrableOn_Icc
      simp_rw [mul_add]; exact intervalIntegral.integral_add hi1 hi2
    rw [hpan, hidx1, hidx2, hg1, hg2, hodd_w, hsplit_odd]
    rw [show (2 * ((K + 1 : ℕ) : ℝ) - 1) * h = (2 * (K : ℝ) + 1) * h by rw [hm1]; ring,
      show 2 * ((K + 1 : ℕ) : ℝ) - 1 = 2 * (K : ℝ) + 1 by rw [hm1]; ring,
      show 2 * ((K + 1 : ℕ) : ℝ) + 1 = 2 * (K : ℝ) + 1 + 2 by rw [hm1]; ring,
      show (2 * (K : ℝ) + 1 + 2) * h = (2 * (K + 1 : ℝ) + 1) * h by ring,
      show 2 * (K : ℝ) + 1 + 2 = 2 * (K + 1 : ℝ) + 1 by ring]
    ring

private lemma quad_near_error_le {θ h M₄ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    {x : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄)
    (hint_full : Integrable (fun t : ℝ ↦
      (2 * f x - f (x + t) - f (x - t)) * t ^ (-1 - 2 * θ)) (volume.restrict (Set.Ioi 0))) :
    let g : ℝ → ℝ := fun t ↦ 2 * f x - f (x + t) - f (x - t)
    |huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) -
        huangObermanConst θ * (∫ t in (0 : ℝ)..h, g t * t ^ (-1 - 2 * θ))| ≤
      huangObermanConst θ * (M₄ / (6 * (2 - 2 * θ)) * h ^ (4 - 2 * θ)) := by
  intro g
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ x)
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  have hint_g :
      IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ)) MeasureTheory.volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    exact IntegrableOn.mono_set hint_full Set.Ioc_subset_Ioi_self
  have hint_q : IntervalIntegrable (fun t : ℝ ↦ (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ))
      MeasureTheory.volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    have hdom :
        IntegrableOn (fun t : ℝ ↦ (|g h| / h ^ 2) * t ^ (1 - 2 * θ)) (Set.Ioc 0 h) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * θ)).const_mul _
    refine hdom.mono' (by fun_prop : Measurable (fun t : ℝ ↦
        (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_))
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (t / h)),
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), div_pow,
      show |g h| * (t ^ 2 / h ^ 2) * t ^ (-1 - 2 * θ) =
        (|g h| / h ^ 2) * (t ^ 2 * t ^ (-1 - 2 * θ)) by ring, ← Real.rpow_two t,
      ← Real.rpow_add ht_pos, show (2 : ℝ) + (-1 - 2 * θ) = 1 - 2 * θ by ring]
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_q hint_g, abs_mul, abs_of_nonneg hC]
  refine mul_le_mul_of_nonneg_left
    ((intervalIntegral.abs_integral_le_integral_abs hh.le).trans ?_) hC
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) h,
      |(g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ) - g t * t ^ (-1 - 2 * θ)| ≤
        (M₄ / 6 * h ^ 2) * t ^ (1 - 2 * θ) := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have htay_t := second_diff_taylor4_bound (x := x) hf hM₄ t
    have htay_h := second_diff_taylor4_bound (x := x) hf hM₄ h
    have hdiff_gh : |g h * (t / h) ^ 2 - g t| ≤ M₄ / 6 * t ^ 2 * h ^ 2 := by
      rw [show g h * (t / h) ^ 2 - g t = (g h + iteratedDeriv 2 f x * h ^ 2) * (t / h) ^ 2 -
        (g t + iteratedDeriv 2 f x * t ^ 2) by dsimp [g]; field_simp [hh.ne']; ring]
      calc |(g h + iteratedDeriv 2 f x * h ^ 2) * (t / h) ^ 2 -
              (g t + iteratedDeriv 2 f x * t ^ 2)|
          ≤ |g h + iteratedDeriv 2 f x * h ^ 2| * (t / h) ^ 2 +
              |g t + iteratedDeriv 2 f x * t ^ 2| := by
            have h1 := abs_sub ((g h + iteratedDeriv 2 f x * h ^ 2) * (t / h) ^ 2)
              (g t + iteratedDeriv 2 f x * t ^ 2)
            rwa [abs_mul, abs_of_nonneg (sq_nonneg (t / h))] at h1
        _ ≤ (M₄ / 12 * h ^ 4) * (t / h) ^ 2 + M₄ / 12 * t ^ 4 :=
            add_le_add (mul_le_mul_of_nonneg_right htay_h (sq_nonneg (t / h))) htay_t
        _ = M₄ / 12 * t ^ 2 * h ^ 2 + M₄ / 12 * t ^ 4 := by field_simp [hh.ne']
        _ ≤ M₄ / 12 * t ^ 2 * h ^ 2 + M₄ / 12 * t ^ 2 * h ^ 2 := by
            rw [show M₄ / 12 * t ^ 4 = M₄ / 12 * t ^ 2 * t ^ 2 by ring]
            gcongr
            exact ht.2
        _ = M₄ / 6 * t ^ 2 * h ^ 2 := by ring
    rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    calc |g h * (t / h) ^ 2 - g t| * t ^ (-1 - 2 * θ)
        ≤ (M₄ / 6 * t ^ 2 * h ^ 2) * t ^ (-1 - 2 * θ) :=
          mul_le_mul_of_nonneg_right hdiff_gh (Real.rpow_nonneg ht_pos.le _)
      _ = (M₄ / 6 * h ^ 2) * t ^ (1 - 2 * θ) := by
          rw [show M₄ / 6 * t ^ 2 * h ^ 2 * t ^ (-1 - 2 * θ) =
              (M₄ / 6 * h ^ 2) * (t ^ 2 * t ^ (-1 - 2 * θ)) by ring,
            ← Real.rpow_two t, ← Real.rpow_add ht_pos,
            show (2 : ℝ) + (-1 - 2 * θ) = 1 - 2 * θ by ring]
  have hmono := intervalIntegral.integral_mono_on hh.le (hint_q.sub hint_g).abs
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * θ)).const_mul
      (M₄ / 6 * h ^ 2))
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Real.zero_rpow (by linarith : (-1 - 2 * θ : ℝ) ≠ 0), sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_refl 0) _)
      · exact hpt t ⟨ht_pos, ht.2⟩
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * θ)),
    Real.zero_rpow (by linarith : (1 - 2 * θ) + 1 ≠ 0), sub_zero,
    show (1 - 2 * θ) + 1 = 2 - 2 * θ by ring]
  have hpow : h ^ 2 * h ^ (2 - 2 * θ) = h ^ (4 - 2 * θ) := by
    rw [← Real.rpow_two h, ← Real.rpow_add hh, show (2 : ℝ) + (2 - 2 * θ) = 4 - 2 * θ by ring]
  rw [← hpow]; field_simp

private lemma quad_panel_error_le {θ h M₃ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    {x : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 f y| ≤ M₃)
    (hint_full : Integrable (fun t : ℝ ↦
      (2 * f x - f (x + t) - f (x - t)) * t ^ (-1 - 2 * θ)) (volume.restrict (Set.Ioi 0)))
    (K : ℕ) :
    let g : ℝ → ℝ := fun t ↦ 2 * f x - f (x + t) - f (x - t)
    |(∑ m ∈ Finset.range K, huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ))) -
        huangObermanConst θ * (∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ))| ≤
      huangObermanConst θ * (M₃ / (6 * θ) * h ^ (3 - 2 * θ)) := by
  intro g
  have hM₃_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ x)
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  have hg3_bd : ∀ s : ℝ, |iteratedDeriv 3 g s| ≤ 2 * M₃ := fun s ↦ by
    have hadd : iteratedDeriv 3 (fun t : ℝ ↦ f (x + t)) s = iteratedDeriv 3 f (x + s) :=
      congrFun (iteratedDeriv_comp_const_add 3 f x) s
    have hsub : iteratedDeriv 3 (fun t : ℝ ↦ f (x - t)) s = -iteratedDeriv 3 f (x - s) := by
      have hcomp := congrFun (iteratedDeriv_comp_const_sub 3 f x) s
      rw [hcomp, show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_smul]
    have hlin : iteratedDeriv 3 g s =
        -(iteratedDeriv 3 f (x + s)) + iteratedDeriv 3 f (x - s) := by
      have hf1 : ContDiffAt ℝ 3 (fun t : ℝ ↦ f (x + t)) s :=
        (hf.comp (contDiff_const.add contDiff_id)).contDiffAt
      have hf2 : ContDiffAt ℝ 3 (fun t : ℝ ↦ f (x - t)) s :=
        (hf.comp (contDiff_const.sub contDiff_id)).contDiffAt
      have hc : ContDiffAt ℝ 3 (fun _ : ℝ ↦ 2 * f x) s := contDiffAt_const
      have hsub_fn : g = (fun t : ℝ ↦ 2 * f x - f (x + t)) - fun t : ℝ ↦ f (x - t) := rfl
      have hsub_fn1 : (fun t : ℝ ↦ 2 * f x - f (x + t)) =
          (fun _ : ℝ ↦ 2 * f x) - fun t : ℝ ↦ f (x + t) := rfl
      rw [hsub_fn, iteratedDeriv_sub (hc.sub hf1) hf2, hsub_fn1, iteratedDeriv_sub hc hf1,
        iteratedDeriv_const, ite_eq_right (by decide), zero_sub, hadd, hsub]
      ring
    rw [hlin]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hM₃ (x + s), hM₃ (x - s)])
  have hg3 : ContDiff ℝ 3 g :=
    (contDiff_const.sub (hf.comp (contDiff_const.add contDiff_id))).sub
      (hf.comp (contDiff_const.sub contDiff_id))
  have hint_g_panel : ∀ m : ℕ, 1 ≤ m →
      IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ)) MeasureTheory.volume
        ((2 * (m : ℝ) - 1) * h) ((2 * (m : ℝ) + 1) * h) := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hc_pos : 0 < (2 * (m : ℝ) - 1) * h := mul_pos (by linarith) hh
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by nlinarith :
      (2 * (m : ℝ) - 1) * h ≤ (2 * (m : ℝ) + 1) * h)]
    exact IntegrableOn.mono_set hint_full (Set.Ioc_subset_Ioi_self.trans
      (Set.Ioi_subset_Ioi hc_pos.le))
  have hsum_g :
      ∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ) =
        ∑ m ∈ Finset.range K,
          ∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            g t * t ^ (-1 - 2 * θ) := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hk_int : IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ)) MeasureTheory.volume
          h ((2 * (K : ℝ) + 1) * h) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by nlinarith [show (0 : ℝ) ≤ K by positivity])]
        exact IntegrableOn.mono_set hint_full (Set.Ioc_subset_Ioi_self.trans
          (Set.Ioi_subset_Ioi hh.le))
      have hpan_int : IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ)) MeasureTheory.volume
          ((2 * (K : ℝ) + 1) * h) ((2 * ((K + 1 : ℕ) : ℝ) + 1) * h) := by
        have hp := hint_g_panel (K + 1) (by omega)
        rwa [show (2 * ((K + 1 : ℕ) : ℝ) - 1) * h = (2 * (K : ℝ) + 1) * h by push_cast; ring]
          at hp
      rw [← intervalIntegral.integral_add_adjacent_intervals hk_int hpan_int, ih,
        Finset.sum_range_succ]
      congr 1
      rw [show (2 * ((K + 1 : ℕ) : ℝ) - 1) * h = (2 * (K : ℝ) + 1) * h by push_cast; ring]
  have hsum_sub :
      (∑ m ∈ Finset.range K, huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ))) -
        huangObermanConst θ * (∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ)) =
      ∑ m ∈ Finset.range K, (huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) -
        huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            g t * t ^ (-1 - 2 * θ))) := by
    rw [hsum_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsum_sub]
  have hterm : ∀ m ∈ Finset.range K,
      |huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) -
        huangObermanConst θ *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            g t * t ^ (-1 - 2 * θ))| ≤
        huangObermanConst θ * (M₃ / 3 * h ^ 3 *
          (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
            t ^ (-1 - 2 * θ))) := fun m _ ↦ by
    set n : ℕ := m + 1
    have hn : 1 ≤ n := by omega
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc_pos : 0 < (2 * (n : ℝ) - 1) * h := mul_pos (by linarith) hh
    have hcd : (2 * (n : ℝ) - 1) * h ≤ (2 * (n : ℝ) + 1) * h := by nlinarith
    have hint_lag : IntervalIntegrable
        (fun t : ℝ ↦ lagrangeQuad g (2 * (n : ℝ) * h) h t * t ^ (-1 - 2 * θ))
        MeasureTheory.volume ((2 * (n : ℝ) - 1) * h) ((2 * (n : ℝ) + 1) * h) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
      exact (continuousOn_lagrangeQuad_rpow g hc_pos).integrableOn_Icc
    have hint_g := hint_g_panel n hn
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - 2 * θ)) MeasureTheory.volume
        ((2 * (n : ℝ) - 1) * h) ((2 * (n : ℝ) + 1) * h) :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ by
        rw [Set.uIcc_of_le hcd] at hmem; linarith [hmem.1])
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_lag hint_g, abs_mul, abs_of_nonneg hC]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs hcd).trans ?_)
      hC
    have hpt : ∀ t ∈ Set.Icc ((2 * (n : ℝ) - 1) * h) ((2 * (n : ℝ) + 1) * h),
        |lagrangeQuad g (2 * (n : ℝ) * h) h t * t ^ (-1 - 2 * θ) - g t * t ^ (-1 - 2 * θ)| ≤
          (M₃ / 3 * h ^ 3) * t ^ (-1 - 2 * θ) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht.1
      have herr := lagrangeQuad_error_le (a := 2 * (n : ℝ) * h) hg3 hh (fun s _ ↦ hg3_bd s)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← sub_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      calc |lagrangeQuad g (2 * (n : ℝ) * h) h t - g t| * t ^ (-1 - 2 * θ)
          ≤ ((2 * M₃) / 6 * h ^ 3) * t ^ (-1 - 2 * θ) :=
            mul_le_mul_of_nonneg_right herr (Real.rpow_nonneg ht_pos.le _)
        _ = (M₃ / 3 * h ^ 3) * t ^ (-1 - 2 * θ) := by ring
    have hmono := intervalIntegral.integral_mono_on hcd (hint_lag.sub hint_g).abs
      (hint_rpow.const_mul _) hpt
    rwa [intervalIntegral.integral_const_mul] at hmono
  have hsum_abs : |∑ m ∈ Finset.range K, (huangObermanConst θ *
      (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
        lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ)) -
      huangObermanConst θ *
      (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
        g t * t ^ (-1 - 2 * θ)))| ≤
      huangObermanConst θ * (M₃ / 3 * h ^ 3 *
        (∫ t in h..((2 * (K : ℝ) + 1) * h), t ^ (-1 - 2 * θ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    clear hterm hg3_bd hg3 hint_g_panel hsum_g hsum_sub
    induction K with
    | zero => simp
    | succ K ih =>
      have hk1 : (2 * (K : ℝ) + 1) * h ≤ (2 * ((K + 1 : ℕ) : ℝ) + 1) * h := by
        have : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
        nlinarith
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - 2 * θ)) MeasureTheory.volume
          h ((2 * (K : ℝ) + 1) * h) :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ by
          rw [Set.uIcc_of_le (by nlinarith [show (0 : ℝ) ≤ K by positivity])] at hmem
          linarith [hmem.1])
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 - 2 * θ)) MeasureTheory.volume
          ((2 * (K : ℝ) + 1) * h) ((2 * ((K + 1 : ℕ) : ℝ) + 1) * h) :=
        intervalIntegral.intervalIntegrable_rpow (Or.inr fun hmem ↦ by
          rw [Set.uIcc_of_le hk1] at hmem
          have : 0 < (2 * (K : ℝ) + 1) * h := mul_pos (by positivity) hh
          linarith [hmem.1])
      rw [Finset.sum_range_succ, ih,
        show (2 * ((K + 1 : ℕ) : ℝ) - 1) * h = (2 * (K : ℝ) + 1) * h by push_cast; ring,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint_tail : ∫ t in h..((2 * (K : ℝ) + 1) * h), t ^ (-1 - 2 * θ) ≤
      h ^ (-2 * θ) / (2 * θ) := by
    have h0_notin : (0 : ℝ) ∉ Set.uIcc h ((2 * (K : ℝ) + 1) * h) := fun hmem ↦ by
      rw [Set.uIcc_of_le (by nlinarith [show (0 : ℝ) ≤ K by positivity])] at hmem
      linarith [hmem.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩), show (-1 - 2 * θ : ℝ) + 1 = -2 * θ by ring]
    have hpos_tail : 0 ≤ ((2 * (K : ℝ) + 1) * h) ^ (-2 * θ) := Real.rpow_nonneg (by positivity) _
    rw [show (((2 * (K : ℝ) + 1) * h) ^ (-2 * θ) - h ^ (-2 * θ)) / (-2 * θ) =
        (h ^ (-2 * θ) - ((2 * (K : ℝ) + 1) * h) ^ (-2 * θ)) / (2 * θ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine hsum_abs.trans (mul_le_mul_of_nonneg_left ?_ hC)
  calc M₃ / 3 * h ^ 3 * ∫ t in h..((2 * (K : ℝ) + 1) * h), t ^ (-1 - 2 * θ)
      ≤ M₃ / 3 * h ^ 3 * (h ^ (-2 * θ) / (2 * θ)) :=
        mul_le_mul_of_nonneg_left hint_tail (by positivity)
    _ = M₃ / (6 * θ) * (h ^ 3 * h ^ (-2 * θ)) := by ring
    _ = M₃ / (6 * θ) * h ^ (3 - 2 * θ) := by
        rw [← Real.rpow_natCast h 3, ← Real.rpow_add hh,
          show ((3 : ℕ) : ℝ) + (-2 * θ) = 3 - 2 * θ by ring]

/-- Quantitative `O(h^{3 - 2θ})` consistency estimate between the Huang–Oberman discrete
fractional Laplacian `discreteFracLaplacian θ h` and the continuous pointwise fractional Laplacian
`TauCeti.RealFracSobolev.fracLaplacianPointwise θ f` at any grid node `x_i = i * h`:
for `0 < θ < 1`, `0 < h`, bounded `f ∈ C^4(ℝ)` with `|f^{(3)}| ≤ M₃` and `|f^{(4)}| ≤ M₄`,
`|[(−Δ)_h^θ (f ∘ (· * h))]_i - (−Δ)^θ f(i * h)| ≤
  C_{1, θ} * (M₄ / (6 * (2 - 2θ)) * h^{4 - 2θ} + M₃ / (6θ) * h^{3 - 2θ})`. -/
theorem discreteFracLaplacian_consistency_explicit {θ h M₀ M₃ M₄ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh : 0 < h) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hM₀ : ∀ y : ℝ, |f y| ≤ M₀)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 f y| ≤ M₃) (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄)
    (i : ℤ) :
    |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
        TauCeti.RealFracSobolev.fracLaplacianPointwise θ f ((i : ℝ) * h)| ≤
      huangObermanConst θ *
        (M₄ / (6 * (2 - 2 * θ)) * h ^ (4 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ)) := by
  set x : ℝ := (i : ℝ) * h
  let g : ℝ → ℝ := fun t ↦ 2 * f x - f (x + t) - f (x - t)
  have hg_bdd : ∀ t : ℝ, |g t| ≤ 4 * M₀ := fun t ↦ by
    have h2fx : |2 * f x| = 2 * |f x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |2 * f x - f (x + t) - f (x - t)|
        ≤ |2 * f x - f (x + t)| + |f (x - t)| := abs_sub _ _
      _ ≤ |2 * f x| + |f (x + t)| + |f (x - t)| := by linarith [abs_sub (2 * f x) (f (x + t))]
      _ ≤ 4 * M₀ := by linarith [h2fx, hM₀ x, hM₀ (x + t), hM₀ (x - t)]
  have hs_full : Summable (fun j : ℤ ↦
      huangObermanWeight θ h j * (f ((i : ℝ) * h) - f (((i - j : ℤ) : ℝ) * h))) :=
    summable_huangObermanWeight_mul_diff_of_bdd hθ0 hθ1 hh.le (fun k ↦ hM₀ ((k : ℝ) * h)) i
  have hdisc_nat :
      discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i =
        ∑' j : ℕ, huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h) := by
    have hts := discreteFracLaplacian_eq_tsum_nat (f := fun k : ℤ ↦ f ((k : ℝ) * h)) hs_full
    rw [hts]
    refine tsum_congr fun j ↦ ?_
    refine congr_arg₂ (· * ·) (congrArg (huangObermanWeight θ h) (by omega)) ?_
    dsimp only [g, x]
    rw [show (((i + ((j : ℤ) + 1) : ℤ) : ℝ) * h) = (i : ℝ) * h + ((j + 1 : ℕ) : ℝ) * h by
        push_cast; ring,
      show (((i - ((j : ℤ) + 1) : ℤ) : ℝ) * h) = (i : ℝ) * h - ((j + 1 : ℕ) : ℝ) * h by
        push_cast; ring]
  have hs_nat :
      Summable (fun j : ℕ ↦ huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h)) := by
    have hdom : Summable (fun j : ℕ ↦ (4 * M₀) * huangObermanWeight θ h (j + 1)) := by
      have hw_nat : Summable (fun j : ℕ ↦ huangObermanWeight θ h (j + 1)) := by
        let G : ℕ → ℝ := fun n ↦ huangObermanWeight θ h (n : ℤ)
        have hG : Summable G := (summable_huangObermanWeight hθ0 hθ1 h).comp_injective
          Nat.cast_injective
        have heq : (fun j : ℕ ↦ huangObermanWeight θ h ((j : ℤ) + 1)) = fun j ↦ G (j + 1) := by
          ext j; simp [G]
        rwa [heq, summable_nat_add_iff 1]
      exact hw_nat.mul_left (4 * M₀)
    refine Summable.of_norm_bounded hdom fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (huangObermanWeight_nonneg hθ0 hθ1 hh.le _),
      mul_comm (4 * M₀)]
    exact mul_le_mul_of_nonneg_left (hg_bdd _) (huangObermanWeight_nonneg hθ0 hθ1 hh.le _)
  have hint_full_R :=
    integrable_fracLaplacianPointwise_kernel_of_bdd hθ0 hθ1 (hf.of_le (by norm_num)) hM₀ x
  have hint_Ioi :
      Integrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ)) (volume.restrict (Set.Ioi 0)) := by
    have hint_neg : Integrable (fun t : ℝ ↦ g t / |t| ^ (1 + 2 * θ)) := by
      refine hint_full_R.neg.congr (.of_forall fun t ↦ ?_)
      simp only [Pi.neg_apply, g]; ring
    refine hint_neg.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    dsimp only
    rw [abs_of_pos ht_pos, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le,
      show -(1 + 2 * θ) = -1 - 2 * θ by ring]
  have hcont_bridge := fracLaplacianPointwise_eq_integral_Ioi hθ0 hθ1 (hf.of_le (by norm_num)) hM₀ x
  have hsubseq : Filter.Tendsto (fun K : ℕ ↦ 2 * K + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦ by omega⟩
  have htend_disc :
      Filter.Tendsto (fun K : ℕ ↦
          ∑ j ∈ Finset.range (2 * K + 1),
            huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h))
        Filter.atTop
        (nhds (discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i)) := by
    rw [hdisc_nat]
    exact hs_nat.hasSum.tendsto_sum_nat.comp hsubseq
  have htend_cont :
      Filter.Tendsto (fun K : ℕ ↦
          huangObermanConst θ * (∫ t in (0 : ℝ)..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ)))
        Filter.atTop
        (nhds (TauCeti.RealFracSobolev.fracLaplacianPointwise θ f x)) := by
    rw [hcont_bridge]
    have ht_mul : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) * h) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil (max (b / h) 0), fun K hK ↦ by
          have h1 : b / h ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_of_ceil_le hK)
          have h2 : (0 : ℝ) ≤ (K : ℝ) := (le_max_right _ _).trans (Nat.le_of_ceil_le hK)
          have hbh : b ≤ (K : ℝ) * h := (div_le_iff₀ hh).mp h1
          nlinarith⟩
    exact (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi ht_mul).const_mul (huangObermanConst θ)
  have htend_bdy :
      Filter.Tendsto (fun K : ℕ ↦
          huangObermanConst θ * h ^ (-2 * θ) *
            (g ((2 * (K : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
              (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ))))
        Filter.atTop (nhds 0) := by
    have hnorm : ∀ K : ℕ,
        ‖g ((2 * (K : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ))‖ ≤
          (8 * M₀) * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := fun K ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hb2 : |∫ v in (0 : ℝ)..2,
            (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)| ≤
          2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
        have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 2,
            |(1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)| ≤
              (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := fun v hv ↦ by
          have hp_abs : |1 - 3 / 2 * v + 1 / 2 * v ^ 2| ≤ 1 := by
            rw [show 1 - 3 / 2 * v + 1 / 2 * v ^ 2 = (1 - v) * (1 - v / 2) by ring, abs_mul]
            exact (mul_le_mul (abs_le.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩)
              (abs_le.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * (K : ℝ) + 1)
            (by linarith [hv.1] : 2 * (K : ℝ) + 1 ≤ 2 * (K : ℝ) + 1 + v)
            (by linarith : -1 - 2 * θ ≤ 0)
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hv.1] :
            0 ≤ 2 * (K : ℝ) + 1 + v) _)]
          exact (mul_le_mul hp_abs hpow (Real.rpow_nonneg (by linarith [hv.1]) _)
            zero_le_one).trans_eq (one_mul _)
        have hi : IntervalIntegrable (fun v : ℝ ↦
            |(1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)|)
            MeasureTheory.volume 0 2 := by
          refine ContinuousOn.intervalIntegrable (ContinuousOn.abs ?_)
          exact (by fun_prop : ContinuousOn (fun v : ℝ ↦ 1 - 3 / 2 * v + 1 / 2 * v ^ 2)
            (Set.uIcc 0 2)).fun_mul (ContinuousOn.rpow_const (by fun_prop) fun v hv ↦
              Or.inl (by linarith [(Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ hv).1,
                show (0 : ℝ) ≤ K by positivity]))
        calc _ ≤ ∫ _ in (0 : ℝ)..2, (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) :=
              intervalIntegral.integral_mono_on (by norm_num) hi intervalIntegrable_const hpt
          _ = 2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h4M₀ : 0 ≤ 4 * M₀ := (abs_nonneg _).trans (hg_bdd 0)
      calc |g ((2 * (K : ℝ) + 1) * h)| * |∫ v in (0 : ℝ)..2,
              (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)|
          ≤ (4 * M₀) * (2 * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ)) :=
            mul_le_mul (hg_bdd _) hb2 (abs_nonneg _) h4M₀
        _ = (8 * M₀) * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ) := by ring
    have hpow : Filter.Tendsto (fun K : ℕ ↦ (8 * M₀) * (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ))
        Filter.atTop (nhds 0) := by
      have ht_2K : Filter.Tendsto (fun K : ℕ ↦ 2 * (K : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0), fun K hK ↦ by
          linarith [(le_max_left b 0).trans (Nat.le_of_ceil_le hK),
            (le_max_right b 0).trans (Nat.le_of_ceil_le hK)]⟩
      have h1 : Filter.Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) ^ (-1 - 2 * θ))
          Filter.atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + 2 * θ)).comp ht_2K).congr
          fun K ↦ by simp [show -(1 + 2 * θ) = -1 - 2 * θ by ring]
      simpa using h1.const_mul (8 * M₀)
    simpa using (squeeze_zero_norm hnorm hpow).const_mul (huangObermanConst θ * h ^ (-2 * θ))
  have hbound_K : ∀ K : ℕ,
      |(∑ j ∈ Finset.range (2 * K + 1),
            huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h) -
          huangObermanConst θ * h ^ (-2 * θ) *
            (g ((2 * (K : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
              (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)))) -
        huangObermanConst θ * (∫ t in (0 : ℝ)..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ))| ≤
      huangObermanConst θ *
        (M₄ / (6 * (2 - 2 * θ)) * h ^ (4 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ)) := fun K ↦ by
    rw [← quad_partial_sum_identity hθ0 hθ1 hh g K]
    have hsplit_g :
        ∫ t in (0 : ℝ)..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ) =
          (∫ t in (0 : ℝ)..h, g t * t ^ (-1 - 2 * θ)) +
            (∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ)) := by
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ))
          MeasureTheory.volume 0 h := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
        exact IntegrableOn.mono_set hint_Ioi Set.Ioc_subset_Ioi_self
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ g t * t ^ (-1 - 2 * θ))
          MeasureTheory.volume h ((2 * (K : ℝ) + 1) * h) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by nlinarith [show (0 : ℝ) ≤ K by positivity])]
        exact IntegrableOn.mono_set hint_Ioi (Set.Ioc_subset_Ioi_self.trans
          (Set.Ioi_subset_Ioi hh.le))
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [hsplit_g, mul_add]
    have h1 := quad_near_error_le hθ0 hθ1 hh hf hM₄ hint_Ioi
    have h2 := quad_panel_error_le hθ0 hθ1 hh (hf.of_le (by norm_num)) hM₃ hint_Ioi K
    have halg :
        (huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) +
          ∑ m ∈ Finset.range K, huangObermanConst θ *
            (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
              lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ))) -
          (huangObermanConst θ * (∫ t in (0 : ℝ)..h, g t * t ^ (-1 - 2 * θ)) +
            huangObermanConst θ * (∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ))) =
          (huangObermanConst θ * (∫ t in (0 : ℝ)..h, (g h * (t / h) ^ 2) * t ^ (-1 - 2 * θ)) -
            huangObermanConst θ * (∫ t in (0 : ℝ)..h, g t * t ^ (-1 - 2 * θ))) +
          ((∑ m ∈ Finset.range K, huangObermanConst θ *
            (∫ t in ((2 * ((m + 1 : ℕ) : ℝ) - 1) * h)..((2 * ((m + 1 : ℕ) : ℝ) + 1) * h),
              lagrangeQuad g (2 * ((m + 1 : ℕ) : ℝ) * h) h t * t ^ (-1 - 2 * θ))) -
            huangObermanConst θ * (∫ t in h..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ))) := by
      ring
    rw [halg, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have htend_diff :
      Filter.Tendsto (fun K : ℕ ↦
          |(∑ j ∈ Finset.range (2 * K + 1),
                huangObermanWeight θ h (j + 1) * g (((j + 1 : ℕ) : ℝ) * h) -
              huangObermanConst θ * h ^ (-2 * θ) *
                (g ((2 * (K : ℝ) + 1) * h) * (∫ v in (0 : ℝ)..2,
                  (1 - 3 / 2 * v + 1 / 2 * v ^ 2) * (2 * (K : ℝ) + 1 + v) ^ (-1 - 2 * θ)))) -
            huangObermanConst θ *
              (∫ t in (0 : ℝ)..((2 * (K : ℝ) + 1) * h), g t * t ^ (-1 - 2 * θ))|)
        Filter.atTop
        (nhds |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
          TauCeti.RealFracSobolev.fracLaplacianPointwise θ f x|) := by
    have ht0 := (htend_disc.sub htend_bdy).sub htend_cont
    rw [sub_zero] at ht0
    exact ht0.abs
  exact le_of_tendsto htend_diff (Filter.Eventually.of_forall hbound_K)

/-- Single-power `h^{3 - 2θ}` consistency bound for `0 < h ≤ 1`. -/
theorem discreteFracLaplacian_consistency_of_le_one {θ h M₀ M₃ M₄ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hh0 : 0 < h) (hh1 : h ≤ 1) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hM₀ : ∀ y : ℝ, |f y| ≤ M₀) (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 f y| ≤ M₃)
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) (i : ℤ) :
    |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
        TauCeti.RealFracSobolev.fracLaplacianPointwise θ f ((i : ℝ) * h)| ≤
      huangObermanConst θ * (M₄ / (6 * (2 - 2 * θ)) + M₃ / (6 * θ)) * h ^ (3 - 2 * θ) := by
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ 0)
  have hC := (huangObermanConst_pos hθ0 hθ1).le
  have hpow : h ^ (4 - 2 * θ) ≤ h ^ (3 - 2 * θ) := by
    have hadd := Real.rpow_add hh0 1 (3 - 2 * θ)
    rw [Real.rpow_one] at hadd
    rw [show h ^ (4 - 2 * θ) = h * h ^ (3 - 2 * θ) by rw [← hadd]; congr 1; ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hh0.le _) hh1
  refine (discreteFracLaplacian_consistency_explicit hθ0 hθ1 hh0 hf hM₀ hM₃ hM₄ i).trans ?_
  have hrhs_le :
      M₄ / (6 * (2 - 2 * θ)) * h ^ (4 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ) ≤
        M₄ / (6 * (2 - 2 * θ)) * h ^ (3 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ) :=
    add_le_add (mul_le_mul_of_nonneg_left hpow
      (div_nonneg hM₄_nn (by linarith : 0 ≤ 6 * (2 - 2 * θ)))) le_rfl
  calc huangObermanConst θ *
        (M₄ / (6 * (2 - 2 * θ)) * h ^ (4 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ))
      ≤ huangObermanConst θ *
          (M₄ / (6 * (2 - 2 * θ)) * h ^ (3 - 2 * θ) + M₃ / (6 * θ) * h ^ (3 - 2 * θ)) :=
        mul_le_mul_of_nonneg_left hrhs_le hC
    _ = huangObermanConst θ * (M₄ / (6 * (2 - 2 * θ)) + M₃ / (6 * θ)) * h ^ (3 - 2 * θ) := by
        ring

/-- Uniform-in-`i` asymptotic `O(h^{3 - 2θ})` consistency of the Huang–Oberman discrete
fractional Laplacian for bounded `f ∈ C^4(ℝ)` with bounded third and fourth derivatives:
there exists `C ≥ 0` (independent of `h` and `i`) such that for all `0 < h ≤ 1` and `i : ℤ`,
`|[(−Δ)_h^θ (f ∘ (· * h))]_i - (−Δ)^θ f(i * h)| ≤ C * h ^ (3 - 2 * θ)`. -/
theorem discreteFracLaplacian_consistency {θ M₀ M₃ M₄ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hM₀ : ∀ y : ℝ, |f y| ≤ M₀)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 f y| ≤ M₃) (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ i : ℤ,
      |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
          TauCeti.RealFracSobolev.fracLaplacianPointwise θ f ((i : ℝ) * h)| ≤
        C * h ^ (3 - 2 * θ) := by
  have hM₃_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  have hM₄_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ 0)
  refine ⟨huangObermanConst θ * (M₄ / (6 * (2 - 2 * θ)) + M₃ / (6 * θ)),
    mul_nonneg (huangObermanConst_pos hθ0 hθ1).le
      (add_nonneg (div_nonneg hM₄_nn (by linarith)) (div_nonneg hM₃_nn (by linarith))),
    fun hh0 hh1 i ↦ discreteFracLaplacian_consistency_of_le_one hθ0 hθ1 hh0 hh1 hf hM₀ hM₃ hM₄ i⟩

/-- Uniform-in-`f` `C(θ) * max M₃ M₄ * h^{3 - 2θ}` version of the consistency estimate for
`0 < h ≤ 1`. -/
theorem discreteFracLaplacian_consistency_uniform_const {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M₀ M₃ M₄ h : ℝ} {f : ℝ → ℝ},
      0 < h → h ≤ 1 → ContDiff ℝ 4 f →
      (∀ y : ℝ, |f y| ≤ M₀) → (∀ y : ℝ, |iteratedDeriv 3 f y| ≤ M₃) →
      (∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) → ∀ i : ℤ,
        |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
            TauCeti.RealFracSobolev.fracLaplacianPointwise θ f ((i : ℝ) * h)| ≤
          C * max M₃ M₄ * h ^ (3 - 2 * θ) := by
  refine ⟨huangObermanConst θ * (1 / (6 * (2 - 2 * θ)) + 1 / (6 * θ)),
    mul_pos (huangObermanConst_pos hθ0 hθ1)
      (add_pos (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))),
    fun {M₀ M₃ M₄ h} {f} hh0 hh1 hf hM₀ hM₃ hM₄ i ↦ ?_⟩
  refine (discreteFracLaplacian_consistency_of_le_one hθ0 hθ1 hh0 hh1 hf hM₀ hM₃ hM₄ i).trans ?_
  have hcomb : huangObermanConst θ * (M₄ / (6 * (2 - 2 * θ)) + M₃ / (6 * θ)) ≤
      huangObermanConst θ * (1 / (6 * (2 - 2 * θ)) + 1 / (6 * θ)) * max M₃ M₄ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (huangObermanConst_pos hθ0 hθ1).le
    calc M₄ / (6 * (2 - 2 * θ)) + M₃ / (6 * θ)
        ≤ max M₃ M₄ / (6 * (2 - 2 * θ)) + max M₃ M₄ / (6 * θ) :=
          add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))
            (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith))
      _ = (1 / (6 * (2 - 2 * θ)) + 1 / (6 * θ)) * max M₃ M₄ := by ring
  exact mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hh0.le _)

/-- Compactly supported `C^4` specialization of `discreteFracLaplacian_consistency`: any
`f ∈ C_c^4(ℝ)` satisfies `|[(−Δ)_h^θ (f ∘ (· * h))]_i - (−Δ)^θ f(i * h)| ≤ C * h^{3 - 2θ}`
uniformly in `i : ℤ` and `0 < h ≤ 1`. -/
theorem discreteFracLaplacian_consistency_hasCompactSupport {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hcs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ i : ℤ,
      |discreteFracLaplacian θ h (fun k : ℤ ↦ f ((k : ℝ) * h)) i -
          TauCeti.RealFracSobolev.fracLaplacianPointwise θ f ((i : ℝ) * h)| ≤
        C * h ^ (3 - 2 * θ) := by
  have hcs_id : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k f) := fun k ↦ by
    induction k with
    | zero => simpa using hcs
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  obtain ⟨M₀, hM₀⟩ := hcs.exists_bound_of_continuous hf.continuous
  obtain ⟨M₃, hM₃⟩ := (hcs_id 3).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv 3 (by norm_num))
  obtain ⟨M₄, hM₄⟩ := (hcs_id 4).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv 4 (by norm_num))
  exact discreteFracLaplacian_consistency hθ0 hθ1 hf
    (fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y)
    (fun y ↦ by simpa [Real.norm_eq_abs] using hM₃ y)
    (fun y ↦ by simpa [Real.norm_eq_abs] using hM₄ y)

end ConsistencyError

end PaperLib.NumericalAnalysis
