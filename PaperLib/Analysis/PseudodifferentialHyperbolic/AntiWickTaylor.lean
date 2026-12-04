/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.GaborCalderon
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Order-2 and Order-4 Anti-Wick Taylor Remainders and Lower Bounds

This file proves the Gaussian moment formulas, parametric differentiation of iterated Fréchet
derivatives under Lebesgue integrals, and the order-2 and order-4 Anti-Wick Taylor remainder
estimates for Gaussian phase-space convolution `gaussianConvolve`:

- `phaseLaplacian f z`: full phase-space Laplacian `∑ i : Fin (n + n), D² f z (e_i, e_i)`.
- `integral_gaussianKernel_mul_odd`, `integral_gaussianKernel_mul_norm_sq`,
  `integral_gaussianKernel_mul_coord_mul`, `integral_gaussianKernel_mul_multilinear_two`.
- `iteratedFDeriv_integral`, `contDiff_integral`: commuting `iteratedFDeriv ℝ k` under a
  dominated Bochner integral.
- `gaussTaylorRem`: integral Taylor remainder of order `p + 1` averaged against `gaussianKernel`.
- `exists_antiWick_order2_lowerBound`: `f ≥ 0` and `‖D^k f‖_∞ ≤ B` for `2 ≤ k ≤ 2n + 3` implies
  `-(Re Q_{1/2}(f; u, u)) ≤ C_n · B · ‖u‖_{L²}²`.
- `exists_antiWick_order4_lowerBound`: `f - (8π)⁻¹ Δ f ≥ 0` and `‖D^k f‖_∞ ≤ B` for
  `4 ≤ k ≤ 2n + 5` implies `-(Re Q_{1/2}(f; u, u)) ≤ C_n · B · ‖u‖_{L²}²`.
-/

public section

open MeasureTheory Complex Real Filter Topology GaussianFourier
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap Nat

namespace TauCeti.Symbol

/-! ### Section 1: Iterated Derivative Composition and Phase-Space Laplacian -/

section LaplacianAndDerivs

/-- Norm of `D^j (D^m f) x` equals `‖D^{j + m} f x‖`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (j m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f) x‖ = ‖iteratedFDeriv ℝ (j + m) f x‖ := by
  induction j generalizing m with
  | zero => rw [zero_add, norm_iteratedFDeriv_zero]
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
    have hfd : fderiv ℝ (iteratedFDeriv ℝ m f) = e ∘ iteratedFDeriv ℝ (m + 1) f := by
      funext y
      rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hfd, e.norm_iteratedFDeriv_comp_left (iteratedFDeriv ℝ (m + 1) f) x j, ih (m + 1)]
    rw [show j + (m + 1) = j + 1 + m by omega]

/-- Pointwise derivative bound for `z ↦ D^m f (z + w) (v, ..., v)`. -/
theorem norm_iteratedFDeriv_apply_const_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m j : ℕ} (hf : ContDiff ℝ ((j + m : ℕ) : ℕ∞) f) (v w x : E) :
    ‖iteratedFDeriv ℝ j (fun z ↦ iteratedFDeriv ℝ m f (z + w) (fun _ ↦ v)) x‖ ≤
      ‖v‖ ^ m * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ (fun _ ↦ v)
  have hL : ‖L‖ ≤ ‖v‖ ^ m := by
    refine L.opNorm_le_bound (pow_nonneg (norm_nonneg v) m) fun M ↦ ?_
    simpa [L, mul_comm] using M.le_opNorm (fun _ : Fin m ↦ v)
  have hshift : ContDiff ℝ (j : ℕ∞) (fun z ↦ iteratedFDeriv ℝ m f (z + w)) := by
    have hdm : ContDiff ℝ (j : ℕ∞) (iteratedFDeriv ℝ m f) :=
      hf.iteratedFDeriv_right (by norm_cast)
    exact hdm.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun z ↦ iteratedFDeriv ℝ m f (z + w) (fun _ ↦ v)) =
      L ∘ (fun z ↦ iteratedFDeriv ℝ m f (z + w)) := rfl
  rw [hcomp]
  calc ‖iteratedFDeriv ℝ j (L ∘ fun z ↦ iteratedFDeriv ℝ m f (z + w)) x‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun z ↦ iteratedFDeriv ℝ m f (z + w)) x‖ :=
        L.norm_iteratedFDeriv_comp_left hshift.contDiffAt le_rfl
    _ = ‖L‖ * ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f) (x + w)‖ := by
        rw [iteratedFDeriv_comp_add_right]
    _ = ‖L‖ * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ := by
        rw [norm_iteratedFDeriv_iteratedFDeriv]
    _ ≤ ‖v‖ ^ m * ‖iteratedFDeriv ℝ (j + m) f (x + w)‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- Full phase-space Laplacian `Δ f z = ∑ i : Fin (n + n), D² f z (e_i, e_i)`. -/
noncomputable def phaseLaplacian {n : ℕ} (f : CoordinateSpace (n + n) → ℝ)
    (z : CoordinateSpace (n + n)) : ℝ :=
  ∑ i : Fin (n + n), iteratedFDeriv ℝ 2 f z (fun _ ↦ EuclideanSpace.single i (1 : ℝ))

theorem contDiff_phaseLaplacian {n : ℕ} {k : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) f) :
    ContDiff ℝ (k : ℕ∞) (phaseLaplacian f) := by
  have hd2 : ContDiff ℝ (k : ℕ∞) (iteratedFDeriv ℝ 2 f) :=
    hf.iteratedFDeriv_right (by norm_cast)
  refine ContDiff.sum fun i _ ↦ ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ
    (fun _ ↦ EuclideanSpace.single i (1 : ℝ))).contDiff.comp hd2

theorem norm_iteratedFDeriv_phaseLaplacian_le {n : ℕ} {j : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf : ContDiff ℝ ((j + 2 : ℕ) : ℕ∞) f) (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ j (phaseLaplacian f) z‖ ≤
      (2 * n : ℝ) * ‖iteratedFDeriv ℝ (j + 2) f z‖ := by
  have hd2 : ContDiff ℝ (j : ℕ∞) (iteratedFDeriv ℝ 2 f) :=
    hf.iteratedFDeriv_right (by norm_cast)
  have hterm : ∀ i : Fin (n + n),
      ContDiff ℝ (j : ℕ∞)
        (fun y ↦ iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ))) := fun i ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ
      (fun _ ↦ EuclideanSpace.single i (1 : ℝ))).contDiff.comp hd2
  have hsum : iteratedFDeriv ℝ j (phaseLaplacian f) z =
      ∑ i : Fin (n + n),
        iteratedFDeriv ℝ j
          (fun y ↦ iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ))) z := by
    have hpeq : phaseLaplacian f = fun y ↦ ∑ i : Fin (n + n),
        iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ)) := rfl
    rw [hpeq]
    simpa [Finset.sum_apply] using congrFun (iteratedFDeriv_sum (u := Finset.univ)
      (f := fun i : Fin (n + n) ↦
        fun y ↦ iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ)))
      (fun i _ ↦ hterm i)) z
  rw [hsum]
  calc ‖∑ i : Fin (n + n),
          iteratedFDeriv ℝ j
            (fun y ↦ iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ))) z‖
      ≤ ∑ i : Fin (n + n),
          ‖iteratedFDeriv ℝ j
            (fun y ↦ iteratedFDeriv ℝ 2 f y (fun _ ↦ EuclideanSpace.single i (1 : ℝ))) z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n + n), ‖iteratedFDeriv ℝ (j + 2) f z‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbd := norm_iteratedFDeriv_apply_const_le (m := 2) (j := j) hf
          (EuclideanSpace.single i (1 : ℝ)) 0 z
        have hnorm1 : ‖(EuclideanSpace.single i (1 : ℝ) : CoordinateSpace (n + n))‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
        simpa [add_zero, hnorm1] using hbd
    _ = (2 * n : ℝ) * ‖iteratedFDeriv ℝ (j + 2) f z‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
        ring

/-- Any `C^m` function with globally bounded `m`-th derivative has polynomial growth of
degree `m`. -/
theorem exists_poly_bound_of_norm_iteratedFDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {m : ℕ} (hf : ContDiff ℝ (m : ℕ∞) f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C * (1 + ‖x‖) ^ m := by
  cases m with
  | zero =>
    refine ⟨B, hB0, fun x ↦ ?_⟩
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB x
  | succ p =>
    set C₀ : ℝ := (∑ k ∈ Finset.range (p + 1),
      (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f 0‖) + (p ! : ℝ)⁻¹ * B
    refine ⟨C₀, by positivity, fun x ↦ ?_⟩
    have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := p) (f := f) (x := 0) (y := x)
      (fun _ _ ↦ hf.contDiffAt)
    rw [zero_add] at htaylor
    have hrem : ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ p • iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)‖ ≤
        B * ‖x‖ ^ (p + 1) := by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(1 - t) ^ p • iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)‖ ≤
            B * ‖x‖ ^ (p + 1) := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg (by linarith [ht.2]) p)]
        have h1t : (1 - t) ^ p ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        have hmult : |iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)| ≤
            B * ‖x‖ ^ (p + 1) := by
          calc |iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)|
              = ‖iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ‖iteratedFDeriv ℝ (p + 1) f (0 + t • x)‖ * ‖x‖ ^ (p + 1) := by
                simpa using (iteratedFDeriv ℝ (p + 1) f (0 + t • x)).le_opNorm
                  (fun _ : Fin (p + 1) ↦ x)
            _ ≤ B * ‖x‖ ^ (p + 1) := mul_le_mul_of_nonneg_right (hB _) (by positivity)
        calc (1 - t) ^ p * |iteratedFDeriv ℝ (p + 1) f (0 + t • x) (fun _ ↦ x)|
            ≤ 1 * (B * ‖x‖ ^ (p + 1)) := by gcongr
          _ = B * ‖x‖ ^ (p + 1) := one_mul _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simpa [sub_zero, abs_of_nonneg zero_le_one] using hint
    have hnorm : |f x| ≤ (∑ k ∈ Finset.range (p + 1),
        (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f 0‖ * ‖x‖ ^ k) +
        (p ! : ℝ)⁻¹ * (B * ‖x‖ ^ (p + 1)) := by
      rw [← Real.norm_eq_abs, htaylor]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f 0 (fun _ ↦ x)‖
            ≤ (k ! : ℝ)⁻¹ * (‖iteratedFDeriv ℝ k f 0‖ * ‖x‖ ^ k) := by
              gcongr
              simpa using (iteratedFDeriv ℝ k f 0).le_opNorm (fun _ : Fin k ↦ x)
          _ = (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f 0‖ * ‖x‖ ^ k := by ring
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hrem (by positivity)
    have hpow_le : ∀ k ≤ p + 1, ‖x‖ ^ k ≤ (1 + ‖x‖) ^ (p + 1) := fun k hk ↦
      (pow_le_pow_left₀ (norm_nonneg x) (by linarith : ‖x‖ ≤ 1 + ‖x‖) k).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hk)
    calc |f x|
        ≤ (∑ k ∈ Finset.range (p + 1),
            (k ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f 0‖ * (1 + ‖x‖) ^ (p + 1)) +
            (p ! : ℝ)⁻¹ * (B * (1 + ‖x‖) ^ (p + 1)) := by
          refine hnorm.trans (add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_)
          · exact mul_le_mul_of_nonneg_left
              (hpow_le k (Nat.le_of_lt (Finset.mem_range.mp hk))) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hpow_le (p + 1) le_rfl) hB0) (by positivity)
      _ = C₀ * (1 + ‖x‖) ^ (p + 1) := by
          dsimp only [C₀]; rw [add_mul, Finset.sum_mul]; ring

end LaplacianAndDerivs

/-! ### Section 2: Gaussian Phase-Space Moments -/

section GaussianMoments

private theorem gaussianKernel_eq (n : ℕ) (z : CoordinateSpace (n + n)) :
    gaussianKernel n z = (2 : ℝ) ^ n * Real.exp (-2 * π * ‖z‖ ^ 2) := by
  have h := congrArg Complex.re
    ((wignerHalf_gaborWindow z).symm.trans (wignerTau_gaborWindow (1 / 2) z))
  have hα : ((1 : ℝ) / 2) ^ 2 + (1 - (1 : ℝ) / 2) ^ 2 = 1 / 2 := by norm_num
  have h2τ : 2 * ((1 : ℝ) / 2) - 1 = 0 := by norm_num
  rw [hα, h2τ] at h
  have h4 : (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num)] at h
  have hexp : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
  rw [hexp, Real.rpow_natCast] at h
  simp only [mul_zero, zero_div, zero_mul, Complex.ofReal_zero, zero_sub,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [h, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  congr 2; ring

/-- Odd moments of `gaussianKernel n` vanish. -/
theorem integral_gaussianKernel_mul_odd {n : ℕ} {P : CoordinateSpace (n + n) → ℝ}
    (hodd : ∀ y, P (-y) = -P y) :
    ∫ y : CoordinateSpace (n + n), gaussianKernel n y * P y = 0 := by
  have h : ∫ y : CoordinateSpace (n + n), gaussianKernel n (-y) * P (-y) =
      ∫ y : CoordinateSpace (n + n), gaussianKernel n y * P y :=
    integral_neg_eq_self (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * P y) volume
  have hneg : (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n (-y) * P (-y)) =
      fun y ↦ -(gaussianKernel n y * P y) := by
    funext y; rw [gaussianKernel_neg, hodd, mul_neg]
  rw [hneg, integral_neg] at h
  linarith

/-- Second radial moment: `∫ G_n(y) ‖y‖² dy = n / (2π)`. -/
theorem integral_gaussianKernel_mul_norm_sq (n : ℕ) :
    ∫ y : CoordinateSpace (n + n), gaussianKernel n y * ‖y‖ ^ 2 = (n : ℝ) / (2 * π) := by
  let F : ℝ → ℝ := fun b ↦ ∫ y : CoordinateSpace (n + n), Real.exp (-b * ‖y‖ ^ 2)
  have hF_eq : ∀ b : ℝ, 0 < b → F b = (π / b) ^ n := fun b hb ↦ by
    dsimp only [F]
    have h := integral_rexp_neg_mul_sq_norm (V := CoordinateSpace (n + n)) (b := b) hb
    have hdim : ((Module.finrank ℝ (CoordinateSpace (n + n)) : ℝ) / 2) = (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; push_cast; ring
    rw [h, hdim, Real.rpow_natCast]
  have hbound_int : Integrable (fun y : CoordinateSpace (n + n) ↦
      ‖y‖ ^ 2 * Real.exp (-π * ‖y‖ ^ 2)) := by
    let g := SchwartzMap.gaussian (V := CoordinateSpace (n + n)) (b := (π : ℂ))
      (by simpa using Real.pi_pos)
    have hnorm : ∀ y : CoordinateSpace (n + n),
        ‖y‖ ^ 2 * Real.exp (-π * ‖y‖ ^ 2) = ‖y‖ ^ 2 * ‖g y‖ := fun y ↦ by
      rw [SchwartzMap.gaussian_apply, Complex.norm_exp]
      congr 2
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hnorm]
    exact (g.integrable_pow_mul (μ := volume) 2)
  have hball : Metric.ball (2 * π) π ∈ 𝓝 (2 * π) := Metric.ball_mem_nhds _ Real.pi_pos
  have hderiv_int : HasDerivAt F
      (∫ y : CoordinateSpace (n + n), -(‖y‖ ^ 2) * Real.exp (-(2 * π) * ‖y‖ ^ 2)) (2 * π) := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun b (y : CoordinateSpace (n + n)) ↦ Real.exp (-b * ‖y‖ ^ 2))
      (F' := fun b (y : CoordinateSpace (n + n)) ↦ -(‖y‖ ^ 2) * Real.exp (-b * ‖y‖ ^ 2))
      (bound := fun y : CoordinateSpace (n + n) ↦ ‖y‖ ^ 2 * Real.exp (-π * ‖y‖ ^ 2))
      hball ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun b ↦ (by fun_prop : Continuous _).aestronglyMeasurable
    · let g2 := SchwartzMap.gaussian (V := CoordinateSpace (n + n)) (b := ((2 * π : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; positivity)
      have heq : (fun y : CoordinateSpace (n + n) ↦ Real.exp (-(2 * π) * ‖y‖ ^ 2)) =
          fun y ↦ ‖g2 y‖ := by
        funext y
        rw [SchwartzMap.gaussian_apply, Complex.norm_exp]
        congr 1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [heq]; exact (g2.integrable (μ := volume)).norm
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · refine .of_forall fun y b hb ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      have hb_gt : π < b := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])) (sq_nonneg _)
    · refine .of_forall fun y b _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ -t * ‖y‖ ^ 2) (-(‖y‖ ^ 2)) b := by
        simpa using ((hasDerivAt_id b).neg.mul_const (‖y‖ ^ 2))
      simpa [mul_comm] using hlin.exp
  have hderiv_rhs : HasDerivAt F
      (-(n : ℝ) * ((2 : ℝ) ^ n)⁻¹ / (2 * π)) (2 * π) := by
    have hEq : F =ᶠ[𝓝 (2 * π)] fun b : ℝ ↦ (π / b) ^ n := by
      filter_upwards [hball] with b hb
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact hF_eq b (by linarith [Real.pi_pos])
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun b : ℝ ↦ π / b) (-π / (2 * π) ^ 2) (2 * π) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv h2pi).const_mul π
    have hpow := hdiv.pow n
    convert hpow using 1
    have hpi_div : π / (2 * π) = (2 : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [hpi_div]
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.cast_succ, Nat.add_sub_cancel, inv_pow, pow_succ]
      field_simp [Real.pi_ne_zero]
  have heq_deriv : ∫ y : CoordinateSpace (n + n),
      -(‖y‖ ^ 2) * Real.exp (-(2 * π) * ‖y‖ ^ 2) = -(n : ℝ) * ((2 : ℝ) ^ n)⁻¹ / (2 * π) :=
    hderiv_int.unique hderiv_rhs
  have h1 : (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * ‖y‖ ^ 2) =
      fun y ↦ -((2 : ℝ) ^ n) * (-(‖y‖ ^ 2) * Real.exp (-(2 * π) * ‖y‖ ^ 2)) := by
    funext y
    rw [gaussianKernel_eq, show -2 * π * ‖y‖ ^ 2 = -(2 * π) * ‖y‖ ^ 2 by ring]
    ring
  rw [h1, integral_const_mul, heq_deriv]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n, Real.pi_ne_zero]

/-- Coordinate reflection isometry flipping only coordinate `i`. -/
private noncomputable def coordReflect (m : ℕ) (i : Fin m) :
    CoordinateSpace m ≃ₗᵢ[ℝ] CoordinateSpace m :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun y ↦ WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)
      map_add' := fun x y ↦ by
        ext k
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring
      invFun := fun y ↦ WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)
      left_inv := fun y ↦ by
        ext k
        simp only
        split_ifs <;> simp
      right_inv := fun y ↦ by
        ext k
        simp only
        split_ifs <;> simp }
    (fun y ↦ by
      change ‖WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)‖ ≤ ‖y‖
      have hsq : ‖WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)),
        norm_nonneg y])
    (fun y ↦ by
      change ‖WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)‖ ≤ ‖y‖
      have hsq : ‖WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)‖ ^ 2 = ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ if k = i then -y k else y k)),
        norm_nonneg y])

/-- Second coordinate moments of `gaussianKernel n`:
`∫ G_n(y) y_i y_j dy = (4π)⁻¹ δ_{ij}`. -/
theorem integral_gaussianKernel_mul_coord_mul {n : ℕ} (i j : Fin (n + n)) :
    ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y j) =
      if i = j then (4 * π)⁻¹ else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have heq_diag : ∀ k : Fin (n + n),
        ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y k * y k) =
          ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y i) := fun k ↦ by
      let S : CoordinateSpace (n + n) ≃ₗᵢ[ℝ] CoordinateSpace (n + n) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
      have hmp : MeasurePreserving S volume volume := S.measurePreserving
      have hchg := hmp.integral_comp S.toHomeomorph.measurableEmbedding
        (g := fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * (y k * y k))
      rw [← hchg]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hgn : gaussianKernel n (S y) = gaussianKernel n y := by
        rw [gaussianKernel_eq, gaussianKernel_eq, LinearIsometryEquiv.norm_map]
      have hSy : S y k = y i := by
        simp [S, LinearIsometryEquiv.piLpCongrLeft_apply]
      rw [hgn, hSy]
    have hnorm_sum : ∀ y : CoordinateSpace (n + n),
        gaussianKernel n y * ‖y‖ ^ 2 =
          ∑ k : Fin (n + n), gaussianKernel n y * (y k * y k) := fun y ↦ by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hint_k : ∀ k : Fin (n + n),
        Integrable (fun y : CoordinateSpace (n + n) ↦
          gaussianKernel n y * (y k * y k)) := fun k ↦ by
      refine (integrable_one_add_norm_pow_mul_gaussianKernel n 2).mono'
        (((continuous_gaussianKernel n).mul
          ((PiLp.continuous_apply 2 _ k).mul (PiLp.continuous_apply 2 _ k))).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg n y), ← sq,
        abs_of_nonneg (sq_nonneg _)]
      have hyk : |y k| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y k
      have hsq : (y k) ^ 2 ≤ (1 + ‖y‖) ^ 2 := by
        calc (y k) ^ 2 = |y k| ^ 2 := (sq_abs _).symm
          _ ≤ ‖y‖ ^ 2 := by gcongr
          _ ≤ (1 + ‖y‖) ^ 2 := by gcongr; linarith [norm_nonneg y]
      calc gaussianKernel n y * (y k) ^ 2
          ≤ gaussianKernel n y * (1 + ‖y‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (gaussianKernel_nonneg n y)
        _ = (1 + ‖y‖) ^ 2 * gaussianKernel n y := mul_comm _ _
    have hsum_eq : (2 * n : ℝ) *
        ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y i) =
        (n : ℝ) / (2 * π) := by
      calc (2 * n : ℝ) * ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y i)
          = ∑ _k : Fin (n + n),
              ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y i) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add]
            ring
        _ = ∑ k : Fin (n + n),
              ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y k * y k) :=
            Finset.sum_congr rfl fun k _ ↦ (heq_diag k).symm
        _ = ∫ y : CoordinateSpace (n + n),
              ∑ k : Fin (n + n), gaussianKernel n y * (y k * y k) :=
            (integral_finsetSum _ fun k _ ↦ hint_k k).symm
        _ = ∫ y : CoordinateSpace (n + n), gaussianKernel n y * ‖y‖ ^ 2 := by
            simp_rw [← hnorm_sum]
        _ = (n : ℝ) / (2 * π) := integral_gaussianKernel_mul_norm_sq n
    have hn_ne : (n : ℝ) ≠ 0 := by
      have hpos : 0 < n + n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hn : n ≠ 0 := by omega
      exact Nat.cast_ne_zero.mpr hn
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hn_ne, hpi] at hsum_eq ⊢
    linarith
  · simp only [hij, ↓reduceIte]
    let R := coordReflect (n + n) i
    have hmp : MeasurePreserving R volume volume := R.measurePreserving
    have hchg := hmp.integral_comp R.toHomeomorph.measurableEmbedding
      (g := fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * (y i * y j))
    have hneg : (fun y : CoordinateSpace (n + n) ↦
        gaussianKernel n (R y) * (R y i * R y j)) =
        fun y ↦ -(gaussianKernel n y * (y i * y j)) := by
      funext y
      have hgn : gaussianKernel n (R y) = gaussianKernel n y := by
        rw [gaussianKernel_eq, gaussianKernel_eq, LinearIsometryEquiv.norm_map]
      have hR_eval : ∀ k, R y k = if k = i then -y k else y k := fun _ ↦ rfl
      have hRi : R y i = -y i := by simp [hR_eval]
      have hRj : R y j = y j := by simp [hR_eval, Ne.symm hij]
      rw [hgn, hRi, hRj]; ring
    have hI : ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y j) =
        -(∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y j)) := by
      calc ∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y j)
          = ∫ y : CoordinateSpace (n + n), gaussianKernel n (R y) * (R y i * R y j) :=
            hchg.symm
        _ = ∫ y : CoordinateSpace (n + n), -(gaussianKernel n y * (y i * y j)) := by
            rw [hneg]
        _ = -(∫ y : CoordinateSpace (n + n), gaussianKernel n y * (y i * y j)) :=
            integral_neg _
    linarith

/-- Gaussian average of a continuous bilinear form `M (fun _ ↦ -y)` equals
`(4π)⁻¹` times its trace, so half the average is `(8π)⁻¹` times the trace. -/
theorem integral_gaussianKernel_mul_multilinear_two {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℝ) :
    (1 / 2 : ℝ) * ∫ y : CoordinateSpace (n + n), gaussianKernel n y * M (fun _ ↦ -y) =
      (8 * π)⁻¹ * ∑ i : Fin (n + n), M (fun _ ↦ EuclideanSpace.single i (1 : ℝ)) := by
  let e : Fin (n + n) → CoordinateSpace (n + n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hM_expand : ∀ y : CoordinateSpace (n + n),
      M (fun _ ↦ -y) =
        ∑ i : Fin (n + n), ∑ j : Fin (n + n), (y i * y j) * M ![e i, e j] := fun y ↦ by
    have hneg : M (fun _ ↦ -y) = M (fun _ ↦ y) := by
      have h1 : M (fun _ ↦ -y) = ((-1 : ℝ) ^ 2) • M (fun _ ↦ y) := by
        have hstep1 := M.map_smul_univ (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ y)
        simpa [Fin.prod_univ_two] using hstep1
      simpa using h1
    rw [hneg]
    have hy : y = ∑ i : Fin (n + n), y i • e i := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    have hpair : (fun _ : Fin 2 ↦ y) = ![y, y] := by
      ext k; fin_cases k <;> rfl
    rw [hpair]
    conv_lhs => rw [hy]
    have hstep0 : M ![∑ i : Fin (n + n), y i • e i, ∑ j : Fin (n + n), y j • e j] =
        ∑ i : Fin (n + n), y i * M ![e i, ∑ j : Fin (n + n), y j • e j] := by
      have hupd : ![∑ i : Fin (n + n), y i • e i, ∑ j : Fin (n + n), y j • e j] =
          Function.update ![0, ∑ j : Fin (n + n), y j • e j] 0
            (∑ i : Fin (n + n), y i • e i) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change M.toMultilinearMap _ = _
      rw [M.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change M _ = _
      rw [M.map_update_smul, smul_eq_mul]
      congr 2; ext k; fin_cases k <;> rfl
    rw [hstep0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep1 : M ![e i, ∑ j : Fin (n + n), y j • e j] =
        ∑ j : Fin (n + n), y j * M ![e i, e j] := by
      have hupd : ![e i, ∑ j : Fin (n + n), y j • e j] =
          Function.update ![e i, 0] 1 (∑ j : Fin (n + n), y j • e j) := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      change M.toMultilinearMap _ = _
      rw [M.toMultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change M _ = _
      rw [M.map_update_smul, smul_eq_mul]
      congr 2; ext k; fin_cases k <;> rfl
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : Fin (n + n),
      Integrable (fun y : CoordinateSpace (n + n) ↦
        (gaussianKernel n y * (y i * y j)) * M ![e i, e j]) := fun i j ↦ by
    refine ((integrable_one_add_norm_pow_mul_gaussianKernel n 2).mul_const
      (|M ![e i, e j]|)).mono'
      ((((continuous_gaussianKernel n).mul
        ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))).mul_const
          _).aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianKernel_nonneg n y), abs_mul]
    have hyi : |y i| ≤ 1 + ‖y‖ :=
      (by simpa using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans (by linarith)
    have hyj : |y j| ≤ 1 + ‖y‖ :=
      (by simpa using PiLp.norm_apply_le y j : |y j| ≤ ‖y‖).trans (by linarith)
    have hprod : |y i| * |y j| ≤ (1 + ‖y‖) ^ 2 := by
      rw [sq]; exact mul_le_mul hyi hyj (abs_nonneg _) (by positivity)
    calc gaussianKernel n y * (|y i| * |y j|) * |M ![e i, e j]|
        ≤ gaussianKernel n y * (1 + ‖y‖) ^ 2 * |M ![e i, e j]| := by
          gcongr; exact gaussianKernel_nonneg n y
      _ = (1 + ‖y‖) ^ 2 * gaussianKernel n y * |M ![e i, e j]| := by ring
  have hrew : (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * M (fun _ ↦ -y)) =
      fun y ↦ ∑ i : Fin (n + n), ∑ j : Fin (n + n),
        (gaussianKernel n y * (y i * y j)) * M ![e i, e j] := by
    funext y
    rw [hM_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hinner : ∀ i : Fin (n + n),
      ∫ y : CoordinateSpace (n + n),
          ∑ j : Fin (n + n), (gaussianKernel n y * (y i * y j)) * M ![e i, e j] =
        (4 * π)⁻¹ * M (fun _ ↦ e i) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [integral_mul_const, integral_gaussianKernel_mul_coord_mul]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 2; ext k; fin_cases k <;> rfl
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]; ring

end GaussianMoments

/-! ### Section 3: Iterated Derivatives Under a Dominated Bochner Integral -/

section DominatedIntegralDerivs

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {u : α → E → F}

theorem hasFDerivAt_integral_iteratedFDeriv {m : ℕ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ (m + 1) (u s))
    (hmeas₀ : ∀ x, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ m (u s) x) μ)
    (hmeas : ∀ x, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x) μ)
    {bound₀ bound : α → ℝ} (hb₀ : Integrable bound₀ μ) (hb : Integrable bound μ)
    (hub₀ : ∀ᵐ s ∂μ, ∀ x, ‖iteratedFDeriv ℝ m (u s) x‖ ≤ bound₀ s)
    (hub : ∀ᵐ s ∂μ, ∀ x, ‖iteratedFDeriv ℝ (m + 1) (u s) x‖ ≤ bound s)
    (x : E) :
    HasFDerivAt (fun x ↦ ∫ s, iteratedFDeriv ℝ m (u s) x ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        (∫ s, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ)) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
  have hcomm : e (∫ s, iteratedFDeriv ℝ (m + 1) (u s) x ∂μ) =
      ∫ s, e (iteratedFDeriv ℝ (m + 1) (u s) x) ∂μ := by
    have := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
      e.toLinearIsometry fun s ↦ iteratedFDeriv ℝ (m + 1) (u s) x
    exact this.symm
  rw [hcomm]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun y s ↦ e (iteratedFDeriv ℝ (m + 1) (u s) y)) Filter.univ_mem
    (Filter.Eventually.of_forall hmeas₀)
    (hb₀.mono' (hmeas₀ x) (hub₀.mono fun s hs ↦ hs x))
    (e.continuous.comp_aestronglyMeasurable (hmeas x)) ?_ hb ?_
  · filter_upwards [hub] with s hs y _
    rw [LinearIsometryEquiv.norm_map]
    exact hs y
  · filter_upwards [hu] with s hs y _
    exact (hs.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) y).hasFDerivAt

omit [CompleteSpace F] in
theorem continuous_integral_iteratedFDeriv {k : ℕ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ k (u s))
    (hmeas : ∀ x, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) μ)
    {bound : α → ℝ} (hb : Integrable bound μ)
    (hub : ∀ᵐ s ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound s) :
    Continuous fun x ↦ ∫ s, iteratedFDeriv ℝ k (u s) x ∂μ := by
  refine continuous_of_dominated hmeas (fun x ↦ ?_) hb ?_
  · filter_upwards [hub] with s hs using hs x
  · filter_upwards [hu] with s hs using hs.continuous_iteratedFDeriv le_rfl

theorem iteratedFDeriv_integral {N : ℕ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) μ)
    {bound : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (bound k) μ)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s)
    {k : ℕ} (hk : k ≤ N) :
    iteratedFDeriv ℝ k (fun x ↦ ∫ s, u s x ∂μ) =
      fun x ↦ ∫ s, iteratedFDeriv ℝ k (u s) x ∂μ := by
  induction k with
  | zero =>
    funext x
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm _).symm
  | succ k ih =>
    funext x
    have hu' : ∀ᵐ s ∂μ, ContDiff ℝ (k + 1) (u s) :=
      hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih (by omega),
      (hasFDerivAt_integral_iteratedFDeriv hu' (hmeas k (by omega)) (hmeas (k + 1) hk)
        (hb k (by omega)) (hb (k + 1) hk) (hub k (by omega)) (hub (k + 1) hk) x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

theorem contDiff_integral {N : ℕ}
    (hu : ∀ᵐ s ∂μ, ContDiff ℝ N (u s))
    (hmeas : ∀ k ≤ N, ∀ x, AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (u s) x) μ)
    {bound : ℕ → α → ℝ} (hb : ∀ k ≤ N, Integrable (bound k) μ)
    (hub : ∀ k ≤ N, ∀ᵐ s ∂μ, ∀ x, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ bound k s) :
    ContDiff ℝ N fun x ↦ ∫ s, u s x ∂μ := by
  refine contDiff_iff_continuous_differentiable.2 ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hk' : k ≤ N := by exact_mod_cast hk
    rw [iteratedFDeriv_integral hu hmeas hb hub hk']
    exact continuous_integral_iteratedFDeriv
      (hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk')) (hmeas k hk') (hb k hk') (hub k hk')
  · have hk' : k + 1 ≤ N := by exact_mod_cast Order.add_one_le_of_lt hk
    rw [iteratedFDeriv_integral hu hmeas hb hub (by omega)]
    exact fun x ↦ (hasFDerivAt_integral_iteratedFDeriv
      (hu.mono fun s hs ↦ hs.of_le (by exact_mod_cast hk')) (hmeas k (by omega))
      (hmeas (k + 1) hk') (hb k (by omega)) (hb (k + 1) hk') (hub k (by omega)) (hub (k + 1) hk')
      x).differentiableAt

end DominatedIntegralDerivs

/-! ### Section 4: Gaussian Taylor Remainder Smoothness and Derivative Bounds -/

section GaussianTaylorRemainder

/-- Integral form of the order-`(p + 1)` Taylor remainder of `f` averaged against
`gaussianKernel n`. -/
noncomputable def gaussTaylorRem {n : ℕ} (p : ℕ) (f : CoordinateSpace (n + n) → ℝ)
    (x : CoordinateSpace (n + n)) : ℝ :=
  ∫ y : CoordinateSpace (n + n),
    gaussianKernel n y * ((p ! : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y))

/-- Smoothness and uniform `C^N` derivative bounds for `gaussTaylorRem p f`. -/
theorem contDiff_and_norm_iteratedFDeriv_gaussTaylorRem_le {n : ℕ} (p N : ℕ)
    {f : CoordinateSpace (n + n) → ℝ} (hf : ContDiff ℝ ((N + (p + 1) : ℕ) : ℕ∞) f)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ (k + (p + 1)) f z‖ ≤ B) :
    ContDiff ℝ (N : ℕ∞) (gaussTaylorRem p f) ∧
      ∀ k ≤ N, ∀ x,
        ‖iteratedFDeriv ℝ k (gaussTaylorRem p f) x‖ ≤
          ((p ! : ℝ)⁻¹ * ∫ y : CoordinateSpace (n + n),
            (1 + ‖y‖) ^ (p + 1) * gaussianKernel n y) * B := by
  let I : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℝ := fun y x ↦
    ∫ t in (0 : ℝ)..1,
      (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)
  have hI_prop : ∀ y : CoordinateSpace (n + n),
      ContDiff ℝ (N : ℕ∞) (I y) ∧
      (∀ k ≤ N, ∀ x,
        iteratedFDeriv ℝ k (I y) x =
          ∫ t in (0 : ℝ)..1,
            iteratedFDeriv ℝ k (fun z ↦ (1 - t) ^ p *
              iteratedFDeriv ℝ (p + 1) f (z + t • (-y)) (fun _ ↦ -y)) x) ∧
      (∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (I y) x‖ ≤ ‖y‖ ^ (p + 1) * B) := fun y ↦ by
    let u : ℝ → CoordinateSpace (n + n) → ℝ := fun t z ↦
      (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (z + t • (-y)) (fun _ ↦ -y)
    have hu_cd : ∀ t : ℝ, ContDiff ℝ (N : ℕ∞) (u t) := fun t ↦ by
      have hd : ContDiff ℝ (N : ℕ∞) (iteratedFDeriv ℝ (p + 1) f) :=
        hf.iteratedFDeriv_right (by norm_cast)
      exact contDiff_const.mul
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ
          (fun _ ↦ -y)).contDiff.comp (hd.comp (contDiff_id.add contDiff_const)))
    have hdu_bd : ∀ k ≤ N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z,
        ‖iteratedFDeriv ℝ k (u t) z‖ ≤ ‖y‖ ^ (p + 1) * B := fun k hk t ht z ↦ by
      have hsm : iteratedFDeriv ℝ k (u t) z =
          (1 - t) ^ p •
            iteratedFDeriv ℝ k
              (fun w ↦ iteratedFDeriv ℝ (p + 1) f (w + t • (-y)) (fun _ ↦ -y)) z := by
        simpa [u, smul_eq_mul] using
          (iteratedFDeriv_const_smul_apply' (a := (1 - t) ^ p)
            (f := fun w ↦ iteratedFDeriv ℝ (p + 1) f (w + t • (-y)) (fun _ ↦ -y))
            (by
              have hd : ContDiff ℝ (N : ℕ∞) (iteratedFDeriv ℝ (p + 1) f) :=
                hf.iteratedFDeriv_right (by norm_cast)
              exact ((ContinuousMultilinearMap.apply ℝ
                (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ
                (fun _ ↦ -y)).contDiff.comp
                (hd.comp (contDiff_id.add contDiff_const))).contDiffAt.of_le
                (by exact_mod_cast hk)))
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) p)]
      have h1t : (1 - t) ^ p ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      have hhf : ContDiff ℝ ((k + (p + 1) : ℕ) : ℕ∞) f := hf.of_le (by norm_cast; omega)
      have hbd := norm_iteratedFDeriv_apply_const_le hhf (-y) (t • (-y)) z
      rw [norm_neg] at hbd
      calc (1 - t) ^ p *
              ‖iteratedFDeriv ℝ k
                (fun w ↦ iteratedFDeriv ℝ (p + 1) f (w + t • (-y)) (fun _ ↦ -y)) z‖
          ≤ 1 * (‖y‖ ^ (p + 1) * ‖iteratedFDeriv ℝ (k + (p + 1)) f (z + t • (-y))‖) :=
            mul_le_mul h1t hbd (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖y‖ ^ (p + 1) * B) := by gcongr; exact hB k hk _
        _ = ‖y‖ ^ (p + 1) * B := one_mul _
    have hdu_meas : ∀ k ≤ N, ∀ x,
        AEStronglyMeasurable (fun t : ℝ ↦ iteratedFDeriv ℝ k (u t) x)
          (volume.restrict (Set.uIoc 0 1)) := fun k hk x ↦ by
      have hcont : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ k (u t) x) := by
        let L : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ →L[ℝ]
            ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ
            (fun _ ↦ -y)
        have hEq : (fun t : ℝ ↦ iteratedFDeriv ℝ k (u t) x) =
            fun t ↦ (1 - t) ^ p •
              L.compContinuousMultilinearMap
                (iteratedFDeriv ℝ k (iteratedFDeriv ℝ (p + 1) f) (x + t • (-y))) := by
          funext t
          have hdm : ContDiff ℝ (k : ℕ∞) (iteratedFDeriv ℝ (p + 1) f) :=
            hf.iteratedFDeriv_right (by norm_cast; omega)
          let g := fun w : CoordinateSpace (n + n) ↦
            iteratedFDeriv ℝ (p + 1) f (w + t • (-y))
          have hg_cd : ContDiff ℝ (k : ℕ∞) g := hdm.comp (contDiff_id.add contDiff_const)
          have hsm : iteratedFDeriv ℝ k (u t) x =
              (1 - t) ^ p • iteratedFDeriv ℝ k (L ∘ g) x := by
            simpa [u, L, g, smul_eq_mul] using
              (iteratedFDeriv_const_smul_apply' (a := (1 - t) ^ p) (f := L ∘ g)
                (L.contDiff.comp hg_cd).contDiffAt)
          rw [hsm, L.iteratedFDeriv_comp_left hg_cd.contDiffAt le_rfl]
          dsimp only [g]
          rw [iteratedFDeriv_comp_add_right]
        rw [hEq]
        have hdm : ContDiff ℝ (k : ℕ∞) (iteratedFDeriv ℝ (p + 1) f) :=
          hf.iteratedFDeriv_right (by norm_cast; omega)
        have hcomp_cont : Continuous
            (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ CoordinateSpace (n + n))
              (ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ) ↦
              L.compContinuousMultilinearMap M) :=
          (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
            (fun _ : Fin k ↦ CoordinateSpace (n + n))
            (ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ)
            ℝ L).continuous
        exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ p).smul
          (hcomp_cont.comp ((hdm.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)))
      exact hcont.aestronglyMeasurable
    have hcd := TauCeti.contDiff_intervalIntegral (u := u) (N := N) (a := 0) (b := 1)
      (.of_forall hu_cd) hdu_meas (bound := fun _ _ ↦ ‖y‖ ^ (p + 1) * B)
      (fun _ _ ↦ intervalIntegrable_const)
      (fun k hk ↦ by
        rw [ae_restrict_iff' measurableSet_uIoc]
        refine .of_forall fun t ht z ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hdu_bd k hk t ⟨ht.1.le, ht.2⟩ z)
    have hid : ∀ k ≤ N, ∀ x,
        iteratedFDeriv ℝ k (I y) x = ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (u t) x :=
      fun k hk x ↦ congrFun (TauCeti.iteratedFDeriv_intervalIntegral (u := u) (N := N)
        (a := 0) (b := 1) (.of_forall hu_cd) hdu_meas (bound := fun _ _ ↦ ‖y‖ ^ (p + 1) * B)
        (fun _ _ ↦ intervalIntegrable_const)
        (fun j hj ↦ by
          rw [ae_restrict_iff' measurableSet_uIoc]
          refine .of_forall fun t ht z ↦ ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hdu_bd j hj t ⟨ht.1.le, ht.2⟩ z) hk) x
    refine ⟨hcd, hid, fun k hk x ↦ ?_⟩
    rw [hid k hk x]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ‖y‖ ^ (p + 1) * B) (fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hdu_bd k hk t ⟨ht.1.le, ht.2⟩ x)
    simpa [sub_zero, abs_of_nonneg zero_le_one] using hle
  let v : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℝ :=
    fun y x ↦ (gaussianKernel n y * (p ! : ℝ)⁻¹) * I y x
  have hv_cd : ∀ y, ContDiff ℝ (N : ℕ∞) (v y) := fun y ↦ contDiff_const.mul (hI_prop y).1
  have hv_deriv : ∀ k ≤ N, ∀ y x,
      iteratedFDeriv ℝ k (v y) x =
        (gaussianKernel n y * (p ! : ℝ)⁻¹) • iteratedFDeriv ℝ k (I y) x := fun k hk y x ↦ by
    simpa [v, smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply' (a := gaussianKernel n y * (p ! : ℝ)⁻¹)
        (f := I y) ((hI_prop y).1.contDiffAt.of_le (by exact_mod_cast hk)))
  have hv_bd : ∀ k ≤ N, ∀ y x,
      ‖iteratedFDeriv ℝ k (v y) x‖ ≤
        ((p ! : ℝ)⁻¹ * B) * ((1 + ‖y‖) ^ (p + 1) * gaussianKernel n y) := fun k hk y x ↦ by
    rw [hv_deriv k hk y x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (gaussianKernel_nonneg n y) (by positivity))]
    have hyn : ‖y‖ ^ (p + 1) ≤ (1 + ‖y‖) ^ (p + 1) :=
      pow_le_pow_left₀ (norm_nonneg y) (by linarith) _
    calc gaussianKernel n y * (p ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k (I y) x‖
        ≤ gaussianKernel n y * (p ! : ℝ)⁻¹ * (‖y‖ ^ (p + 1) * B) :=
          mul_le_mul_of_nonneg_left ((hI_prop y).2.2 k hk x)
            (mul_nonneg (gaussianKernel_nonneg n y) (by positivity))
      _ ≤ gaussianKernel n y * (p ! : ℝ)⁻¹ * ((1 + ‖y‖) ^ (p + 1) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyn hB0)
            (mul_nonneg (gaussianKernel_nonneg n y) (by positivity))
      _ = ((p ! : ℝ)⁻¹ * B) * ((1 + ‖y‖) ^ (p + 1) * gaussianKernel n y) := by ring
  have hv_meas : ∀ k ≤ N, ∀ x,
      AEStronglyMeasurable (fun y : CoordinateSpace (n + n) ↦
        iteratedFDeriv ℝ k (v y) x) volume := fun k hk x ↦ by
    have hI_cont : Continuous (fun y : CoordinateSpace (n + n) ↦
        iteratedFDeriv ℝ k (I y) x) := by
      have hdm : ContDiff ℝ (k : ℕ∞) (iteratedFDeriv ℝ (p + 1) f) :=
        hf.iteratedFDeriv_right (by norm_cast; omega)
      have hEq : (fun y : CoordinateSpace (n + n) ↦ iteratedFDeriv ℝ k (I y) x) =
          fun y ↦ ∫ t in (0 : ℝ)..1,
            (1 - t) ^ p •
              (ContinuousMultilinearMap.apply ℝ
                (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y)
              ).compContinuousMultilinearMap
                (iteratedFDeriv ℝ k (iteratedFDeriv ℝ (p + 1) f) (x + t • (-y))) := by
        funext y
        rw [(hI_prop y).2.1 k hk x]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        let L := ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y)
        let g := fun z : CoordinateSpace (n + n) ↦
          iteratedFDeriv ℝ (p + 1) f (z + t • (-y))
        have hg_cd : ContDiff ℝ (k : ℕ∞) g := hdm.comp (contDiff_id.add contDiff_const)
        have hsm : iteratedFDeriv ℝ k (fun z ↦
            (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (z + t • (-y)) (fun _ ↦ -y)) x =
            (1 - t) ^ p • iteratedFDeriv ℝ k (L ∘ g) x := by
          simpa [L, g, smul_eq_mul] using
            (iteratedFDeriv_const_smul_apply' (a := (1 - t) ^ p) (f := L ∘ g)
              (L.contDiff.comp hg_cd).contDiffAt)
        rw [hsm, L.iteratedFDeriv_comp_left hg_cd.contDiffAt le_rfl]
        dsimp only [g]
        rw [iteratedFDeriv_comp_add_right]
      rw [hEq]
      -- Continuity of the interval integral in `y` via `continuous_of_dominated_interval`
      have hjoint : Continuous (fun q : CoordinateSpace (n + n) × ℝ ↦
          (1 - q.2) ^ p •
            (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -q.1)
            ).compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (iteratedFDeriv ℝ (p + 1) f) (x + q.2 • (-q.1)))) := by
        let compL := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin k ↦ CoordinateSpace (n + n))
          (ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ) ℝ
        have hL_cont : Continuous (fun y : CoordinateSpace (n + n) ↦
            compL (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y))) := by
          have h1 : Continuous (fun y : CoordinateSpace (n + n) ↦
              ContinuousMultilinearMap.apply ℝ
                (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y)) := by
            rw [Metric.continuous_iff]
            intro y₀ ε hε
            have hM₀_pos : 0 < (p + 1 : ℝ) * (‖y₀‖ + 1) ^ p := by positivity
            refine ⟨min 1 (ε / (2 * ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p))),
              lt_min one_pos (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
            rw [dist_eq_norm] at hy ⊢
            have hy1 : ‖y - y₀‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
            have hy2 : ‖y - y₀‖ < ε / (2 * ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p)) :=
              lt_of_lt_of_le hy (min_le_right _ _)
            have hny : ‖y‖ ≤ ‖y₀‖ + 1 := by
              have htri : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by
                calc ‖y‖ = ‖(y - y₀) + y₀‖ := by congr 1; abel
                  _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
              linarith
            have hop : ‖ContinuousMultilinearMap.apply ℝ
                (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y) -
              ContinuousMultilinearMap.apply ℝ
                (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y₀)‖ ≤
                ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p) * ‖y - y₀‖ := by
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦ ?_
              simp only [sub_apply, ContinuousMultilinearMap.apply_apply]
              have hdiff := M.norm_image_sub_le (fun _ : Fin (p + 1) ↦ -y)
                (fun _ : Fin (p + 1) ↦ -y₀)
              have hm1 : ‖(fun _ : Fin (p + 1) ↦ -y)‖ ≤ ‖y₀‖ + 1 :=
                (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ by rw [norm_neg]; exact hny
              have hm2 : ‖(fun _ : Fin (p + 1) ↦ -y₀)‖ ≤ ‖y₀‖ + 1 :=
                (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ by rw [norm_neg]; linarith
              have hmd : ‖(fun _ : Fin (p + 1) ↦ -y) - (fun _ : Fin (p + 1) ↦ -y₀)‖ ≤ ‖y - y₀‖ :=
                (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ ↦ by
                  simp only [Pi.sub_apply]
                  rw [show -y - (-y₀) = -(y - y₀) by abel, norm_neg]
              have hmax : max ‖(fun _ : Fin (p + 1) ↦ -y)‖ ‖(fun _ : Fin (p + 1) ↦ -y₀)‖ ≤
                  ‖y₀‖ + 1 := max_le hm1 hm2
              calc ‖M (fun _ ↦ -y) - M (fun _ ↦ -y₀)‖
                  ≤ ‖M‖ * ↑(Fintype.card (Fin (p + 1))) *
                      max ‖(fun _ : Fin (p + 1) ↦ -y)‖ ‖(fun _ : Fin (p + 1) ↦ -y₀)‖ ^
                        (Fintype.card (Fin (p + 1)) - 1) *
                      ‖(fun _ : Fin (p + 1) ↦ -y) - (fun _ : Fin (p + 1) ↦ -y₀)‖ := hdiff
                _ ≤ ‖M‖ * (p + 1 : ℝ) * (‖y₀‖ + 1) ^ p * ‖y - y₀‖ := by
                    simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                    have hpow : max ‖(fun _ : Fin (p + 1) ↦ -y)‖
                        ‖(fun _ : Fin (p + 1) ↦ -y₀)‖ ^ p ≤ (‖y₀‖ + 1) ^ p :=
                      pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hmax p
                    exact mul_le_mul
                      (mul_le_mul_of_nonneg_left hpow (by positivity))
                      hmd (norm_nonneg _) (by positivity)
                _ = ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p) * ‖y - y₀‖ * ‖M‖ := by ring
            calc ‖ContinuousMultilinearMap.apply ℝ
                    (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y) -
                  ContinuousMultilinearMap.apply ℝ
                    (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -y₀)‖
                ≤ ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p) * ‖y - y₀‖ := hop
              _ < ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p) *
                    (ε / (2 * ((p + 1 : ℝ) * (‖y₀‖ + 1) ^ p))) :=
                  mul_lt_mul_of_pos_left hy2 hM₀_pos
              _ = ε / 2 := by field_simp [hM₀_pos.ne']
              _ < ε := half_lt_self hε
          exact compL.continuous.comp h1
        have hcomp : Continuous (fun q : CoordinateSpace (n + n) × ℝ ↦
            (compL (ContinuousMultilinearMap.apply ℝ
              (fun _ : Fin (p + 1) ↦ CoordinateSpace (n + n)) ℝ (fun _ ↦ -q.1)))
              (iteratedFDeriv ℝ k (iteratedFDeriv ℝ (p + 1) f) (x + q.2 • (-q.1)))) :=
          isBoundedBilinearMap_apply.continuous.comp
            ((hL_cont.comp continuous_fst).prodMk
              ((hdm.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)))
        exact (by fun_prop : Continuous fun q : CoordinateSpace (n + n) × ℝ ↦ (1 - q.2) ^ p).smul
          hcomp
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
    have hveq : (fun y : CoordinateSpace (n + n) ↦ iteratedFDeriv ℝ k (v y) x) =
        fun y ↦ (gaussianKernel n y * (p ! : ℝ)⁻¹) • iteratedFDeriv ℝ k (I y) x :=
      funext fun y ↦ hv_deriv k hk y x
    rw [hveq]
    exact (((continuous_gaussianKernel n).mul continuous_const).smul hI_cont).aestronglyMeasurable
  have hb_int : ∀ k ≤ N, Integrable (fun y : CoordinateSpace (n + n) ↦
      ((p ! : ℝ)⁻¹ * B) * ((1 + ‖y‖) ^ (p + 1) * gaussianKernel n y)) volume := fun _ _ ↦
    (integrable_one_add_norm_pow_mul_gaussianKernel n (p + 1)).const_mul _
  have hrew : gaussTaylorRem p f = fun x ↦ ∫ y : CoordinateSpace (n + n), v y x := by
    funext x; unfold gaussTaylorRem; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [v, I]; ring
  rw [hrew]
  refine ⟨contDiff_integral (.of_forall hv_cd) hv_meas hb_int
    (fun k hk ↦ .of_forall fun y x ↦ hv_bd k hk y x), fun k hk x ↦ ?_⟩
  rw [congrFun (iteratedFDeriv_integral (.of_forall hv_cd) hv_meas hb_int
    (fun j hj ↦ .of_forall fun y z ↦ hv_bd j hj y z) hk) x]
  calc ‖∫ y : CoordinateSpace (n + n), iteratedFDeriv ℝ k (v y) x‖
      ≤ ∫ y : CoordinateSpace (n + n), ‖iteratedFDeriv ℝ k (v y) x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : CoordinateSpace (n + n),
          ((p ! : ℝ)⁻¹ * B) * ((1 + ‖y‖) ^ (p + 1) * gaussianKernel n y) := by
        refine integral_mono
          ((hb_int k hk).mono' (hv_meas k hk x) (.of_forall fun y ↦ hv_bd k hk y x)).norm
          (hb_int k hk) (fun y ↦ hv_bd k hk y x)
    _ = ((p ! : ℝ)⁻¹ * ∫ y : CoordinateSpace (n + n),
          (1 + ‖y‖) ^ (p + 1) * gaussianKernel n y) * B := by
        rw [integral_const_mul]; ring

private theorem integrable_gaussianKernel_mul_iteratedFDeriv {n : ℕ} (k : ℕ)
    (f : CoordinateSpace (n + n) → ℝ) (x : CoordinateSpace (n + n)) :
    Integrable (fun y : CoordinateSpace (n + n) ↦
      gaussianKernel n y * iteratedFDeriv ℝ k f x (fun _ ↦ -y)) volume := by
  refine ((integrable_one_add_norm_pow_mul_gaussianKernel n k).mul_const
    ‖iteratedFDeriv ℝ k f x‖).mono'
    ((continuous_gaussianKernel n).mul
      ((iteratedFDeriv ℝ k f x).cont.comp
        (continuous_pi fun _ ↦ continuous_neg))).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg n y), ← Real.norm_eq_abs]
  have hk : ‖iteratedFDeriv ℝ k f x (fun _ ↦ -y)‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * ‖y‖ ^ k := by
    simpa [norm_neg] using (iteratedFDeriv ℝ k f x).le_opNorm (fun _ : Fin k ↦ -y)
  calc gaussianKernel n y * ‖iteratedFDeriv ℝ k f x (fun _ ↦ -y)‖
      ≤ gaussianKernel n y * (‖iteratedFDeriv ℝ k f x‖ * (1 + ‖y‖) ^ k) := by
        refine mul_le_mul_of_nonneg_left (hk.trans ?_) (gaussianKernel_nonneg n y)
        gcongr; linarith
    _ = (1 + ‖y‖) ^ k * gaussianKernel n y * ‖iteratedFDeriv ℝ k f x‖ := by ring

private theorem integrable_gaussTaylorRem_integrand {n : ℕ} (p : ℕ)
    {f : CoordinateSpace (n + n) → ℝ} (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞) f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, ‖iteratedFDeriv ℝ (p + 1) f z‖ ≤ B)
    (x : CoordinateSpace (n + n)) :
    Integrable (fun y : CoordinateSpace (n + n) ↦
      gaussianKernel n y * ((p ! : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y))) volume := by
  have hcontI : Continuous (fun y : CoordinateSpace (n + n) ↦
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have h1 : Continuous (fun q : CoordinateSpace (n + n) × ℝ ↦
        iteratedFDeriv ℝ (p + 1) f (x + q.2 • (-q.1))) :=
      (hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)
    have h2 : Continuous (fun q : CoordinateSpace (n + n) × ℝ ↦
        (iteratedFDeriv ℝ (p + 1) f (x + q.2 • (-q.1))) (fun _ ↦ -q.1)) :=
      continuous_eval.comp (h1.prodMk (continuous_pi fun _ ↦ continuous_fst.neg))
    exact (by fun_prop : Continuous fun q : CoordinateSpace (n + n) × ℝ ↦ (1 - q.2) ^ p).mul h2
  refine ((integrable_one_add_norm_pow_mul_gaussianKernel n (p + 1)).mul_const
    ((p ! : ℝ)⁻¹ * B)).mono'
    ((continuous_gaussianKernel n).mul (continuous_const.mul hcontI)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg n y), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p ! : ℝ)⁻¹), ← Real.norm_eq_abs]
  have hI_le : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖ ≤
      B * ‖y‖ ^ (p + 1) := by
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖ ≤
          B * ‖y‖ ^ (p + 1) := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) p),
        ← Real.norm_eq_abs]
      have h1t : (1 - t) ^ p ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
      have hmult : ‖iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖ ≤
          B * ‖y‖ ^ (p + 1) := by
        calc ‖iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖
            ≤ ‖iteratedFDeriv ℝ (p + 1) f (x + t • (-y))‖ * ‖y‖ ^ (p + 1) := by
              simpa [norm_neg] using
                (iteratedFDeriv ℝ (p + 1) f (x + t • (-y))).le_opNorm (fun _ : Fin (p + 1) ↦ -y)
          _ ≤ B * ‖y‖ ^ (p + 1) := mul_le_mul_of_nonneg_right (hB _) (by positivity)
      calc (1 - t) ^ p * ‖iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖
          ≤ 1 * (B * ‖y‖ ^ (p + 1)) := mul_le_mul h1t hmult (norm_nonneg _) zero_le_one
        _ = B * ‖y‖ ^ (p + 1) := one_mul _
    simpa [sub_zero, abs_of_nonneg zero_le_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc gaussianKernel n y * ((p ! : ℝ)⁻¹ *
          ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) f (x + t • (-y)) (fun _ ↦ -y)‖)
      ≤ gaussianKernel n y * ((p ! : ℝ)⁻¹ * (B * (1 + ‖y‖) ^ (p + 1))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hI_le.trans ?_) (by positivity))
          (gaussianKernel_nonneg n y)
        gcongr; linarith
    _ = (1 + ‖y‖) ^ (p + 1) * gaussianKernel n y * ((p ! : ℝ)⁻¹ * B) := by ring

/-- Order-2 Taylor identity: `(G_n * f)(x) - f(x) = gaussTaylorRem 1 f x`. -/
theorem gaussianConvolve_sub_eq_gaussTaylorRem_one {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf : ContDiff ℝ (2 : ℕ∞) f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B) (x : CoordinateSpace (n + n)) :
    gaussianConvolve f x - f x = gaussTaylorRem 1 f x := by
  rw [gaussianConvolve_eq_sub]
  have hpt : ∀ y : CoordinateSpace (n + n),
      gaussianKernel n y * f (x - y) =
        gaussianKernel n y * f x +
        gaussianKernel n y * (iteratedFDeriv ℝ 1 f x (fun _ ↦ -y)) +
        gaussianKernel n y * (((1 : ℕ)! : ℝ)⁻¹ *
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ 1 * iteratedFDeriv ℝ 2 f (x + t • (-y)) (fun _ ↦ -y)) := fun y ↦ by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := f) (x := x) (y := -y)
      (fun _ _ ↦ hf.contDiffAt)
    rw [sub_eq_add_neg, ht]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      iteratedFDeriv_zero_apply, smul_eq_mul]
    ring
  have hint0 : Integrable (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * f x) :=
    (integrable_gaussianKernel n).mul_const (f x)
  have hint1 := integrable_gaussianKernel_mul_iteratedFDeriv 1 f x
  have hintR := integrable_gaussTaylorRem_integrand 1 hf hB0 hB x
  have hodd1 : ∫ y : CoordinateSpace (n + n),
      gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y) = 0 := by
    refine integral_gaussianKernel_mul_odd fun y ↦ ?_
    have h := (iteratedFDeriv ℝ 1 f x).map_smul_univ (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ ↦ -y)
    simp only [neg_smul, one_smul, neg_neg, Fin.prod_univ_one, smul_eq_mul] at h ⊢
    linarith
  have hcongr : ∫ y : CoordinateSpace (n + n), gaussianKernel n y * f (x - y) =
      (∫ y : CoordinateSpace (n + n), gaussianKernel n y * f x) +
      (∫ y : CoordinateSpace (n + n),
        gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y)) +
      gaussTaylorRem 1 f x := by
    simp_rw [hpt]
    rw [integral_add (f := fun y ↦ gaussianKernel n y * f x +
          gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y))
        (hint0.add hint1) hintR,
      integral_add (f := fun y ↦ gaussianKernel n y * f x) hint0 hint1]
    rfl
  rw [hcongr, integral_mul_const, integral_gaussianKernel, one_mul, hodd1, add_zero]
  ring

/-- Order-4 Taylor identity:
`(G_n * f)(x) - f(x) - (8π)⁻¹ Δ f(x) = gaussTaylorRem 3 f x`. -/
theorem gaussianConvolve_sub_laplacian_eq_gaussTaylorRem_three {n : ℕ}
    {f : CoordinateSpace (n + n) → ℝ} (hf : ContDiff ℝ (4 : ℕ∞) f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖iteratedFDeriv ℝ 4 f z‖ ≤ B) (x : CoordinateSpace (n + n)) :
    gaussianConvolve f x - f x - (8 * π)⁻¹ * phaseLaplacian f x = gaussTaylorRem 3 f x := by
  rw [gaussianConvolve_eq_sub]
  have hpt : ∀ y : CoordinateSpace (n + n),
      gaussianKernel n y * f (x - y) =
        (gaussianKernel n y * f x +
          gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y)) +
        ((1 / 2 : ℝ) * (gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y)) +
          (1 / 6 : ℝ) * (gaussianKernel n y * iteratedFDeriv ℝ 3 f x (fun _ ↦ -y))) +
        gaussianKernel n y * (((3 : ℕ)! : ℝ)⁻¹ *
          ∫ t in (0 : ℝ)..1,
            (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f (x + t • (-y)) (fun _ ↦ -y)) := fun y ↦ by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3) (f := f) (x := x) (y := -y)
      (fun _ _ ↦ hf.contDiffAt)
    rw [sub_eq_add_neg, ht]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      iteratedFDeriv_zero_apply, smul_eq_mul]
    norm_num
    ring
  have hint0 : Integrable (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * f x) :=
    (integrable_gaussianKernel n).mul_const (f x)
  have hint1 := integrable_gaussianKernel_mul_iteratedFDeriv 1 f x
  have hint2 := (integrable_gaussianKernel_mul_iteratedFDeriv 2 f x).const_mul (1 / 2 : ℝ)
  have hint3 := (integrable_gaussianKernel_mul_iteratedFDeriv 3 f x).const_mul (1 / 6 : ℝ)
  have hintR := integrable_gaussTaylorRem_integrand 3 hf hB0 hB x
  have hodd1 : ∫ y : CoordinateSpace (n + n),
      gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y) = 0 := by
    refine integral_gaussianKernel_mul_odd fun y ↦ ?_
    have h := (iteratedFDeriv ℝ 1 f x).map_smul_univ (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ ↦ -y)
    simp only [neg_smul, one_smul, neg_neg, Fin.prod_univ_one, smul_eq_mul] at h ⊢
    linarith
  have hodd3 : ∫ y : CoordinateSpace (n + n),
      gaussianKernel n y * iteratedFDeriv ℝ 3 f x (fun _ ↦ -y) = 0 := by
    refine integral_gaussianKernel_mul_odd fun y ↦ ?_
    have h := (iteratedFDeriv ℝ 3 f x).map_smul_univ (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ -y)
    simp only [neg_smul, one_smul, neg_neg, Fin.prod_univ_three, smul_eq_mul] at h ⊢
    linarith
  have hquad2 : (1 / 2 : ℝ) * ∫ y : CoordinateSpace (n + n),
      gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y) =
      (8 * π)⁻¹ * phaseLaplacian f x :=
    integral_gaussianKernel_mul_multilinear_two (iteratedFDeriv ℝ 2 f x)
  have hcongr : ∫ y : CoordinateSpace (n + n), gaussianKernel n y * f (x - y) =
      ((∫ y : CoordinateSpace (n + n), gaussianKernel n y * f x) +
        (∫ y : CoordinateSpace (n + n),
          gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y))) +
      ((1 / 2 : ℝ) * (∫ y : CoordinateSpace (n + n),
          gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y)) +
        (1 / 6 : ℝ) * (∫ y : CoordinateSpace (n + n),
          gaussianKernel n y * iteratedFDeriv ℝ 3 f x (fun _ ↦ -y))) +
      gaussTaylorRem 3 f x := by
    simp_rw [hpt]
    rw [integral_add
        (f := fun y ↦ (gaussianKernel n y * f x +
            gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y)) +
          ((1 / 2 : ℝ) * (gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y)) +
            (1 / 6 : ℝ) * (gaussianKernel n y * iteratedFDeriv ℝ 3 f x (fun _ ↦ -y))))
        ((hint0.add hint1).add (hint2.add hint3)) hintR,
      integral_add
        (f := fun y ↦ gaussianKernel n y * f x +
          gaussianKernel n y * iteratedFDeriv ℝ 1 f x (fun _ ↦ -y))
        (g := fun y ↦ (1 / 2 : ℝ) *
            (gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y)) +
          (1 / 6 : ℝ) * (gaussianKernel n y * iteratedFDeriv ℝ 3 f x (fun _ ↦ -y)))
        (hint0.add hint1) (hint2.add hint3),
      integral_add (f := fun y ↦ gaussianKernel n y * f x) hint0 hint1,
      integral_add (f := fun y ↦ (1 / 2 : ℝ) *
          (gaussianKernel n y * iteratedFDeriv ℝ 2 f x (fun _ ↦ -y)))
        hint2 hint3,
      integral_const_mul, integral_const_mul]
    rfl
  rw [hcongr, integral_mul_const, integral_gaussianKernel, one_mul, hodd1, hquad2, hodd3]
  ring

end GaussianTaylorRemainder

/-! ### Section 5: Order-2 and Order-4 Anti-Wick Lower Bounds -/

section AntiWickLowerBounds

private theorem quadHalf_sub_of_poly_bound {n : ℕ}
    {f g : CoordinateSpace (n + n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    {Cf Cg : ℝ} {Mf Mg : ℕ}
    (hf_bd : ∀ z, |f z| ≤ Cf * (1 + ‖z‖) ^ Mf)
    (hg_bd : ∀ z, |g z| ≤ Cg * (1 + ‖z‖) ^ Mg)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) (fun z ↦ ((f z - g z : ℝ) : ℂ)) u v =
      quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u v -
      quadTau (1 / 2) (fun z ↦ (g z : ℂ)) u v := by
  have hint : ∀ (h : CoordinateSpace (n + n) → ℝ) (Ch : ℝ) (Mh : ℕ),
      AEStronglyMeasurable h volume → (∀ z, |h z| ≤ Ch * (1 + ‖z‖) ^ Mh) →
      Integrable (fun z ↦ (h z : ℂ) * wignerTau (1 / 2) u v z) := fun h Ch Mh hm hb ↦ by
    refine ((integrable_one_add_norm_pow_mul_wignerTau (1 / 2) u v Mh).const_mul
      (max Ch 0)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul
        (continuous_wignerTau (1 / 2) u v).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |h z| * ‖wignerTau (1 / 2) u v z‖
        ≤ (max Ch 0 * (1 + ‖z‖) ^ Mh) * ‖wignerTau (1 / 2) u v z‖ := by
          refine mul_le_mul_of_nonneg_right ((hb z).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max Ch 0 * ((1 + ‖z‖) ^ Mh * ‖wignerTau (1 / 2) u v z‖) := by ring
  rw [quadTau_def, quadTau_def, quadTau_def]
  have hrew : (fun z : CoordinateSpace (n + n) ↦
      ((f z - g z : ℝ) : ℂ) * wignerTau (1 / 2) u v z) =
      fun z ↦ (f z : ℂ) * wignerTau (1 / 2) u v z - (g z : ℂ) * wignerTau (1 / 2) u v z := by
    funext z; push_cast; ring
  rw [hrew, integral_sub (hint f Cf Mf hf_meas hf_bd) (hint g Cg Mg hg_meas hg_bd)]

/-- **Order-2 Anti-Wick lower bound**: if `f : ℝ^{2n} → ℝ` is `C^{2n+3}`, nonnegative, and has
all derivatives of orders `2 ≤ k ≤ 2n + 3` bounded by `B`, then
`-(Re Q_{1/2}(f; u, u)) ≤ C_n · B · ‖u‖_{L²}²`. -/
theorem exists_antiWick_order2_lowerBound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : CoordinateSpace (n + n) → ℝ), ContDiff ℝ ((2 * n + 3 : ℕ) : ℕ∞) f →
      (∀ z, 0 ≤ f z) →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ k, 2 ≤ k → k ≤ 2 * n + 3 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        -(quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re ≤
          C * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨Ccv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 n
  set M1 : ℝ := ((1 : ℕ)! : ℝ)⁻¹ *
    ∫ y : CoordinateSpace (n + n), (1 + ‖y‖) ^ 2 * gaussianKernel n y
  have hM1_0 : 0 ≤ M1 := by
    refine mul_nonneg (by positivity) (integral_nonneg fun y ↦ ?_)
    exact mul_nonneg (by positivity) (gaussianKernel_nonneg n y)
  refine ⟨Ccv * M1, mul_nonneg hCcv0 hM1_0, fun f hf hnn B hB0 hB u ↦ ?_⟩
  have hf_cd : ContDiff ℝ (((2 * n + 1) + (1 + 1) : ℕ) : ℕ∞) f := by
    simpa [Nat.add_assoc] using hf
  have hrem := contDiff_and_norm_iteratedFDeriv_gaussTaylorRem_le 1 (2 * n + 1) hf_cd hB0
    (fun k hk z ↦ hB (k + 2) (by omega) (by omega) z)
  have hf_poly := exists_poly_bound_of_norm_iteratedFDeriv_le (m := 2)
    (hf.of_le (by norm_cast; omega)) hB0 (hB 2 le_rfl (by omega))
  obtain ⟨Cf, hCf0, hCf⟩ := hf_poly
  have hGeq : ∀ z, gaussianConvolve f z - f z = gaussTaylorRem 1 f z := fun z ↦
    gaussianConvolve_sub_eq_gaussTaylorRem_one (hf.of_le (by norm_cast; omega)) hB0
      (hB 2 le_rfl (by omega)) z
  have hR_bd0 : ∀ z, |gaussTaylorRem 1 f z| ≤ (M1 * B) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    have h := hrem.2 0 (Nat.zero_le _) z
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, M1] using h
  have hGf_bd : ∀ z, |gaussianConvolve f z| ≤ (Cf + M1 * B) * (1 + ‖z‖) ^ 2 := fun z ↦ by
    have h1 : gaussianConvolve f z = f z + gaussTaylorRem 1 f z := by linarith [hGeq z]
    rw [h1]
    have hR0 := hR_bd0 z
    simp only [pow_zero, mul_one] at hR0
    have h1le : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      nlinarith
    calc |f z + gaussTaylorRem 1 f z|
        ≤ |f z| + |gaussTaylorRem 1 f z| := abs_add_le _ _
      _ ≤ Cf * (1 + ‖z‖) ^ 2 + (M1 * B) * (1 + ‖z‖) ^ 2 := by
          gcongr
          · exact hCf z
          · calc |gaussTaylorRem 1 f z| ≤ (M1 * B) * 1 := by linarith
              _ ≤ (M1 * B) * (1 + ‖z‖) ^ 2 :=
                mul_le_mul_of_nonneg_left h1le (mul_nonneg hM1_0 hB0)
      _ = (Cf + M1 * B) * (1 + ‖z‖) ^ 2 := by ring
  have hGf_meas : AEStronglyMeasurable (gaussianConvolve f) volume := by
    have heq : gaussianConvolve f = fun z ↦ f z + gaussTaylorRem 1 f z :=
      funext fun z ↦ by linarith [hGeq z]
    rw [heq]
    exact (hf.continuous.add hrem.1.continuous).aestronglyMeasurable
  have hpos : 0 ≤ (quadTau (1 / 2) (fun z ↦ (gaussianConvolve f z : ℂ)) u u).re :=
    re_quadHalf_gaussianConvolve_nonneg hf.continuous.aestronglyMeasurable hCf hnn u
  have hsub : quadTau (1 / 2) (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) u u =
      quadTau (1 / 2) (fun z ↦ (gaussianConvolve f z : ℂ)) u u -
      quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u := by
    have heq : (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) =
        fun z ↦ ((gaussianConvolve f z - f z : ℝ) : ℂ) :=
      funext fun z ↦ by rw [hGeq z]
    rw [heq]
    exact quadHalf_sub_of_poly_bound hGf_meas hf.continuous.aestronglyMeasurable hGf_bd hCf u u
  have hR_cd : ContDiff ℝ (2 * n + 1 : ℕ∞) (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by exact_mod_cast hrem.1)
  have hR_deriv : ∀ k ≤ 2 * n + 1, ∀ z,
      ‖iteratedFDeriv ℝ k (fun w ↦ (gaussTaylorRem 1 f w : ℂ)) z‖ ≤ M1 * B := fun k hk z ↦ by
    have hcomp : (fun w ↦ (gaussTaylorRem 1 f w : ℂ)) =
        Complex.ofRealLI ∘ gaussTaylorRem 1 f := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hrem.1.contDiffAt.of_le (by exact_mod_cast hk)) le_rfl]
    exact hrem.2 k hk z
  have hcv := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ (fun z ↦ (gaussTaylorRem 1 f z : ℂ))
    (by exact_mod_cast hR_cd) (M1 * B) (mul_nonneg hM1_0 hB0) hR_deriv u u
  have hre_le : (quadTau (1 / 2) (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) u u).re ≤
      Ccv * M1 * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    calc (quadTau (1 / 2) (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) u u).re
        ≤ ‖quadTau (1 / 2) (fun z ↦ (gaussTaylorRem 1 f z : ℂ)) u u‖ := Complex.re_le_norm _
      _ ≤ Ccv * (M1 * B) * ‖u.toLp 2 volume‖ * ‖u.toLp 2 volume‖ := hcv
      _ = Ccv * M1 * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by ring
  have hre_sub := congrArg Complex.re hsub
  rw [Complex.sub_re] at hre_sub
  linarith

/-- **Order-4 Anti-Wick lower bound**: if `f : ℝ^{2n} → ℝ` is `C^{2n+5}`, satisfies
`f - (8π)⁻¹ Δ f ≥ 0` everywhere, and has all derivatives of orders `4 ≤ k ≤ 2n + 5` bounded by
`B`, then `-(Re Q_{1/2}(f; u, u)) ≤ C_n · B · ‖u‖_{L²}²`. -/
theorem exists_antiWick_order4_lowerBound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : CoordinateSpace (n + n) → ℝ), ContDiff ℝ ((2 * n + 5 : ℕ) : ℕ∞) f →
      (∀ z, 0 ≤ f z - (8 * π)⁻¹ * phaseLaplacian f z) →
      ∀ (B : ℝ), 0 ≤ B →
      (∀ k, 4 ≤ k → k ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        -(quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re ≤
          C * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨Ccv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 n
  set M3 : ℝ := ((3 : ℕ)! : ℝ)⁻¹ *
    ∫ y : CoordinateSpace (n + n), (1 + ‖y‖) ^ 4 * gaussianKernel n y
  set M1 : ℝ := ((1 : ℕ)! : ℝ)⁻¹ *
    ∫ y : CoordinateSpace (n + n), (1 + ‖y‖) ^ 2 * gaussianKernel n y
  have hM3_0 : 0 ≤ M3 :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (by positivity) (gaussianKernel_nonneg n y))
  have hM1_0 : 0 ≤ M1 :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦
      mul_nonneg (by positivity) (gaussianKernel_nonneg n y))
  set Mtot : ℝ := M3 + (8 * π)⁻¹ * (M1 * (2 * n : ℝ))
  have hMtot0 : 0 ≤ Mtot := by positivity
  refine ⟨Ccv * Mtot, mul_nonneg hCcv0 hMtot0, fun f hf hnn B hB0 hB u ↦ ?_⟩
  let lap := phaseLaplacian f
  let g : CoordinateSpace (n + n) → ℝ := fun z ↦ f z - (8 * π)⁻¹ * lap z
  have hlap_cd : ContDiff ℝ ((2 * n + 3 : ℕ) : ℕ∞) lap :=
    contDiff_phaseLaplacian (k := 2 * n + 3) (by simpa [Nat.add_assoc] using hf)
  have hlap_B : ∀ k, 2 ≤ k → k ≤ 2 * n + 3 → ∀ z,
      ‖iteratedFDeriv ℝ k lap z‖ ≤ (2 * n : ℝ) * B := fun k hk2 hk3 z ↦ by
    have hbd := norm_iteratedFDeriv_phaseLaplacian_le (j := k)
      (hf.of_le (by norm_cast; omega)) z
    exact hbd.trans (mul_le_mul_of_nonneg_left (hB (k + 2) (by omega) (by omega) z)
      (by positivity))
  have hrem3 := contDiff_and_norm_iteratedFDeriv_gaussTaylorRem_le 3 (2 * n + 1)
    (by simpa [Nat.add_assoc] using hf : ContDiff ℝ (((2 * n + 1) + (3 + 1) : ℕ) : ℕ∞) f)
    hB0 (fun k hk z ↦ hB (k + 4) (by omega) (by omega) z)
  have hrem1 := contDiff_and_norm_iteratedFDeriv_gaussTaylorRem_le 1 (2 * n + 1)
    (by simpa [Nat.add_assoc] using hlap_cd :
      ContDiff ℝ (((2 * n + 1) + (1 + 1) : ℕ) : ℕ∞) lap)
    (by positivity : 0 ≤ (2 * n : ℝ) * B)
    (fun k hk z ↦ hlap_B (k + 2) (by omega) (by omega) z)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_poly_bound_of_norm_iteratedFDeriv_le (m := 4)
    (hf.of_le (by norm_cast; omega)) hB0 (hB 4 le_rfl (by omega))
  obtain ⟨Clap, hClap0, hClap⟩ := exists_poly_bound_of_norm_iteratedFDeriv_le (m := 2)
    (hlap_cd.of_le (by norm_cast; omega)) (by positivity) (hlap_B 2 le_rfl (by omega))
  have hg_poly : ∀ z, |g z| ≤ (Cf + (8 * π)⁻¹ * Clap) * (1 + ‖z‖) ^ 4 := fun z ↦ by
    have h24 : (1 + ‖z‖) ^ 2 ≤ (1 + ‖z‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by norm_num)
    calc |f z - (8 * π)⁻¹ * lap z|
        ≤ |f z| + |(8 * π)⁻¹ * lap z| := abs_sub _ _
      _ = |f z| + (8 * π)⁻¹ * |lap z| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (8 * π)⁻¹ by positivity)]
      _ ≤ Cf * (1 + ‖z‖) ^ 4 + (8 * π)⁻¹ * (Clap * (1 + ‖z‖) ^ 4) := by
          gcongr
          · exact hCf z
          · exact (hClap z).trans (mul_le_mul_of_nonneg_left h24 hClap0)
      _ = (Cf + (8 * π)⁻¹ * Clap) * (1 + ‖z‖) ^ 4 := by ring
  let R : CoordinateSpace (n + n) → ℝ :=
    fun z ↦ gaussTaylorRem 3 f z - (8 * π)⁻¹ * gaussTaylorRem 1 lap z
  have hGg_eq : ∀ z, gaussianConvolve g z - f z = R z := fun z ↦ by
    have hint_poly : ∀ (h : CoordinateSpace (n + n) → ℝ) (Ch : ℝ) (Mh : ℕ),
        Continuous h → 0 ≤ Ch → (∀ w, |h w| ≤ Ch * (1 + ‖w‖) ^ Mh) →
        Integrable (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * h (z - y)) :=
      fun h Ch Mh hc hC0 hb ↦ by
        refine ((integrable_one_add_norm_pow_mul_gaussianKernel n Mh).const_mul
          (Ch * (1 + ‖z‖) ^ Mh)).mono'
          ((continuous_gaussianKernel n).mul
            (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_nonneg n y)]
        have htri : 1 + ‖z - y‖ ≤ (1 + ‖z‖) * (1 + ‖y‖) := by
          have := norm_sub_le z y; nlinarith [norm_nonneg z, norm_nonneg y]
        have hhz : |h (z - y)| ≤ Ch * ((1 + ‖z‖) ^ Mh * (1 + ‖y‖) ^ Mh) := by
          calc |h (z - y)| ≤ Ch * (1 + ‖z - y‖) ^ Mh := hb (z - y)
            _ ≤ Ch * ((1 + ‖z‖) * (1 + ‖y‖)) ^ Mh := by gcongr
            _ = Ch * ((1 + ‖z‖) ^ Mh * (1 + ‖y‖) ^ Mh) := by rw [mul_pow]
        calc gaussianKernel n y * |h (z - y)|
            ≤ gaussianKernel n y * (Ch * ((1 + ‖z‖) ^ Mh * (1 + ‖y‖) ^ Mh)) :=
              mul_le_mul_of_nonneg_left hhz (gaussianKernel_nonneg n y)
          _ = Ch * (1 + ‖z‖) ^ Mh * ((1 + ‖y‖) ^ Mh * gaussianKernel n y) := by ring
    have hint_f := hint_poly f Cf 4 hf.continuous hCf0 hCf
    have hint_lap := (hint_poly lap Clap 2 hlap_cd.continuous hClap0 hClap).const_mul (8 * π)⁻¹
    have hsplit : gaussianConvolve g z =
        gaussianConvolve f z - (8 * π)⁻¹ * gaussianConvolve lap z := by
      rw [gaussianConvolve_eq_sub, gaussianConvolve_eq_sub, gaussianConvolve_eq_sub]
      have hfun : (fun y : CoordinateSpace (n + n) ↦ gaussianKernel n y * g (z - y)) =
          fun y ↦ gaussianKernel n y * f (z - y) -
            (8 * π)⁻¹ * (gaussianKernel n y * lap (z - y)) := by
        funext y; dsimp only [g]; ring
      rw [hfun, integral_sub hint_f hint_lap, integral_const_mul]
    have h3 := gaussianConvolve_sub_laplacian_eq_gaussTaylorRem_three
      (hf.of_le (by norm_cast; omega)) hB0 (hB 4 le_rfl (by omega)) z
    have h1 := gaussianConvolve_sub_eq_gaussTaylorRem_one
      (hlap_cd.of_le (by norm_cast; omega)) (by positivity) (hlap_B 2 le_rfl (by omega)) z
    dsimp only [R, lap] at hsplit h1 ⊢
    rw [hsplit, ← h3, ← h1]
    ring
  have hR_cd : ContDiff ℝ (2 * n + 1 : ℕ∞) R :=
    hrem3.1.sub (contDiff_const.mul hrem1.1)
  have hR_deriv : ∀ k ≤ 2 * n + 1, ∀ z,
      ‖iteratedFDeriv ℝ k R z‖ ≤ Mtot * B := fun k hk z ↦ by
    have h1 : iteratedFDeriv ℝ k R z =
        iteratedFDeriv ℝ k (gaussTaylorRem 3 f) z -
          (8 * π)⁻¹ • iteratedFDeriv ℝ k (gaussTaylorRem 1 lap) z := by
      have hsm : iteratedFDeriv ℝ k (fun w ↦ (8 * π)⁻¹ * gaussTaylorRem 1 lap w) z =
          (8 * π)⁻¹ • iteratedFDeriv ℝ k (gaussTaylorRem 1 lap) z := by
        simpa [smul_eq_mul] using
          (iteratedFDeriv_const_smul_apply' (a := (8 * π)⁻¹) (f := gaussTaylorRem 1 lap)
            (hrem1.1.contDiffAt.of_le (by exact_mod_cast hk)))
      have hsub := iteratedFDeriv_sub_apply (x := z)
        (f := gaussTaylorRem 3 f) (g := fun w ↦ (8 * π)⁻¹ * gaussTaylorRem 1 lap w)
        (hrem3.1.contDiffAt.of_le (by exact_mod_cast hk))
        ((contDiff_const.mul hrem1.1).contDiffAt.of_le (by exact_mod_cast hk))
      change iteratedFDeriv ℝ k
          (gaussTaylorRem 3 f - fun w ↦ (8 * π)⁻¹ * gaussTaylorRem 1 lap w) z = _
      rw [hsub, hsm]
    rw [h1]
    calc ‖iteratedFDeriv ℝ k (gaussTaylorRem 3 f) z -
            (8 * π)⁻¹ • iteratedFDeriv ℝ k (gaussTaylorRem 1 lap) z‖
        ≤ ‖iteratedFDeriv ℝ k (gaussTaylorRem 3 f) z‖ +
            ‖(8 * π)⁻¹ • iteratedFDeriv ℝ k (gaussTaylorRem 1 lap) z‖ := norm_sub_le _ _
      _ = ‖iteratedFDeriv ℝ k (gaussTaylorRem 3 f) z‖ +
            (8 * π)⁻¹ * ‖iteratedFDeriv ℝ k (gaussTaylorRem 1 lap) z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ M3 * B + (8 * π)⁻¹ * (M1 * ((2 * n : ℝ) * B)) := by
          gcongr
          · exact hrem3.2 k hk z
          · exact hrem1.2 k hk z
      _ = Mtot * B := by dsimp only [Mtot]; ring
  have hR_bd0 : ∀ z, |R z| ≤ (Mtot * B) * (1 + ‖z‖) ^ 0 := fun z ↦ by
    have h := hR_deriv 0 (Nat.zero_le _) z
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hGg_bd : ∀ z, |gaussianConvolve g z| ≤ (Cf + Mtot * B) * (1 + ‖z‖) ^ 4 := fun z ↦ by
    have h1 : gaussianConvolve g z = f z + R z := by linarith [hGg_eq z]
    rw [h1]
    have hR0 := hR_bd0 z
    simp only [pow_zero, mul_one] at hR0
    have h1le : (1 : ℝ) ≤ (1 + ‖z‖) ^ 4 :=
      one_le_pow₀ (by linarith [norm_nonneg z])
    calc |f z + R z| ≤ |f z| + |R z| := abs_add_le _ _
      _ ≤ Cf * (1 + ‖z‖) ^ 4 + (Mtot * B) * (1 + ‖z‖) ^ 4 := by
          gcongr
          · exact hCf z
          · calc |R z| ≤ (Mtot * B) * 1 := by linarith
              _ ≤ (Mtot * B) * (1 + ‖z‖) ^ 4 :=
                mul_le_mul_of_nonneg_left h1le (mul_nonneg hMtot0 hB0)
      _ = (Cf + Mtot * B) * (1 + ‖z‖) ^ 4 := by ring
  have hGg_meas : AEStronglyMeasurable (gaussianConvolve g) volume := by
    have heq : gaussianConvolve g = fun z ↦ f z + R z := funext fun z ↦ by linarith [hGg_eq z]
    rw [heq]
    exact (hf.continuous.add hR_cd.continuous).aestronglyMeasurable
  have hg_cont : Continuous g := hf.continuous.sub (continuous_const.mul hlap_cd.continuous)
  have hpos : 0 ≤ (quadTau (1 / 2) (fun z ↦ (gaussianConvolve g z : ℂ)) u u).re :=
    re_quadHalf_gaussianConvolve_nonneg hg_cont.aestronglyMeasurable hg_poly hnn u
  have hsub : quadTau (1 / 2) (fun z ↦ (R z : ℂ)) u u =
      quadTau (1 / 2) (fun z ↦ (gaussianConvolve g z : ℂ)) u u -
      quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u := by
    have heq : (fun z ↦ (R z : ℂ)) = fun z ↦ ((gaussianConvolve g z - f z : ℝ) : ℂ) :=
      funext fun z ↦ by rw [hGg_eq z]
    rw [heq]
    exact quadHalf_sub_of_poly_bound hGg_meas hf.continuous.aestronglyMeasurable hGg_bd hCf u u
  have hRC_cd : ContDiff ℝ (2 * n + 1 : ℕ∞) (fun z ↦ (R z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by exact_mod_cast hR_cd)
  have hRC_deriv : ∀ k ≤ 2 * n + 1, ∀ z,
      ‖iteratedFDeriv ℝ k (fun w ↦ (R w : ℂ)) z‖ ≤ Mtot * B := fun k hk z ↦ by
    have hcomp : (fun w ↦ (R w : ℂ)) = Complex.ofRealLI ∘ R := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hR_cd.contDiffAt.of_le (by exact_mod_cast hk)) le_rfl]
    exact hR_deriv k hk z
  have hcv := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ (fun z ↦ (R z : ℂ))
    (by exact_mod_cast hRC_cd) (Mtot * B) (mul_nonneg hMtot0 hB0) hRC_deriv u u
  have hre_le : (quadTau (1 / 2) (fun z ↦ (R z : ℂ)) u u).re ≤
      Ccv * Mtot * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
    calc (quadTau (1 / 2) (fun z ↦ (R z : ℂ)) u u).re
        ≤ ‖quadTau (1 / 2) (fun z ↦ (R z : ℂ)) u u‖ := Complex.re_le_norm _
      _ ≤ Ccv * (Mtot * B) * ‖u.toLp 2 volume‖ * ‖u.toLp 2 volume‖ := hcv
      _ = Ccv * Mtot * B * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by ring
  have hre_sub := congrArg Complex.re hsub
  rw [Complex.sub_re] at hre_sub
  linarith

end AntiWickLowerBounds

end TauCeti.Symbol
