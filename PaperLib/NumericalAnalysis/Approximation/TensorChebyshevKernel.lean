/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.NumericalAnalysis.Approximation.TensorChebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Exponential Chebyshev Low-Rank Approximation of Admissible Singular Power Kernels

Building on `PaperLib.NumericalAnalysis.Approximation.TensorChebyshev`, this module establishes
complex half-plane analyticity and exponential tensor-product Chebyshev low-rank approximation
bounds for singular power kernels $\|y - x\|^{-\sigma}$ ($\sigma > 0$) across $\eta$-admissible
box pairs, together with explicit factored Frobenius-norm error bounds for weighted kernel blocks.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `NumericalAnalysis.complexSqDistSlice`: coordinatewise complexified squared Euclidean distance
  $Z_{B_t, r, x, y}(z)$ on an axis-aligned box $B_t$.
* `NumericalAnalysis.complexRpowSlice`: holomorphic complex power extension
  $z \mapsto \exp(-(\sigma / 2) \log Z_{B_t, r, x, y}(z))$ along coordinate $r$.
* `NumericalAnalysis.rpowKernelBlock`: weighted singular power kernel matrix block
  $A_{ij} = \alpha_i \beta_j \|y_j - x_i\|^{-\sigma}$.
* `NumericalAnalysis.rpowKernelLeftFactor`, `NumericalAnalysis.rpowKernelRightFactor`: explicit
  rank-at-most-$d^n$ tensor-product Chebyshev low-rank factors $U$ and $V$.

## Main results

* `NumericalAnalysis.complexSqDistSlice_ofReal`, `NumericalAnalysis.re_complexSqDistSlice_ge`,
  `NumericalAnalysis.complexRpowSlice_ofReal`,
  `NumericalAnalysis.differentiableOn_complexRpowSlice`,
  `NumericalAnalysis.norm_complexRpowSlice_le`: complex half-plane lower bound, Bernstein-ellipse
  holomorphicity, real-axis agreement, and uniform modulus bound for singular power slices.
* `NumericalAnalysis.exists_tensorChebyshev_rpow_kernel_bound`,
  `NumericalAnalysis.abs_weighted_rpow_kernel_sub_le`: uniform exponential Chebyshev low-rank
  approximation bound with rate $q = 4\eta / (4\eta + 1) \in (0, 1)$ and separable-weight
  corollary.
* `NumericalAnalysis.rpowKernelLeftFactor_mul_transpose_apply`,
  `NumericalAnalysis.frobenius_norm_rpow_kernelBlock_sub_le`: exact matrix factorization identity
  and explicit Frobenius-norm block error bound under `Matrix.Norms.Frobenius`.
* `NumericalAnalysis.boxDist_touching_Icc_eq_zero`,
  `NumericalAnalysis.not_isAdmissibleBoxes_touching_Icc`: concrete $1\mathrm{D}$ touching-box
  non-admissibility examples.

## References

* W. Fong and E. Darve, *The black-box fast multipole method*, J. Comput. Phys. 228 (2009),
  8712--8725, `doi:10.1016/j.jcp.2009.08.031`.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics, Vol. 42, Springer-Verlag, Berlin, 2012, `doi:10.1007/978-3-642-28027-6`,
  ISBN 978-3-642-28026-9.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2013, ISBN 978-1-61197-239-9.

## Tags

tensor Chebyshev interpolation, singular kernel approximation, Bernstein ellipse,
admissible boxes, hierarchical matrices, fast multipole method
-/

public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### 1. Complex half-plane analyticity and exponential approximation of power kernels -/

/-- The complexified squared Euclidean distance along coordinate `r` of a target box `Bt`:
$$
  Z_{B_t, r, x, y}(z)
  = \bigl(y_r - \bigl(c_r + h_r z\bigr)\bigr)^2 + \sum_{s \ne r} (y_s - x_s)^2,
$$
where $c_r = (a_r + b_r) / 2$ and $h_r = (b_r - a_r) / 2$. -/
@[expose] noncomputable def complexSqDistSlice {n : ℕ} (Bt : AxisBox n) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℂ) : ℂ :=
  ((y r : ℂ) - ((Bt.center r : ℂ) + (Bt.halfWidth r : ℂ) * z)) ^ 2 +
    ∑ s ∈ Finset.univ.erase r, (((y s - x s : ℝ) : ℂ)) ^ 2

/-- Definitional formula for `NumericalAnalysis.complexSqDistSlice`. -/
theorem complexSqDistSlice_def {n : ℕ} (Bt : AxisBox n) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    complexSqDistSlice Bt r x y z =
      ((y r : ℂ) - ((Bt.center r : ℂ) + (Bt.halfWidth r : ℂ) * z)) ^ 2 +
        ∑ s ∈ Finset.univ.erase r, (((y s - x s : ℝ) : ℂ)) ^ 2 := rfl

/-- On the real axis $t \in \mathbb{R}$, `complexSqDistSlice Bt r x y t` equals the real squared
Euclidean distance $\|y - \mathrm{update}_r(x, \mathrm{boxFromRef}(a_r, b_r, t))\|^2$. -/
theorem complexSqDistSlice_ofReal {n : ℕ} (Bt : AxisBox n) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    complexSqDistSlice Bt r x y (t : ℂ) =
      ((‖y - updateCoord x r (boxFromRef (Bt.lower r) (Bt.upper r) t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexSqDistSlice_def, EuclideanSpace.real_norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  push_cast
  congr 1
  · rw [PiLp.sub_apply, updateCoord_apply_same, boxFromRef_def, Bt.center_apply, Bt.halfWidth_apply]
    push_cast; ring
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [PiLp.sub_apply, updateCoord_apply_ne x (Finset.mem_erase.mp hs).1, Complex.ofReal_sub]

private lemma abs_re_le_bernsteinSemiMajor {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse ρ) : |z.re| ≤ Complex.bernsteinSemiMajor ρ := by
  have hz_ell := (Complex.mem_bernsteinEllipse_iff hρ).mp hz
  have ha_pos : 0 < Complex.bernsteinSemiMajor ρ :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have h1 : |z.re / Complex.bernsteinSemiMajor ρ| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    linarith [sq_nonneg (z.im / Complex.bernsteinSemiMinor ρ)]
  rwa [abs_div, abs_of_pos ha_pos, div_le_one ha_pos] at h1

private lemma abs_im_le_bernsteinSemiMinor {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse ρ) : |z.im| ≤ Complex.bernsteinSemiMinor ρ := by
  have hz_ell := (Complex.mem_bernsteinEllipse_iff hρ).mp hz
  have hb_pos : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
  have h1 : |z.im / Complex.bernsteinSemiMinor ρ| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    linarith [sq_nonneg (z.re / Complex.bernsteinSemiMajor ρ)]
  rwa [abs_div, abs_of_pos hb_pos, div_le_one hb_pos] at h1

private lemma abs_sub_clamp_le {a u : ℝ} (ha : 1 < a) (hu : |u| ≤ a) :
    |u - max (-1 : ℝ) (min 1 u)| ≤ a - 1 := by
  rw [abs_le] at hu ⊢
  by_cases h1 : 1 ≤ u
  · have hcl : max (-1 : ℝ) (min 1 u) = 1 := by
      rw [min_eq_left h1, max_eq_right (by norm_num)]
    rw [hcl]; constructor <;> linarith
  · by_cases h2 : u ≤ -1
    · have hcl : max (-1 : ℝ) (min 1 u) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left h2]
      rw [hcl]; constructor <;> linarith
    · have hcl : max (-1 : ℝ) (min 1 u) = u := by
        rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]
      rw [hcl, sub_self]; constructor <;> linarith

private lemma bernsteinSemiMajor_sub_one_le {η : ℝ} (hη : 0 < η) :
    Complex.bernsteinSemiMajor (1 + 1 / (2 * η)) - 1 ≤ 1 / (4 * η) := by
  set ρ : ℝ := 1 + 1 / (2 * η)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [div_pos one_pos (mul_pos two_pos hη)]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρm1 : ρ - 1 = 1 / (2 * η) := by dsimp [ρ]; ring
  rw [Complex.bernsteinSemiMajor_def]
  have hsub : (ρ + ρ⁻¹) / 2 - 1 = (ρ - 1) * ((ρ - 1) / (2 * ρ)) := by
    field_simp [hρ0.ne']; ring
  have hfrac : (ρ - 1) / (2 * ρ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  rw [hsub]
  calc (ρ - 1) * ((ρ - 1) / (2 * ρ)) ≤ (ρ - 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hρ.le)
    _ = 1 / (4 * η) := by rw [hρm1]; ring

private lemma bernsteinSemiMinor_le {η : ℝ} (hη : 0 < η) :
    Complex.bernsteinSemiMinor (1 + 1 / (2 * η)) ≤ 1 / (2 * η) := by
  set ρ : ℝ := 1 + 1 / (2 * η)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [div_pos one_pos (mul_pos two_pos hη)]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρm1 : ρ - 1 = 1 / (2 * η) := by dsimp [ρ]; ring
  rw [Complex.bernsteinSemiMinor_def]
  have hsub : (ρ - ρ⁻¹) / 2 = (ρ - 1) * ((ρ + 1) / (2 * ρ)) := by
    field_simp [hρ0.ne']; ring
  have hfrac : (ρ + 1) / (2 * ρ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [hsub]
  calc (ρ - 1) * ((ρ + 1) / (2 * ρ)) ≤ (ρ - 1) * 1 :=
          mul_le_mul_of_nonneg_left hfrac (sub_nonneg.mpr hρ.le)
    _ = 1 / (2 * η) := by rw [hρm1, mul_one]

private lemma re_complexSqDistSlice_eq {n : ℕ} (Bt : AxisBox n) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℂ) (t : ℝ) :
    (complexSqDistSlice Bt r x y z).re =
      ((y r - boxFromRef (Bt.lower r) (Bt.upper r) t) - Bt.halfWidth r * (z.re - t)) ^ 2 -
        (Bt.halfWidth r * z.im) ^ 2 + ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 := by
  have hdiff_re :
      ((y r : ℂ) - ((Bt.center r : ℂ) + (Bt.halfWidth r : ℂ) * z)).re =
        (y r - boxFromRef (Bt.lower r) (Bt.upper r) t) - Bt.halfWidth r * (z.re - t) := by
    simp only [boxFromRef_def, Bt.center_apply, Bt.halfWidth_apply, Complex.sub_re,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hdiff_im :
      ((y r : ℂ) - ((Bt.center r : ℂ) + (Bt.halfWidth r : ℂ) * z)).im = -(Bt.halfWidth r * z.im) :=
    by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
  rw [complexSqDistSlice_def, Complex.add_re, sq, Complex.mul_re, hdiff_re, hdiff_im,
    Complex.re_sum]
  have hsum_re : ∑ s ∈ Finset.univ.erase r, ((((y s - x s : ℝ) : ℂ)) ^ 2).re =
      ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by
    rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hsum_re]; ring

/-- **Complex half-plane lower bound**: for $\eta > 0$, admissible boxes $B_t, B_s$ with
$\Delta = \mathrm{boxDist}(B_t, B_s) > 0$, $\rho = 1 + 1 / (2\eta) > 1$, $x \in B_t$, $y \in B_s$,
and $z \in \mathcal{E}_\rho$, the complexified squared distance along coordinate $r$ stays in the
open right half-plane with
$\mathrm{Re}\,Z_{B_t, r, x, y}(z) \ge \frac{1}{2} \Delta^2 > 0$. -/
theorem re_complexSqDistSlice_ge {n : ℕ} {Bt Bs : AxisBox n} {η : ℝ} (hη : 0 < η)
    (hadm : IsAdmissibleBoxes Bt Bs η) (r : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Bt.toSet) (hy : y ∈ Bs.toSet) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse (1 + 1 / (2 * η))) :
    (1 / 2 : ℝ) * boxDist Bt.toSet Bs.toSet ^ 2 ≤ (complexSqDistSlice Bt r x y z).re := by
  set Δ : ℝ := boxDist Bt.toSet Bs.toSet
  set ρ : ℝ := 1 + 1 / (2 * η)
  have hΔ : 0 < Δ := hadm.1
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [div_pos one_pos (mul_pos two_pos hη)]
  have hhr_nn : 0 ≤ Bt.halfWidth r := Bt.halfWidth_nonneg r
  have hhr_le : Bt.halfWidth r ≤ (η / 2) * Δ := by
    have h1 : 2 * Bt.halfWidth r = Bt.upper r - Bt.lower r := by rw [AxisBox.halfWidth_apply]; ring
    linarith [(Bt.upper_sub_lower_le_diam r).trans (isAdmissibleBoxes_iff.mp hadm).2.1]
  -- Step 1: Clamp `z.re` to `t ∈ [-1, 1]` and bound the ellipse offsets `z.re - t` and `z.im`.
  let t : ℝ := max (-1 : ℝ) (min 1 z.re)
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hre_sub_t : |z.re - t| ≤ 1 / (4 * η) :=
    (abs_sub_clamp_le (Complex.one_lt_bernsteinSemiMajor hρ)
      (abs_re_le_bernsteinSemiMajor hρ hz)).trans (bernsteinSemiMajor_sub_one_le hη)
  have him_le : |z.im| ≤ 1 / (2 * η) :=
    (abs_im_le_bernsteinSemiMinor hρ hz).trans (bernsteinSemiMinor_le hη)
  -- Step 2: Lower-bound the squared distance at the projected real point `x' ∈ Bt.toSet`.
  let x' := updateCoord x r (boxFromRef (Bt.lower r) (Bt.upper r) t)
  have hdist_sq : Δ ^ 2 ≤ (y r - x' r) ^ 2 + ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 := by
    have hx' : x' ∈ Bt.toSet :=
      updateCoord_mem_toSet hx r (boxFromRef_mem_Icc (Bt.lower_le r) ht_mem)
    have h1 : Δ ^ 2 ≤ ‖y - x'‖ ^ 2 :=
      pow_le_pow_left₀ hΔ.le ((norm_sub_rev x' y).symm ▸ boxDist_le_norm hx' hy) 2
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h1
    have hsum_eq : ∑ s ∈ Finset.univ.erase r, ((y - x') s) ^ 2 =
        ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 := Finset.sum_congr rfl fun s hs ↦ by
      rw [PiLp.sub_apply, updateCoord_apply_ne x (Finset.mem_erase.mp hs).1]
    rwa [PiLp.sub_apply, hsum_eq] at h1
  -- Step 3: Expand `Re Z(z)` around `x'` and absorb the `δ` and `v` perturbations.
  let u : ℝ := y r - x' r
  let δ : ℝ := Bt.halfWidth r * (z.re - t)
  let v : ℝ := Bt.halfWidth r * z.im
  have hδ_abs : |δ| ≤ Δ / 8 := by
    rw [show |δ| = Bt.halfWidth r * |z.re - t| from by rw [abs_mul, abs_of_nonneg hhr_nn]]
    have h2 : Bt.halfWidth r * |z.re - t| ≤ ((η / 2) * Δ) * (1 / (4 * η)) :=
      mul_le_mul hhr_le hre_sub_t (abs_nonneg _) (by positivity)
    have h3 : ((η / 2) * Δ) * (1 / (4 * η)) = Δ / 8 := by field_simp [hη.ne']; ring
    linarith
  have hv_abs : |v| ≤ Δ / 4 := by
    rw [show |v| = Bt.halfWidth r * |z.im| from by rw [abs_mul, abs_of_nonneg hhr_nn]]
    have h2 : Bt.halfWidth r * |z.im| ≤ ((η / 2) * Δ) * (1 / (2 * η)) :=
      mul_le_mul hhr_le him_le (abs_nonneg _) (by positivity)
    have h3 : ((η / 2) * Δ) * (1 / (2 * η)) = Δ / 4 := by field_simp [hη.ne']; ring
    linarith
  have hδ_sq : δ ^ 2 ≤ Δ ^ 2 / 64 := by
    rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2]
  have hv_sq : v ^ 2 ≤ Δ ^ 2 / 16 := by
    rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg v) hv_abs 2]
  have hquad : (3 / 4 : ℝ) * u ^ 2 - 3 * δ ^ 2 ≤ (u - δ) ^ 2 := by
    nlinarith [sq_nonneg (u / 2 - 2 * δ)]
  have hS_nn : 0 ≤ ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hre_eq : (complexSqDistSlice Bt r x y z).re =
      (u - δ) ^ 2 - v ^ 2 + ∑ s ∈ Finset.univ.erase r, (y s - x s) ^ 2 := by
    simpa [u, δ, v, x', updateCoord_apply_same] using re_complexSqDistSlice_eq Bt r x y z t
  rw [hre_eq]; nlinarith [hdist_sq, hquad, hδ_sq, hv_sq, hS_nn]

/-- Holomorphic complex power extension $z \mapsto \exp(-(\sigma / 2) \log Z_{B_t, r, x, y}(z))$
of the singular power kernel along coordinate `r`. -/
@[expose] noncomputable def complexRpowSlice {n : ℕ} (Bt : AxisBox n) (σ : ℝ) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℂ) : ℂ :=
  Complex.exp (((-(σ / 2) : ℝ) : ℂ) * Complex.log (complexSqDistSlice Bt r x y z))

/-- Definitional formula for `NumericalAnalysis.complexRpowSlice`. -/
theorem complexRpowSlice_def {n : ℕ} (Bt : AxisBox n) (σ : ℝ) (r : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℂ) :
    complexRpowSlice Bt σ r x y z =
      Complex.exp (((-(σ / 2) : ℝ) : ℂ) * Complex.log (complexSqDistSlice Bt r x y z)) := rfl

/-- `complexRpowSlice` agrees on $[-1, 1]$ with the real singular power kernel slice
$t \mapsto \|y - \mathrm{update}_r(x, \mathrm{boxFromRef}(a_r, b_r, t))\|^{-\sigma}$. -/
theorem complexRpowSlice_ofReal {n : ℕ} {Bt Bs : AxisBox n} {η : ℝ}
    (hadm : IsAdmissibleBoxes Bt Bs η) (σ : ℝ) (r : Fin n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Bt.toSet) (hy : y ∈ Bs.toSet)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    complexRpowSlice Bt σ r x y (t : ℂ) =
      ((‖y - updateCoord x r (boxFromRef (Bt.lower r) (Bt.upper r) t)‖ ^ (-σ) : ℝ) : ℂ) := by
  let x' := updateCoord x r (boxFromRef (Bt.lower r) (Bt.upper r) t)
  have hx' : x' ∈ Bt.toSet := updateCoord_mem_toSet hx r (boxFromRef_mem_Icc (Bt.lower_le r) ht)
  have hpos : 0 < ‖y - x'‖ :=
    hadm.1.trans_le ((norm_sub_rev x' y).symm ▸ boxDist_le_norm hx' hy)
  rw [complexRpowSlice_def, complexSqDistSlice_ofReal,
    ← Complex.ofReal_log (sq_nonneg ‖y - x'‖), ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1; rw [Real.rpow_def_of_pos hpos, Real.log_pow]; congr 1; push_cast; ring

/-- **Holomorphicity on the Bernstein ellipse**: under $\eta$-admissibility ($\eta > 0$),
`complexRpowSlice Bt σ r x y` is complex differentiable on
`Complex.bernsteinEllipse (1 + 1 / (2 * η))`. -/
theorem differentiableOn_complexRpowSlice {n : ℕ} {Bt Bs : AxisBox n} {η : ℝ} (hη : 0 < η)
    (hadm : IsAdmissibleBoxes Bt Bs η) (σ : ℝ) (r : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Bt.toSet) (hy : y ∈ Bs.toSet) :
    DifferentiableOn ℂ (complexRpowSlice Bt σ r x y)
      (Complex.bernsteinEllipse (1 + 1 / (2 * η))) := fun z hz ↦ by
  have hZ_diff : DifferentiableAt ℂ (complexSqDistSlice Bt r x y) z := by
    unfold complexSqDistSlice; fun_prop
  have hre_pos : 0 < (complexSqDistSlice Bt r x y z).re :=
    (mul_pos (by norm_num) (sq_pos_of_pos hadm.1)).trans_le
      (re_complexSqDistSlice_ge hη hadm r hx hy hz)
  have hlog := (Complex.differentiableAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).comp z hZ_diff
  exact ((hlog.const_mul (((-(σ / 2) : ℝ) : ℂ))).cexp).differentiableWithinAt

/-- **Uniform modulus bound on the Bernstein ellipse**: for $\sigma > 0$, $\eta > 0$, and
admissible boxes $B_t, B_s$, `complexRpowSlice Bt σ r x y` satisfies
$\|F(z)\| \le 2^{\sigma / 2} / \mathrm{boxDist}(B_t, B_s)^\sigma$ for all
$z \in \mathcal{E}_{1 + 1 / (2\eta)}$. -/
theorem norm_complexRpowSlice_le {n : ℕ} {Bt Bs : AxisBox n} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (hadm : IsAdmissibleBoxes Bt Bs η) (r : Fin n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Bt.toSet) (hy : y ∈ Bs.toSet) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse (1 + 1 / (2 * η))) :
    ‖complexRpowSlice Bt σ r x y z‖ ≤ (2 : ℝ) ^ (σ / 2) / boxDist Bt.toSet Bs.toSet ^ σ := by
  set Δ : ℝ := boxDist Bt.toSet Bs.toSet
  have hΔ : 0 < Δ := hadm.1
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * Δ ^ 2 := by positivity
  have hσ2 : 0 ≤ σ / 2 := by linarith
  have hnorm_ge : (1 / 2 : ℝ) * Δ ^ 2 ≤ ‖complexSqDistSlice Bt r x y z‖ :=
    (re_complexSqDistSlice_ge hη hadm r hx hy hz).trans (Complex.re_le_norm _)
  rw [complexRpowSlice_def, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
  have hlog := Real.log_le_log hpos hnorm_ge
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hσ2))).trans_eq ?_
  rw [Real.log_mul (by norm_num) (sq_pos_of_pos hΔ).ne', Real.log_pow,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  have halg : -(σ / 2) * (-Real.log 2 + ((2 : ℕ) : ℝ) * Real.log Δ) =
      Real.log 2 * (σ / 2) - Real.log Δ * σ := by push_cast; ring
  rw [halg, Real.exp_sub, ← Real.rpow_def_of_pos two_pos, ← Real.rpow_def_of_pos hΔ]

private lemma exists_poly_mul_ratio_pow_le {n : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d →
      (∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) *
          (1 + 1 / (2 * η)) ^ (-((d - 1 : ℕ) : ℤ)) ≤
        K * ((4 * η) / (4 * η + 1)) ^ d := by
  set ρ : ℝ := 1 + 1 / (2 * η)
  set q : ℝ := (4 * η) / (4 * η + 1)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [div_pos one_pos (mul_pos two_pos hη)]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hq0 : 0 < q := by dsimp [q]; positivity
  -- Step 1: Since `ρ * q > 1`, `s := (ρ * q)⁻¹ < 1`, so `d ^ n * s ^ d` is globally bounded.
  set s : ℝ := (ρ * q)⁻¹
  have hρq : 1 < ρ * q := by
    have h4η1 : 0 < 4 * η + 1 := by positivity
    have h2η : 0 < 2 * η := by positivity
    have heq : ρ * q - 1 = 1 / (4 * η + 1) := by
      dsimp [ρ, q]; field_simp [h2η.ne', h4η1.ne']; ring
    linarith [div_pos one_pos h4η1]
  have hs0 : 0 ≤ s := inv_nonneg.mpr (zero_lt_one.trans hρq).le
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hρq
  have hev := (tendsto_pow_const_mul_const_pow_of_lt_one n hs0 hs1).eventually
    (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let B : ℝ := 1 + ∑ d ∈ Finset.range N, (d : ℝ) ^ n * s ^ d
  have hB_nn : 0 ≤ ∑ k ∈ Finset.range N, (k : ℝ) ^ n * s ^ k :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hbound_all : ∀ d : ℕ, (d : ℝ) ^ n * s ^ d ≤ B := fun d ↦ by
    by_cases hdN : N ≤ d
    · linarith [(hN d hdN).le]
    · have hs' := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ n * s ^ k)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_of_not_ge hdN))
      linarith
  -- Step 2: Combine the geometric sum bound with `ρ ^ (-(d - 1)) = ρ * s ^ d * q ^ d`.
  let K : ℝ := (n : ℝ) * (2 : ℝ) ^ n * ρ * B + 1
  refine ⟨K, by positivity, fun d hd ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hsum_le : ∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ) ≤ (n : ℝ) * (2 : ℝ) ^ n * (d : ℝ) ^ n := by
    calc ∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)
        ≤ ∑ _r : Fin n, (2 * (d : ℝ)) ^ n :=
            Finset.sum_le_sum fun r _ ↦ pow_le_pow_right₀ (by linarith) (Nat.le_of_lt r.2)
      _ = (n : ℝ) * (2 : ℝ) ^ n * (d : ℝ) ^ n := by simp [mul_pow]; ring
  have hpow_eq : ρ ^ (-((d - 1 : ℕ) : ℤ)) = ρ * (s ^ d * q ^ d) := by
    have hd_sub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hd_sub, neg_sub, sub_eq_add_neg, zpow_add₀ hρ0.ne', zpow_one, zpow_neg, zpow_natCast]
    have hsq : s * q = ρ⁻¹ := by
      dsimp [s]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
    rw [← mul_pow, hsq, inv_pow]
  calc (∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) * ρ ^ (-((d - 1 : ℕ) : ℤ))
      ≤ ((n : ℝ) * (2 : ℝ) ^ n * (d : ℝ) ^ n) * ρ ^ (-((d - 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hsum_le (zpow_nonneg hρ0.le _)
    _ = ((n : ℝ) * (2 : ℝ) ^ n * ρ) * ((d : ℝ) ^ n * s ^ d) * q ^ d := by rw [hpow_eq]; ring
    _ ≤ ((n : ℝ) * (2 : ℝ) ^ n * ρ) * B * q ^ d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound_all d) (by positivity)) (pow_nonneg hq0.le d)
    _ ≤ K * q ^ d := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg hq0.le d)

/-- **Main Kernel Approximation Theorem**: for every spatial dimension $n \ge 1$, exponent
$\sigma > 0$, and admissibility parameter $\eta > 0$, setting $q = 4\eta / (4\eta + 1) \in (0, 1)$,
there exists a constant $C > 0$ depending only on $(n, \sigma, \eta)$ such that for ALL
$\eta$-admissible axis-aligned boxes $B_t, B_s \subset \mathbb{R}^n$, ALL interpolation orders
$d \ge 1$, and ALL $x \in B_t$, $y \in B_s$,
$$
  \left|\|y - x\|^{-\sigma} -
    \bigl(I_{B_t}^{(d)} \|\cdot - y\|^{-\sigma}\bigr)(x)\right|
  \le \frac{C}{\mathrm{boxDist}(B_t, B_s)^\sigma} \, q^d.
$$ -/
theorem exists_tensorChebyshev_rpow_kernel_bound {n : ℕ} (_hn : 1 ≤ n) {σ η : ℝ} (hσ : 0 < σ)
    (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Bt Bs : AxisBox n), IsAdmissibleBoxes Bt Bs η →
        ∀ (d : ℕ) (hd : 1 ≤ d),
          ∀ x ∈ Bt.toSet, ∀ y ∈ Bs.toSet,
            |‖y - x‖ ^ (-σ) -
                tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y| ≤
              (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by
  obtain ⟨K, hK_pos, hK⟩ := exists_poly_mul_ratio_pow_le (n := n) hη
  set ρ : ℝ := 1 + 1 / (2 * η)
  have hρ : 1 < ρ := by dsimp [ρ]; linarith [div_pos one_pos (mul_pos two_pos hη)]
  let C : ℝ := 8 * η * (2 : ℝ) ^ (σ / 2) * K
  refine ⟨C, by positivity, fun Bt Bs hadm d hd x hx y hy ↦ ?_⟩
  set Δ : ℝ := boxDist Bt.toSet Bs.toSet
  have hΔ : 0 < Δ := hadm.1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun a ↦ ‖y - a‖ ^ (-σ)
  have hf_cont : ContinuousOn f Bt.toSet := fun a ha ↦ by
    have hpos : 0 < ‖y - a‖ :=
      hΔ.trans_le ((norm_sub_rev a y).symm ▸ boxDist_le_norm ha hy)
    exact ((continuous_const.sub continuous_id).norm.continuousAt.rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  have hslice : ∀ (r : Fin n) (z : EuclideanSpace ℝ (Fin n)), z ∈ Bt.toSet →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
        (∀ t : Set.Icc (-1 : ℝ) 1,
          F (t.1 : ℂ) = (f (updateCoord z r (boxFromRef (Bt.lower r) (Bt.upper r) t.1)) : ℂ)) ∧
        ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ (2 : ℝ) ^ (σ / 2) / Δ ^ σ := fun r z hz ↦
    ⟨complexRpowSlice Bt σ r z y,
      differentiableOn_complexRpowSlice hη hadm σ r hz hy,
      fun t ↦ complexRpowSlice_ofReal hadm σ r hz hy t.2,
      fun _ hw ↦ norm_complexRpowSlice_le hη hσ hadm r hz hy hw⟩
  have hpre :
      4 * ((2 : ℝ) ^ (σ / 2) / Δ ^ σ) / (ρ - 1) = (8 * η * (2 : ℝ) ^ (σ / 2)) / Δ ^ σ := by
    have hρm1 : ρ - 1 = 1 / (2 * η) := by dsimp [ρ]; ring
    rw [hρm1]
    have hΔ_ne : Δ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hΔ σ).ne'
    field_simp [hη.ne', hΔ_ne]; ring
  rw [tensorChebyshevKernelInterp_def]
  calc |f x - tensorChebyshevInterp Bt d hd f x|
      ≤ (4 * ((2 : ℝ) ^ (σ / 2) / Δ ^ σ) / (ρ - 1)) *
          (∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) * ρ ^ (-((d - 1 : ℕ) : ℤ)) :=
          abs_sub_tensorChebyshevInterp_le Bt d hd hρ hf_cont hslice hx
    _ = ((8 * η * (2 : ℝ) ^ (σ / 2)) / Δ ^ σ) *
          ((∑ r : Fin n, (2 * (d : ℝ)) ^ (r : ℕ)) * ρ ^ (-((d - 1 : ℕ) : ℤ))) := by
          rw [hpre, mul_assoc]
    _ ≤ ((8 * η * (2 : ℝ) ^ (σ / 2)) / Δ ^ σ) * (K * ((4 * η) / (4 * η + 1)) ^ d) :=
          mul_le_mul_of_nonneg_left (hK d hd)
            (div_nonneg (by positivity) (Real.rpow_pos_of_pos hΔ σ).le)
    _ = (C / Δ ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by dsimp [C]; ring

/-- **Separable-weight kernel corollary**: multiplying the singular power kernel by bounded
separable weights $w_1(x) w_2(y)$ with $|w_1(x)| \le M_1$ and $|w_2(y)| \le M_2$ scales the
tensor-product Chebyshev approximation error by $M_1 M_2$. -/
theorem abs_weighted_rpow_kernel_sub_le {n : ℕ} {Bt Bs : AxisBox n} {σ η C M₁ M₂ : ℝ}
    (hC : ∀ (d : ℕ) (hd : 1 ≤ d), ∀ x ∈ Bt.toSet, ∀ y ∈ Bs.toSet,
      |‖y - x‖ ^ (-σ) -
          tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y| ≤
        (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {w₁ w₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw₁ : ∀ x ∈ Bt.toSet, |w₁ x| ≤ M₁) (hw₂ : ∀ y ∈ Bs.toSet, |w₂ y| ≤ M₂)
    (d : ℕ) (hd : 1 ≤ d) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Bt.toSet)
    (hy : y ∈ Bs.toSet) :
    |w₁ x * w₂ y * ‖y - x‖ ^ (-σ) -
        w₁ x * w₂ y *
          tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y| ≤
      M₁ * M₂ * (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by
  have hfac :
      w₁ x * w₂ y * ‖y - x‖ ^ (-σ) -
          w₁ x * w₂ y * tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y =
        (w₁ x * w₂ y) * (‖y - x‖ ^ (-σ) -
          tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y) := by ring
  rw [hfac, abs_mul, abs_mul]
  calc |w₁ x| * |w₂ y| *
        |‖y - x‖ ^ (-σ) - tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) x y|
      ≤ (M₁ * M₂) * ((C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d) :=
          mul_le_mul (mul_le_mul (hw₁ x hx) (hw₂ y hy) (abs_nonneg _) hM₁)
            (hC d hd x hx y hy) (abs_nonneg _) (mul_nonneg hM₁ hM₂)
    _ = M₁ * M₂ * (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by ring

/-- Weighted singular power kernel matrix block
$A_{ij} = \alpha_i \beta_j \|y_j - x_i\|^{-\sigma}$. -/
@[expose] noncomputable def rpowKernelBlock {n m_t m_s : ℕ} (σ : ℝ)
    (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (y : Fin m_s → EuclideanSpace ℝ (Fin n))
    (α : Fin m_t → ℝ) (β : Fin m_s → ℝ) : Matrix (Fin m_t) (Fin m_s) ℝ :=
  Matrix.of fun i j ↦ α i * β j * ‖y j - x i‖ ^ (-σ)

@[simp, grind =]
theorem rpowKernelBlock_apply {n m_t m_s : ℕ} (σ : ℝ)
    (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (y : Fin m_s → EuclideanSpace ℝ (Fin n))
    (α : Fin m_t → ℝ) (β : Fin m_s → ℝ) (i : Fin m_t) (j : Fin m_s) :
    rpowKernelBlock σ x y α β i j = α i * β j * ‖y j - x i‖ ^ (-σ) := rfl

/-- Explicit left low-rank factor $U \in \mathbb{R}^{m_t \times d^n}$ of the tensor-product
Chebyshev approximation, with entry $U_{i, \alpha} = \alpha_i \phi_\alpha(x_i)$. -/
@[expose] noncomputable def rpowKernelLeftFactor {n m_t : ℕ} (Bt : AxisBox n) (d : ℕ)
    (hd : 1 ≤ d) (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (α : Fin m_t → ℝ) :
    Matrix (Fin m_t) (Fin n → Fin d) ℝ :=
  Matrix.of fun i μ ↦ α i * tensorChebyshevBasis Bt d hd μ (x i)

@[simp, grind =]
theorem rpowKernelLeftFactor_apply {n m_t : ℕ} (Bt : AxisBox n) (d : ℕ) (hd : 1 ≤ d)
    (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (α : Fin m_t → ℝ)
    (i : Fin m_t) (μ : Fin n → Fin d) :
    rpowKernelLeftFactor Bt d hd x α i μ = α i * tensorChebyshevBasis Bt d hd μ (x i) := rfl

/-- Explicit right low-rank factor $V \in \mathbb{R}^{m_s \times d^n}$ of the tensor-product
Chebyshev approximation, with entry $V_{j, \alpha} = \beta_j \|y_j - \xi_\alpha\|^{-\sigma}$. -/
@[expose] noncomputable def rpowKernelRightFactor {n m_s : ℕ} (Bt : AxisBox n) (d : ℕ)
    (hd : 1 ≤ d) (σ : ℝ) (y : Fin m_s → EuclideanSpace ℝ (Fin n)) (β : Fin m_s → ℝ) :
    Matrix (Fin m_s) (Fin n → Fin d) ℝ :=
  Matrix.of fun j μ ↦ β j * ‖y j - tensorChebyshevNode Bt d hd μ‖ ^ (-σ)

@[simp, grind =]
theorem rpowKernelRightFactor_apply {n m_s : ℕ} (Bt : AxisBox n) (d : ℕ) (hd : 1 ≤ d) (σ : ℝ)
    (y : Fin m_s → EuclideanSpace ℝ (Fin n)) (β : Fin m_s → ℝ)
    (j : Fin m_s) (μ : Fin n → Fin d) :
    rpowKernelRightFactor Bt d hd σ y β j μ =
      β j * ‖y j - tensorChebyshevNode Bt d hd μ‖ ^ (-σ) := rfl

/-- Exact entrywise identification of `U * Vᵀ` with the weighted tensor-product Chebyshev
interpolant. -/
theorem rpowKernelLeftFactor_mul_transpose_apply {n m_t m_s : ℕ} (Bt : AxisBox n) (d : ℕ)
    (hd : 1 ≤ d) (σ : ℝ) (x : Fin m_t → EuclideanSpace ℝ (Fin n))
    (y : Fin m_s → EuclideanSpace ℝ (Fin n)) (α : Fin m_t → ℝ) (β : Fin m_s → ℝ)
    (i : Fin m_t) (j : Fin m_s) :
    (rpowKernelLeftFactor Bt d hd x α * (rpowKernelRightFactor Bt d hd σ y β)ᵀ) i j =
      α i * β j *
        tensorChebyshevKernelInterp Bt d hd (fun a b ↦ ‖b - a‖ ^ (-σ)) (x i) (y j) := by
  rw [Matrix.mul_apply, tensorChebyshevKernelInterp_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [rpowKernelLeftFactor_apply, Matrix.transpose_apply, rpowKernelRightFactor_apply]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius Block Error Theorem**: for any target points `x` in `Bt`, source points `y` in
`Bs`, weights `α, β`, and uniform entrywise kernel approximation bound, the explicit rank-at-most
$d^n$ factorization `U * Vᵀ` constructed from `rpowKernelLeftFactor` and `rpowKernelRightFactor`
approximates `rpowKernelBlock σ x y α β` in the Frobenius norm (`Matrix.Norms.Frobenius`) with
$$
  \|A - U V^{\mathsf{T}}\|_F
  \le \sqrt{\sum_i \alpha_i^2} \, \sqrt{\sum_j \beta_j^2} \,
      \frac{C}{\mathrm{boxDist}(B_t, B_s)^\sigma}
      \left(\frac{4 \eta}{4 \eta + 1}\right)^d.
$$ -/
theorem frobenius_norm_rpow_kernelBlock_sub_le {n m_t m_s : ℕ} {Bt Bs : AxisBox n} {σ η C : ℝ}
    (hC_nonneg : 0 ≤ C) (hη : 0 < η) (hadm : IsAdmissibleBoxes Bt Bs η)
    (hker : ∀ (d : ℕ) (hd : 1 ≤ d), ∀ a ∈ Bt.toSet, ∀ b ∈ Bs.toSet,
      |‖b - a‖ ^ (-σ) -
          tensorChebyshevKernelInterp Bt d hd (fun u v ↦ ‖v - u‖ ^ (-σ)) a b| ≤
        (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d)
    (d : ℕ) (hd : 1 ≤ d)
    (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, x i ∈ Bt.toSet)
    (y : Fin m_s → EuclideanSpace ℝ (Fin n)) (hy : ∀ j, y j ∈ Bs.toSet)
    (α : Fin m_t → ℝ) (β : Fin m_s → ℝ) :
    ‖rpowKernelBlock σ x y α β -
        rpowKernelLeftFactor Bt d hd x α * (rpowKernelRightFactor Bt d hd σ y β)ᵀ‖ ≤
      Real.sqrt (∑ i : Fin m_t, (α i) ^ 2) * Real.sqrt (∑ j : Fin m_s, (β j) ^ 2) *
        (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by
  set E : ℝ := (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d
  have hE_nn : 0 ≤ E :=
    mul_nonneg (div_nonneg hC_nonneg (Real.rpow_pos_of_pos hadm.1 σ).le) (by positivity)
  set D : Matrix (Fin m_t) (Fin m_s) ℝ :=
    rpowKernelBlock σ x y α β -
      rpowKernelLeftFactor Bt d hd x α * (rpowKernelRightFactor Bt d hd σ y β)ᵀ
  have hnorm_eq : ‖D‖ = Real.sqrt (∑ i : Fin m_t, ∑ j : Fin m_s, (D i j) ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hsum_le :
      ∑ i : Fin m_t, ∑ j : Fin m_s, (D i j) ^ 2 ≤
        (∑ i : Fin m_t, (α i) ^ 2) * (∑ j : Fin m_s, (β j) ^ 2) * E ^ 2 := by
    calc ∑ i : Fin m_t, ∑ j : Fin m_s, (D i j) ^ 2
        ≤ ∑ i : Fin m_t, ∑ j : Fin m_s, (α i) ^ 2 * (β j) ^ 2 * E ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hDij : D i j = α i * β j * (‖y j - x i‖ ^ (-σ) -
                  tensorChebyshevKernelInterp Bt d hd (fun u v ↦ ‖v - u‖ ^ (-σ)) (x i) (y j)) := by
                simp only [D, Matrix.sub_apply, rpowKernelBlock_apply,
                  rpowKernelLeftFactor_mul_transpose_apply]; ring
              have hsq_err :
                  (‖y j - x i‖ ^ (-σ) -
                    tensorChebyshevKernelInterp Bt d hd (fun u v ↦ ‖v - u‖ ^ (-σ)) (x i) (y j)) ^
                      2 ≤ E ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hker d hd (x i) (hx i) (y j) (hy j)) 2
              rw [hDij, mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_left hsq_err (by positivity)
      _ = (∑ i : Fin m_t, (α i) ^ 2) * (∑ j : Fin m_s, (β j) ^ 2) * E ^ 2 := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hnorm_eq]
  have hα : 0 ≤ ∑ i : Fin m_t, (α i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hβ : 0 ≤ ∑ j : Fin m_s, (β j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc Real.sqrt (∑ i : Fin m_t, ∑ j : Fin m_s, (D i j) ^ 2)
      ≤ Real.sqrt ((∑ i : Fin m_t, (α i) ^ 2) * (∑ j : Fin m_s, (β j) ^ 2) * E ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (∑ i : Fin m_t, (α i) ^ 2) * Real.sqrt (∑ j : Fin m_s, (β j) ^ 2) * E := by
          rw [Real.sqrt_mul (mul_nonneg hα hβ), Real.sqrt_mul hα, Real.sqrt_sq hE_nn]
    _ = Real.sqrt (∑ i : Fin m_t, (α i) ^ 2) * Real.sqrt (∑ j : Fin m_s, (β j) ^ 2) *
          (C / boxDist Bt.toSet Bs.toSet ^ σ) * ((4 * η) / (4 * η + 1)) ^ d := by dsimp [E]; ring

/-! ### 2. Touching-box non-admissibility examples -/

/-- The touching $1\mathrm{D}$ boxes $[0, 1]$ and $[1, 2]$ meet at $1$, so their separation
distance vanishes. -/
theorem boxDist_touching_Icc_eq_zero :
    let Bt : AxisBox 1 := ⟨![0], ![1], fun r ↦ by fin_cases r; norm_num⟩
    let Bs : AxisBox 1 := ⟨![1], ![2], fun r ↦ by fin_cases r; norm_num⟩
    boxDist Bt.toSet Bs.toSet = 0 := by
  intro Bt Bs
  refine le_antisymm ?_ (boxDist_nonneg Bt.toSet Bs.toSet)
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hp_t : p ∈ Bt.toSet := fun r ↦ by fin_cases r; simp [p, Bt]
  have hp_s : p ∈ Bs.toSet := fun r ↦ by fin_cases r; simp [p, Bs]
  simpa using boxDist_le_norm hp_t hp_s

/-- The touching $1\mathrm{D}$ boxes $[0, 1]$ and $[1, 2]$ fail `IsAdmissibleBoxes` for every
$\eta \in \mathbb{R}$. -/
theorem not_isAdmissibleBoxes_touching_Icc (η : ℝ) :
    let Bt : AxisBox 1 := ⟨![0], ![1], fun r ↦ by fin_cases r; norm_num⟩
    let Bs : AxisBox 1 := ⟨![1], ![2], fun r ↦ by fin_cases r; norm_num⟩
    ¬ IsAdmissibleBoxes Bt Bs η := by
  intro Bt Bs hadm
  have h0 : boxDist Bt.toSet Bs.toSet = 0 := boxDist_touching_Icc_eq_zero
  linarith [hadm.1]

end NumericalAnalysis

end
