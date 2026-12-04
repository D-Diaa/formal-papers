/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GaussianConvolution.HermiteHeat
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Generalized Multivariate and One-Dimensional Heat Kernels via Fourier Integrals

This module develops generalized Fourier-integral heat kernels associated with polynomial symbols
`W : MvPolynomial (Fin N) ℂ` on `EuclideanSpace ℝ (Fin N)` and `w : Polynomial ℂ` on `ℝ`:

1. `Fourier.genHeatKernel` and `Fourier.genHeatKernel1D`: Fourier-integral kernels for
   rapid-decay symbols `Fourier.IsRapidDecaySymbol` and `Fourier.IsRapidDecaySymbol1D`.
2. Coordinatewise product splitting, smoothness (`ContDiff ℝ ∞`), rapid `L¹` moment integrability,
   Fourier inversion symbol identities, differentiation under the integral sign, and
   specialization to `TauCeti.heatKernel (E := ℝ)`.

## Main declarations

* `Fourier.genHeatKernel`, `Fourier.genHeatKernel_def`, `Fourier.genHeatKernel1D`,
  `Fourier.genHeatKernel1D_def`, `Fourier.IsRapidDecaySymbol`,
  `Fourier.isRapidDecaySymbol_def`, `Fourier.IsRapidDecaySymbol.integrable_norm_exp`,
  `Fourier.IsRapidDecaySymbol1D`, `Fourier.isRapidDecaySymbol1D_def`,
  `Fourier.isRapidDecaySymbol1D_iff_isRapidDecaySymbol`,
  `Fourier.IsRapidDecaySymbol1D.integrable_norm_exp`.
* `Fourier.genHeatKernel_zero_dim`, `Fourier.isRapidDecaySymbol_even_pow_diag`,
  `Fourier.isRapidDecaySymbol_quadratic_diag`, `Fourier.isRapidDecaySymbol_quartic_diag`,
  `Fourier.isRapidDecaySymbol1D_even_pow`, `Fourier.isRapidDecaySymbol1D_quadratic`,
  `Fourier.isRapidDecaySymbol1D_quartic`.
* `Fourier.genHeatKernel_sum_eq_prod`, `Fourier.integrable_cexp_sum_toMvPolynomial`,
  `Fourier.iteratedDeriv_genHeatKernel_at`, `Fourier.iteratedDeriv_genHeatKernel`,
  `Fourier.genHeatKernel1D_smul_X_sq`, `Fourier.genHeatKernel_quadratic_eq_prod_heatKernel`.
* `Fourier.contDiff_genHeatKernel`, `Fourier.continuous_genHeatKernel`,
  `Fourier.integrable_genHeatKernel`, `Fourier.integrable_genHeatKernel_mul_schwartz`,
  `Fourier.fourier_genHeatKernel`, `Fourier.fourier_integral_genHeatKernel_mul_schwartz`.
* `Fourier.continuous_genHeatKernel1D`, `Fourier.contDiff_genHeatKernel1D`,
  `Fourier.integrable_abs_pow_mul_genHeatKernel1D`, `Fourier.integrable_genHeatKernel1D`,
  `Fourier.fourier_genHeatKernel1D`, `Fourier.iteratedDeriv_genHeatKernel1D_at`,
  `Fourier.iteratedDeriv_genHeatKernel1D_zero`,
  `Fourier.iteratedDeriv_integral_genHeatKernel1D_zero`,
  `Fourier.genHeatKernel_two_dim_quadratic_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators Convolution ContDiff ENNReal FourierTransform Nat NNReal SchwartzMap

namespace Fourier

section Definitions

/-- Multivariate generalized heat kernel associated to `W : MvPolynomial (Fin N) ℂ` on
`EuclideanSpace ℝ (Fin N)`: `(2π)⁻ᴺ ∫ p, exp (i ⟪p, z⟫_ℝ + W(i p)) dp`. -/
noncomputable def genHeatKernel {N : ℕ} (W : MvPolynomial (Fin N) ℂ)
    (z : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
    Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
      MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)

/-- Definitional unfolding of `Fourier.genHeatKernel`. -/
theorem genHeatKernel_def {N : ℕ} (W : MvPolynomial (Fin N) ℂ)
    (z : EuclideanSpace ℝ (Fin N)) :
    genHeatKernel W z = ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
      Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) := rfl

/-- One-dimensional generalized heat kernel associated to `w : Polynomial ℂ`. -/
noncomputable def genHeatKernel1D (w : Polynomial ℂ) (z : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ)))

/-- Definitional unfolding of `Fourier.genHeatKernel1D`. -/
theorem genHeatKernel1D_def (w : Polynomial ℂ) (z : ℝ) :
    genHeatKernel1D w z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ p : ℝ, Complex.exp
        (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))) := rfl

/-- Rapid-decay symbol condition for `W : MvPolynomial (Fin N) ℂ`: every polynomial weight
`‖p‖ ^ m * ‖exp (W (i p))‖` is Lebesgue integrable on `EuclideanSpace ℝ (Fin N)`. -/
def IsRapidDecaySymbol {N : ℕ} (W : MvPolynomial (Fin N) ℂ) : Prop :=
  ∀ m : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦
    ‖p‖ ^ m * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖) volume

/-- Definitional unfolding of `Fourier.IsRapidDecaySymbol`. -/
theorem isRapidDecaySymbol_def {N : ℕ} (W : MvPolynomial (Fin N) ℂ) :
    IsRapidDecaySymbol W ↔ ∀ m : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦
      ‖p‖ ^ m * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖)
        volume :=
  Iff.rfl

/-- An integrable rapid-decay symbol satisfies `Integrable (fun p ↦ ‖exp (W(i p))‖)`. -/
theorem IsRapidDecaySymbol.integrable_norm_exp {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦
      ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖) volume := by
  simpa only [pow_zero, one_mul] using hW 0

/-- Univariate rapid-decay symbol condition for `w : Polynomial ℂ`: every polynomial weight
`|p| ^ m * ‖exp (w (i p))‖` is Lebesgue integrable on `ℝ`. -/
def IsRapidDecaySymbol1D (w : Polynomial ℂ) : Prop :=
  ∀ m : ℕ, Integrable
    (fun p : ℝ ↦ |p| ^ m * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖) volume

/-- Definitional unfolding of `Fourier.IsRapidDecaySymbol1D`. -/
theorem isRapidDecaySymbol1D_def (w : Polynomial ℂ) :
    IsRapidDecaySymbol1D w ↔ ∀ m : ℕ, Integrable
      (fun p : ℝ ↦ |p| ^ m * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖) volume :=
  Iff.rfl

/-- Equivalence between univariate `IsRapidDecaySymbol1D w` and multivariate
`IsRapidDecaySymbol (w.toMvPolynomial (0 : Fin 1))`. -/
theorem isRapidDecaySymbol1D_iff_isRapidDecaySymbol (w : Polynomial ℂ) :
    IsRapidDecaySymbol1D w ↔ IsRapidDecaySymbol (w.toMvPolynomial (0 : Fin 1)) := by
  have heq : ∀ m : ℕ,
      Integrable
        (fun p : ℝ ↦ |p| ^ m * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖) volume ↔
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) ↦
        ‖p‖ ^ m * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ))
          (w.toMvPolynomial (0 : Fin 1)))‖) volume := fun m ↦ by
    have hnorm : ∀ p : ℝ,
        ‖WithLp.toLp 2 ((MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm p)‖ = |p| := by
      intro p; rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    have h1 := (PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb
      (g := fun p : EuclideanSpace ℝ (Fin 1) ↦
        ‖p‖ ^ m * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ))
          (w.toMvPolynomial (0 : Fin 1)))‖)
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
    have h2 :=
      (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.integrable_comp_emb
        (g := fun q : Fin 1 → ℝ ↦
          ‖WithLp.toLp 2 q‖ ^ m * ‖Complex.exp (MvPolynomial.eval
            (fun j ↦ Complex.I * ((WithLp.toLp 2 q) j : ℂ))
            (w.toMvPolynomial (0 : Fin 1)))‖)
        (MeasurableEquiv.piUnique _).symm.measurableEmbedding
    dsimp only [Function.comp_def] at h1 h2
    rw [← h1, ← h2]
    refine integrable_congr (ae_of_all _ fun p ↦ ?_)
    simp only [hnorm, MvPolynomial.eval_toMvPolynomial]
    rfl
  exact ⟨fun hw m ↦ (heq m).mp (hw m), fun hw m ↦ (heq m).mpr (hw m)⟩

/-- A univariate rapid-decay symbol satisfies `Integrable (fun p ↦ ‖exp (w (i p))‖)`. -/
theorem IsRapidDecaySymbol1D.integrable_norm_exp {w : Polynomial ℂ}
    (hw : IsRapidDecaySymbol1D w) :
    Integrable (fun p : ℝ ↦ ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖) volume := by
  simpa only [pow_zero, one_mul] using hw 0

end Definitions

section Multivariate

/-- In dimension `N = 0`, `genHeatKernel W z` equals `Complex.exp (W.coeff 0)`. -/
@[simp]
theorem genHeatKernel_zero_dim (W : MvPolynomial (Fin 0) ℂ) (z : EuclideanSpace ℝ (Fin 0)) :
    genHeatKernel W z = Complex.exp (W.coeff 0) := by
  have hinner : ∀ p : EuclideanSpace ℝ (Fin 0), (inner ℝ p z : ℂ) = 0 := fun p ↦ by
    simp [Subsingleton.elim p 0]
  have hW : W = MvPolynomial.C (W.coeff 0) := by
    ext d; simp [Subsingleton.elim d 0, MvPolynomial.coeff_C]
  have heval : ∀ p : EuclideanSpace ℝ (Fin 0),
      MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W = W.coeff 0 := fun _ ↦ by
    conv_lhs => rw [hW, MvPolynomial.eval_C]
  rw [genHeatKernel_def, pow_zero, inv_one, one_mul]
  simp_rw [hinner, heval, mul_zero, zero_add]
  rw [volume_euclideanSpace_eq_dirac, integral_dirac]

private lemma one_add_pow_le_two_pow_mul {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    (1 + r) ^ M ≤ 2 ^ M * (1 + r ^ M) := by
  calc (1 + r) ^ M ≤ (2 * max 1 r) ^ M :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left 1 r, le_max_right 1 r]) M
    _ = 2 ^ M * (max 1 r) ^ M := mul_pow _ _ _
    _ ≤ 2 ^ M * (1 + r ^ M) := by
        gcongr; rcases le_or_gt 1 r with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h.le, one_pow]; linarith [pow_nonneg hr M]

private lemma integrable_norm_pow_mul_exp_neg_mul_norm_sq {N : ℕ} {a : ℝ} (ha : 0 < a)
    (m : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦ ‖p‖ ^ m * Real.exp (-a * ‖p‖ ^ 2))
      volume := by
  refine ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin N)) (b := (a : ℂ))
    (by simpa using ha)).integrable_pow_mul volume m).congr (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [SchwartzMap.gaussian_apply, Complex.norm_exp,
    show -(a : ℂ) * (‖p‖ : ℂ) ^ 2 = ((-a * ‖p‖ ^ 2 : ℝ) : ℂ) from by push_cast; ring,
    Complex.ofReal_re]

/-- General even-power diagonal damping symbols `(-1)^(k-1) c ∑ X_j^(2k)` (`k ≥ 1`, `Re c > 0`)
are rapid-decay symbols on `EuclideanSpace ℝ (Fin N)`. -/
theorem isRapidDecaySymbol_even_pow_diag {N k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol
      ((-1 : ℂ) ^ (k - 1) • c • ∑ j : Fin N, MvPolynomial.X j ^ (2 * k)) := by
  intro m
  have hev : ∀ p : EuclideanSpace ℝ (Fin N),
      ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ))
        ((-1 : ℂ) ^ (k - 1) • c • ∑ j : Fin N, MvPolynomial.X j ^ (2 * k)))‖ =
        Real.exp (-c.re * ∑ j : Fin N, p j ^ (2 * k)) := fun p ↦ by
    have hI : (Complex.I : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k := by rw [pow_mul, Complex.I_sq]
    have hk1 : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ k = -1 := by
      rw [← pow_add, show (k - 1) + k = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C, map_sum]
    simp only [map_pow, MvPolynomial.eval_X, mul_pow, hI, ← Finset.mul_sum]
    rw [show (-1 : ℂ) ^ (k - 1) * (c * ((-1 : ℂ) ^ k * ∑ x : Fin N, (p x : ℂ) ^ (2 * k))) =
        ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ k) * c * ∑ x : Fin N, (p x : ℂ) ^ (2 * k) by ring,
      hk1, neg_one_mul, Complex.norm_exp,
      show (∑ j : Fin N, (p j : ℂ) ^ (2 * k)) =
        ((∑ j : Fin N, p j ^ (2 * k) : ℝ) : ℂ) from by push_cast; rfl,
      neg_mul, Complex.neg_re, Complex.re_mul_ofReal, neg_mul]
  simp_rw [hev]
  refine ((integrable_norm_pow_mul_exp_neg_mul_norm_sq hc m).const_mul
    (Real.exp (c.re * N))).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ∑ j : Fin N, p j ^ 2 ≤ (N : ℝ) + ∑ j : Fin N, p j ^ (2 * k) := by
    calc ∑ j : Fin N, p j ^ 2 ≤ ∑ j : Fin N, (1 + p j ^ (2 * k)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hp2k : 0 ≤ p j ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
            rcases le_or_gt |p j| 1 with hj | hj
            · linarith [(sq_abs (p j)).symm ▸ pow_le_one₀ (abs_nonneg _) hj]
            · have hpk : p j ^ (2 * k) = |p j| ^ (2 * k) := by
                rw [pow_mul, ← sq_abs, ← pow_mul]
              rw [← sq_abs (p j), hpk]
              linarith [pow_le_pow_right₀ hj.le (by omega : 2 ≤ 2 * k)]
      _ = (N : ℝ) + ∑ j : Fin N, p j ^ (2 * k) := by simp [Finset.sum_add_distrib]
  have hnorm_sq : ‖p‖ ^ 2 = ∑ j : Fin N, p j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  calc ‖p‖ ^ m * Real.exp (-c.re * ∑ j : Fin N, p j ^ (2 * k))
      ≤ ‖p‖ ^ m * Real.exp (c.re * N - c.re * ‖p‖ ^ 2) := by
        gcongr; rw [hnorm_sq]; nlinarith [hc]
    _ = Real.exp (c.re * N) * (‖p‖ ^ m * Real.exp (-c.re * ‖p‖ ^ 2)) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring

/-- Quadratic diagonal Gaussian symbols `c • ∑ j, X_j^2` (`0 < c.re`) satisfy
`IsRapidDecaySymbol`. -/
theorem isRapidDecaySymbol_quadratic_diag {N : ℕ} {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol (c • ∑ j : Fin N, MvPolynomial.X j ^ 2) := by
  simpa using isRapidDecaySymbol_even_pow_diag (N := N) (k := 1) le_rfl hc

/-- Quartic diagonal damping symbols `-c • ∑ j, X_j^4` (`0 < c.re`) satisfy
`IsRapidDecaySymbol`. -/
theorem isRapidDecaySymbol_quartic_diag {N : ℕ} {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol (-c • ∑ j : Fin N, MvPolynomial.X j ^ 4) := by
  simpa [show 2 * 2 = 4 by norm_num, neg_smul] using
    isRapidDecaySymbol_even_pow_diag (N := N) (k := 2) (by omega) hc

/-- Univariate even-power damping symbols `(-1)^(k-1) c X^(2k)` (`k ≥ 1`, `Re c > 0`)
are rapid-decay symbols on `ℝ`. -/
theorem isRapidDecaySymbol1D_even_pow {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol1D ((-1 : ℂ) ^ (k - 1) • c • Polynomial.X ^ (2 * k)) := by
  rw [isRapidDecaySymbol1D_iff_isRapidDecaySymbol]
  have hmv :
      ((-1 : ℂ) ^ (k - 1) • c • (Polynomial.X : Polynomial ℂ) ^ (2 * k)).toMvPolynomial
          (0 : Fin 1) =
        (-1 : ℂ) ^ (k - 1) • c • ∑ j : Fin 1, MvPolynomial.X j ^ (2 * k) := by
    simp [map_smul]
  rw [hmv]
  exact isRapidDecaySymbol_even_pow_diag hk hc

/-- Univariate quadratic Gaussian symbols `c • X^2` (`0 < c.re`) satisfy
`IsRapidDecaySymbol1D`. -/
theorem isRapidDecaySymbol1D_quadratic {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol1D (c • Polynomial.X ^ 2) := by
  simpa using isRapidDecaySymbol1D_even_pow (k := 1) le_rfl hc

/-- Univariate quartic damping symbols `-c • X^4` (`0 < c.re`) satisfy
`IsRapidDecaySymbol1D`. -/
theorem isRapidDecaySymbol1D_quartic {c : ℂ} (hc : 0 < c.re) :
    IsRapidDecaySymbol1D (-c • Polynomial.X ^ 4) := by
  simpa [show 2 * 2 = 4 by norm_num, neg_smul] using
    isRapidDecaySymbol1D_even_pow (k := 2) (by omega) hc

private lemma cexp_sum_toMvPolynomial_eq_prod {N : ℕ} (w : Fin N → Polynomial ℂ)
    (z : EuclideanSpace ℝ (Fin N)) (q : Fin N → ℝ) :
    Complex.exp (Complex.I * (inner ℝ (WithLp.toLp 2 q) z : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * ((WithLp.toLp 2 q) j : ℂ))
          (∑ j : Fin N, (w j).toMvPolynomial j)) =
      ∏ j : Fin N, Complex.exp
        (Complex.I * (q j : ℂ) * (z j : ℂ) + (w j).eval (Complex.I * (q j : ℂ))) := by
  have hinner :
      (inner ℝ (WithLp.toLp 2 q) z : ℂ) = ∑ j : Fin N, (q j : ℂ) * (z j : ℂ) := by
    rw [PiLp.inner_apply]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hinner, map_sum, show (fun j ↦ Complex.I * ((WithLp.toLp 2 q) j : ℂ)) =
    fun j ↦ Complex.I * (q j : ℂ) from rfl]
  simp_rw [MvPolynomial.eval_toMvPolynomial]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by ring_nf

/-- Product splitting of `genHeatKernel` for coordinatewise univariate symbols. -/
theorem genHeatKernel_sum_eq_prod {N : ℕ} (w : Fin N → Polynomial ℂ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    genHeatKernel (∑ j : Fin N, (w j).toMvPolynomial j) (x - y) =
      ∏ j : Fin N, genHeatKernel1D (w j) (x j - y j) := by
  rw [genHeatKernel_def, ← (PiLp.volume_preserving_toLp (Fin N)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  dsimp only [Function.comp_def]
  rw [show (fun q : Fin N → ℝ ↦
      Complex.exp (Complex.I * (inner ℝ (WithLp.toLp 2 q) (x - y) : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * ((WithLp.toLp 2 q) j : ℂ))
          (∑ j : Fin N, (w j).toMvPolynomial j))) =
      fun q ↦ ∏ j : Fin N, Complex.exp (Complex.I * (q j : ℂ) * ((x j - y j : ℝ) : ℂ) +
        (w j).eval (Complex.I * (q j : ℂ))) from
    funext fun q ↦ by simpa [PiLp.sub_apply] using cexp_sum_toMvPolynomial_eq_prod w (x - y) q,
    MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin N ↦ ℝ)
      (fun j (p : ℝ) ↦ Complex.exp (Complex.I * (p : ℂ) * ((x j - y j : ℝ) : ℂ) +
        (w j).eval (Complex.I * (p : ℂ))))]
  simp_rw [genHeatKernel1D_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]

/-- Integrability of the multivariate integrand for coordinatewise univariate symbols whenever
each 1D factor is integrable. -/
theorem integrable_cexp_sum_toMvPolynomial {N : ℕ} (w : Fin N → Polynomial ℂ)
    (hw : ∀ j : Fin N,
      Integrable (fun p : ℝ ↦ Complex.exp ((w j).eval (Complex.I * (p : ℂ)))) volume)
    (z : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ))
          (∑ j : Fin N, (w j).toMvPolynomial j))) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  dsimp only [Function.comp_def]
  rw [show (fun q : Fin N → ℝ ↦
      Complex.exp (Complex.I * (inner ℝ (WithLp.toLp 2 q) z : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * ((WithLp.toLp 2 q) j : ℂ))
          (∑ j : Fin N, (w j).toMvPolynomial j))) =
      fun q ↦ ∏ j : Fin N, Complex.exp (Complex.I * (q j : ℂ) * (z j : ℂ) +
        (w j).eval (Complex.I * (q j : ℂ))) from funext (cexp_sum_toMvPolynomial_eq_prod w z)]
  refine Integrable.fintype_prod (f := fun j (p : ℝ) ↦ Complex.exp
    (Complex.I * (p : ℂ) * (z j : ℂ) + (w j).eval (Complex.I * (p : ℂ)))) fun j ↦ ?_
  refine (hw j).norm.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Complex.exp_add, norm_mul,
    show Complex.I * (p : ℂ) * (z j : ℂ) = (((p * z j : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma hasTemperateGrowth_eval_mul {N : ℕ} (c : ℂ) (W : MvPolynomial (Fin N) ℂ) :
    (fun p : EuclideanSpace ℝ (Fin N) ↦
      MvPolynomial.eval (fun j ↦ c * (p j : ℂ)) W).HasTemperateGrowth := by
  induction W using MvPolynomial.induction_on with
  | C a => simp [Function.HasTemperateGrowth.const]
  | add P Q hP hQ => simpa [MvPolynomial.eval_add] using hP.fun_add hQ
  | mul_X P j hP =>
    simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hP.fun_mul ((Function.HasTemperateGrowth.const c).fun_mul
        (Complex.hasTemperateGrowth_ofReal.comp ((EuclideanSpace.proj j).hasTemperateGrowth)))

private lemma norm_pow_mul_cexp_inner_le {N : ℕ} (W : MvPolynomial (Fin N) ℂ)
    (l : Fin N) (k : ℕ) (z : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin N)) :
    ‖(Complex.I * (p l : ℂ)) ^ k *
        Complex.exp (Complex.I * (inner ℝ p (z + t • EuclideanSpace.single l 1) : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖ ≤
      ‖p‖ ^ k * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖ := by
  rw [norm_mul, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.exp_add, norm_mul,
    show Complex.I * (inner ℝ p (z + t • EuclideanSpace.single l 1) : ℂ) =
      ((inner ℝ p (z + t • EuclideanSpace.single l 1) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le p l) k) (norm_nonneg _)

private lemma integrable_pow_mul_cexp_sym {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (l : Fin N) (k : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (s : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦ (Complex.I * (p l : ℂ)) ^ k *
      Complex.exp (Complex.I * (inner ℝ p (z + s • EuclideanSpace.single l 1) : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)) volume := by
  refine (hW k).mono' ?_ (ae_of_all _ fun p ↦ norm_pow_mul_cexp_inner_le W l k z s p)
  exact ((continuous_const.fun_mul (Complex.continuous_ofReal.comp
    (PiLp.continuous_apply 2 _ l))).pow k |>.fun_mul
      ((continuous_const.fun_mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))).fun_add
          (hasTemperateGrowth_eval_mul Complex.I W).1.continuous).cexp).aestronglyMeasurable

/-- Differentiation under the integral sign at arbitrary `s : ℝ` along coordinate `l`. -/
theorem iteratedDeriv_genHeatKernel_at {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (l : Fin N) (i : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (s : ℝ) :
    iteratedDeriv i (fun t : ℝ ↦ genHeatKernel W (z + t • EuclideanSpace.single l 1)) s =
      ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
        (Complex.I * (p l : ℂ)) ^ i *
          Complex.exp (Complex.I * (inner ℝ p (z + s • EuclideanSpace.single l 1) : ℂ) +
            MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) := by
  induction i generalizing s with
  | zero => simp [genHeatKernel_def]
  | succ i ih =>
    rw [iteratedDeriv_succ, show (iteratedDeriv i fun t : ℝ ↦
        genHeatKernel W (z + t • EuclideanSpace.single l 1)) =
      fun t ↦ ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
        (Complex.I * (p l : ℂ)) ^ i *
          Complex.exp (Complex.I * (inner ℝ p (z + t • EuclideanSpace.single l 1) : ℂ) +
            MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) from funext ih]
    let F : ℝ → EuclideanSpace ℝ (Fin N) → ℂ := fun t p ↦ (Complex.I * (p l : ℂ)) ^ i *
      Complex.exp (Complex.I * (inner ℝ p (z + t • EuclideanSpace.single l 1) : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)
    let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℂ := fun t p ↦ (Complex.I * (p l : ℂ)) ^ (i + 1) *
      Complex.exp (Complex.I * (inner ℝ p (z + t • EuclideanSpace.single l 1) : ℂ) +
        MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)
    have hder : HasDerivAt (fun t : ℝ ↦ ∫ p, F t p) (∫ p, F' s p) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
        (Eventually.of_forall fun t ↦ (integrable_pow_mul_cexp_sym hW l i z t).aestronglyMeasurable)
        (integrable_pow_mul_cexp_sym hW l i z s)
        (integrable_pow_mul_cexp_sym hW l (i + 1) z s).aestronglyMeasurable
        (ae_of_all _ fun p t _ ↦ norm_pow_mul_cexp_inner_le W l (i + 1) z t p)
        (hW (i + 1)) (ae_of_all _ fun p t _ ↦ ?_)).2
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I *
          (inner ℝ p (z + u • EuclideanSpace.single l 1) : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) (Complex.I * (p l : ℂ)) t := by
        simp_rw [show ∀ u : ℝ, (inner ℝ p (z + u • EuclideanSpace.single l 1) : ℂ) =
            (inner ℝ p z : ℂ) + (u : ℂ) * (p l : ℂ) from fun u ↦ by
          rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp]
        simpa [mul_assoc] using ((((Complex.ofRealCLM.hasDerivAt).mul_const (p l : ℂ)).const_add
          (inner ℝ p z : ℂ)).const_mul Complex.I).add_const
            (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)
      convert (hlin.cexp.const_mul ((Complex.I * (p l : ℂ)) ^ i)) using 1
      dsimp only [F']; rw [pow_succ]; ring
    rw [(hder.const_mul _).deriv]

/-- Differentiation under the integral sign for `genHeatKernel` at `z`. -/
theorem iteratedDeriv_genHeatKernel {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (l : Fin N) (i : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    iteratedDeriv i (fun s : ℝ ↦ genHeatKernel W (z + s • EuclideanSpace.single l 1)) 0 =
      ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N), (Complex.I * (p l : ℂ)) ^ i *
        Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) := by
  simpa using iteratedDeriv_genHeatKernel_at hW l i z 0

/-- 1D Gaussian specialization of `genHeatKernel1D` to `TauCeti.heatKernel (E := ℝ)`. -/
theorem genHeatKernel1D_smul_X_sq {t : ℝ} (ht : 0 < t) (z : ℝ) :
    genHeatKernel1D ((t : ℂ) • Polynomial.X ^ 2) z =
      (TauCeti.heatKernel (E := ℝ) t z : ℂ) := by
  rw [genHeatKernel1D_def]
  have hint : (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) +
        ((t : ℂ) • Polynomial.X ^ 2).eval (Complex.I * (p : ℂ)))) =
      fun p : ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * (p : ℂ)) *
        Complex.exp (-(t : ℂ) * (p : ℂ) ^ 2) := by
    ext p; rw [← Complex.exp_add]; congr 1
    simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
      mul_pow, Complex.I_sq]; ring
  rw [hint, fourierIntegral_gaussian (by simpa using ht) (z : ℂ),
    ProbabilityTheory.heatKernel_real_apply ht z]
  have hpi_r : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / t) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 * Real.pi * t : ℝ) = 2 ^ 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul Real.pi_pos.le t]
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]
  have hpi : ((2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt (4 * Real.pi * t) : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    calc (2 * (Real.pi : ℂ))⁻¹ * (Real.sqrt (Real.pi / t) : ℂ)
        = (((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by push_cast; rfl
      _ = _ := by rw [hpi_r]; push_cast; rfl
  have hexp : Complex.exp (-(z : ℂ) ^ 2 / (4 * (t : ℂ))) =
      (Real.exp (-(z ^ 2) / (4 * t)) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [← mul_assoc, hpi, hexp]; push_cast; rfl

/-- Multivariate Gaussian specialization of `genHeatKernel` to products of
`TauCeti.heatKernel (E := ℝ)`. -/
theorem genHeatKernel_quadratic_eq_prod_heatKernel {N : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin N)) :
    genHeatKernel ((t : ℂ) • ∑ j : Fin N, MvPolynomial.X j ^ 2) (x - y) =
      ∏ j : Fin N, (TauCeti.heatKernel (E := ℝ) t (x j - y j) : ℂ) := by
  have hsum : ((t : ℂ) • ∑ j : Fin N, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin N) ℂ)) =
      ∑ j : Fin N, ((t : ℂ) • (Polynomial.X ^ 2 : Polynomial ℂ)).toMvPolynomial j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]
  rw [hsum, genHeatKernel_sum_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ genHeatKernel1D_smul_X_sq ht (x j - y j)

private lemma integrable_pow_mul_norm_symbol {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (m : ℕ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ ‖η‖ ^ m * ‖Complex.exp
      (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W)‖) volume := by
  have hsm : Integrable (fun p : EuclideanSpace ℝ (Fin N) ↦
      ‖p‖ ^ m * ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖)
      (Measure.map (fun x : EuclideanSpace ℝ (Fin N) ↦ (2 * Real.pi) • x) volume) := by
    rw [Measure.map_addHaar_smul volume (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
    exact (hW m).smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ ‖(2 * Real.pi) • η‖ ^ m *
      ‖Complex.exp (MvPolynomial.eval
        (fun j ↦ Complex.I * (((2 * Real.pi) • η) j : ℂ)) W)‖) volume :=
    (integrable_map_measure ((continuous_norm.pow m).fun_mul
      (hasTemperateGrowth_eval_mul Complex.I W).1.continuous.cexp.norm).aestronglyMeasurable
      (continuous_const_smul (2 * Real.pi)).aemeasurable).mp hsm
  refine (hcomp.const_mul ((2 * Real.pi)⁻¹ ^ m)).mono' ((continuous_norm.pow m |>.fun_mul
    (hasTemperateGrowth_eval_mul (2 * Real.pi * Complex.I)
      W).1.continuous.cexp.norm).aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
  have hpi : 0 < 2 * Real.pi := by positivity
  have heq : MvPolynomial.eval (fun j ↦ Complex.I * (((2 * Real.pi) • η) j : ℂ)) W =
      MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W :=
    congrArg (MvPolynomial.eval · W) (funext fun j ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring)
  rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg hpi.le, mul_pow, heq,
    ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi.ne', one_pow, one_mul]

private lemma integrable_pow_mul_iteratedFDeriv_symbol {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (k n : ℕ) :
    Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
      ‖η‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : EuclideanSpace ℝ (Fin N) ↦
        Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (x j : ℂ)) W)) η‖)
      volume := by
  let g : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    MvPolynomial.eval (fun j ↦ (2 * Real.pi * Complex.I) * (x j : ℂ)) W
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_eval_mul (2 * Real.pi * Complex.I) W
  obtain ⟨k₁, C₁, _, h₁⟩ := hg.norm_iteratedFDeriv_le_uniform n
  let C : ℝ := (n ! : ℝ) * (1 + C₁) ^ n
  let M : ℕ := k + k₁ * n
  have hpow_int : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦
      C * (2 ^ M * (‖η‖ ^ k + ‖η‖ ^ (k + M))) * ‖Complex.exp (g η)‖) volume :=
    (((integrable_pow_mul_norm_symbol hW k).const_mul (C * 2 ^ M)).add
      ((integrable_pow_mul_norm_symbol hW (k + M)).const_mul (C * 2 ^ M))).congr
        (ae_of_all _ fun η ↦ by dsimp only [Pi.add_apply]; ring)
  have hexp_cd : ContDiff ℝ ∞ (Complex.exp ∘ g) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp hg.1
  refine hpow_int.mono' ((continuous_norm.pow k).fun_mul
    (hexp_cd.continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
    (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i g η‖ ≤ ((1 + C₁) * (1 + ‖η‖) ^ k₁) ^ i := fun i _ hin ↦
    (h₁ i hin η).trans ((by gcongr; linarith : C₁ * (1 + ‖η‖) ^ k₁ ≤ _).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith [norm_nonneg η]))) (by omega)))
  have hcomp := norm_iteratedFDeriv_comp_le ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ)
    hg.1 (mod_cast le_top) η (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (g η)).le) hD
  have h1p := one_add_pow_le_two_pow_mul (norm_nonneg η) M
  have hpow_le : (1 + ‖η‖) ^ (k₁ * n) ≤ (1 + ‖η‖) ^ M :=
    pow_le_pow_right₀ (by linarith [norm_nonneg η]) (Nat.le_add_left _ _)
  calc ‖η‖ ^ k * ‖iteratedFDeriv ℝ n (Complex.exp ∘ g) η‖
      ≤ ‖η‖ ^ k * ((n ! : ℝ) * ‖Complex.exp (g η)‖ * ((1 + C₁) * (1 + ‖η‖) ^ k₁) ^ n) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
    _ = ‖η‖ ^ k * (C * (1 + ‖η‖) ^ (k₁ * n) * ‖Complex.exp (g η)‖) := by
        dsimp only [C]; rw [mul_pow, ← pow_mul]; ring
    _ ≤ ‖η‖ ^ k * (C * (1 + ‖η‖) ^ M * ‖Complex.exp (g η)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
    _ ≤ ‖η‖ ^ k * (C * (2 ^ M * (1 + ‖η‖ ^ M)) * ‖Complex.exp (g η)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1p (by positivity)) (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
    _ = C * (2 ^ M * (‖η‖ ^ k + ‖η‖ ^ (k + M))) * ‖Complex.exp (g η)‖ := by rw [pow_add]; ring

private lemma genHeatKernel_eq_fourierInv_symbol {N : ℕ} (W : MvPolynomial (Fin N) ℂ) :
    genHeatKernel W = 𝓕⁻ (fun η : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W)) := by
  ext z
  rw [genHeatKernel_def, Real.fourierInv_eq']
  have hsmul := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (fun p : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
      MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)) (2 * Real.pi) (hR := by positivity)
  rw [finrank_euclideanSpace_fin] at hsmul
  have hsmulC : ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
        Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) =
      ∫ η : EuclideanSpace ℝ (Fin N),
        Complex.exp (Complex.I * (inner ℝ ((2 * Real.pi) • η) z : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (((2 * Real.pi) • η) j : ℂ)) W) := by
    rw [show ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
        Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
          MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) =
        (((2 * Real.pi) ^ N)⁻¹ : ℝ) • ∫ p : EuclideanSpace ℝ (Fin N),
          Complex.exp (Complex.I * (inner ℝ p z : ℂ) +
            MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W) from by
        rw [Complex.real_smul]; push_cast; rfl, ← hsmul]
  rw [hsmulC]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, ← Complex.exp_add, inner_smul_left, starRingEnd_apply, star_trivial,
    PiLp.smul_apply]
  congr 2
  · push_cast; ring
  · exact congrArg (MvPolynomial.eval · W) (funext fun j ↦ by push_cast; ring)

/-- Smoothness of `genHeatKernel W` for rapid-decay symbols `W`. -/
theorem contDiff_genHeatKernel {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) : ContDiff ℝ ∞ (genHeatKernel W) := by
  rw [show genHeatKernel W = fun z ↦ (𝓕 fun η : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W)) (-z) from
    funext fun z ↦ by rw [genHeatKernel_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg]]
  exact (Real.contDiff_fourier (N := (⊤ : ℕ∞))
    (fun m _ ↦ integrable_pow_mul_norm_symbol hW m)).comp contDiff_neg

/-- Continuity of `genHeatKernel W` for rapid-decay symbols `W`. -/
theorem continuous_genHeatKernel {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) : Continuous (genHeatKernel W) :=
  (contDiff_genHeatKernel hW).continuous

/-- Integrability of `genHeatKernel W` on `EuclideanSpace ℝ (Fin N)` for rapid-decay symbols. -/
theorem integrable_genHeatKernel {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) : Integrable (genHeatKernel W) volume := by
  let σ : EuclideanSpace ℝ (Fin N) → ℂ := fun η ↦
    Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W)
  have hσ_cd : ContDiff ℝ ∞ σ := ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (hasTemperateGrowth_eval_mul (2 * Real.pi * Complex.I) W).1
  have hσ_int : ∀ k n : ℕ, (k : ℕ∞) ≤ ⊤ → (n : ℕ∞) ≤ ⊤ →
      Integrable (fun η ↦ ‖η‖ ^ k * ‖iteratedFDeriv ℝ n σ η‖) volume :=
    fun k n _ _ ↦ integrable_pow_mul_iteratedFDeriv_symbol hW k n
  have h0 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (⊤ : ℕ∞)) (N := (⊤ : ℕ∞)) hσ_cd
    hσ_int (k := 0) (n := 0) le_top le_top
  have hN := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (⊤ : ℕ∞)) (N := (⊤ : ℕ∞)) hσ_cd
    hσ_int (k := 0) (n := N + 1) le_top le_top
  let C₀ := (2 * Real.pi) ^ 0 * (2 * (0 : ℝ) + 2) ^ 0 *
    ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (0 + 1),
      ∫ η, ‖η‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ η‖
  let C₁ := (2 * Real.pi) ^ 0 * (2 * (0 : ℝ) + 2) ^ (N + 1) *
    ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (N + 1 + 1),
      ∫ η, ‖η‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ η‖
  have hC0 : 0 ≤ C₀ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  have hC1 : 0 ≤ C₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  refine ((integrable_one_add_norm (E := EuclideanSpace ℝ (Fin N)) (r := (N + 1 : ℝ))
    (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul (2 ^ (N + 1) * (C₀ + C₁))).mono'
      (continuous_genHeatKernel hW).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [show genHeatKernel W x = 𝓕 σ (-x) from by
    rw [genHeatKernel_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg],
    show (-(N + 1 : ℝ)) = -((N + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have hA0 : ‖𝓕 σ (-x)‖ ≤ C₀ := by
    have := h0 (-x); rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans_eq (by simp [C₀])
  have hAN : ‖x‖ ^ (N + 1) * ‖𝓕 σ (-x)‖ ≤ C₁ := by
    have := hN (-x); rw [norm_iteratedFDeriv_zero, norm_neg] at this
    exact this.trans_eq (by simp [C₁])
  calc ‖𝓕 σ (-x)‖ * (1 + ‖x‖) ^ (N + 1)
      ≤ ‖𝓕 σ (-x)‖ * (2 ^ (N + 1) * (1 + ‖x‖ ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (norm_nonneg x) (N + 1))
          (norm_nonneg _)
    _ = 2 ^ (N + 1) * (‖𝓕 σ (-x)‖ + ‖x‖ ^ (N + 1) * ‖𝓕 σ (-x)‖) := by ring
    _ ≤ 2 ^ (N + 1) * (C₀ + C₁) := by gcongr

/-- Integrability of `y ↦ genHeatKernel W (x - y) * F y` for Schwartz `F`. -/
theorem integrable_genHeatKernel_mul_schwartz {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (F : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin N) ↦ genHeatKernel W (x - y) * F y) volume := by
  let C : ℝ := ((2 * Real.pi) ^ N)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin N),
    ‖Complex.exp (MvPolynomial.eval (fun j ↦ Complex.I * (p j : ℂ)) W)‖
  refine (F.integrable.norm.const_mul C).mono'
    (((continuous_genHeatKernel hW).comp (continuous_const.sub continuous_id)).mul
      F.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, genHeatKernel_def, norm_mul, norm_inv, norm_pow, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)) (norm_nonneg _)
  congr 1; ext p
  rw [Complex.exp_add, norm_mul,
    show Complex.I * (inner ℝ p (x - y) : ℂ) = ((inner ℝ p (x - y) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Fourier transform of `genHeatKernel W`:
`𝓕 (genHeatKernel W) ξ = Complex.exp (W (2π i ξ))`. -/
theorem fourier_genHeatKernel {N : ℕ} {W : MvPolynomial (Fin N) ℂ} (hW : IsRapidDecaySymbol W)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (genHeatKernel W) ξ =
      Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (ξ j : ℂ)) W) := by
  let σ : EuclideanSpace ℝ (Fin N) → ℂ := fun η ↦
    Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (η j : ℂ)) W)
  have hσ_cont : Continuous σ := (hasTemperateGrowth_eval_mul (2 * Real.pi * Complex.I)
    W).1.continuous.cexp
  have hσ_int : Integrable σ volume := (integrable_norm_iff hσ_cont.aestronglyMeasurable).mp
    (by simpa [σ] using integrable_pow_mul_norm_symbol hW 0)
  have hF_int : Integrable (𝓕 σ) volume := by
    rw [show 𝓕 σ = fun x ↦ genHeatKernel W (-x) from funext fun x ↦ by
      rw [genHeatKernel_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg, neg_neg]]
    exact (integrable_genHeatKernel hW).comp_neg
  simpa [σ, genHeatKernel_eq_fourierInv_symbol W] using
    congrFun (hσ_cont.fourier_fourierInv_eq hσ_int hF_int) ξ

/-- Fourier symbol identity for convolution of `genHeatKernel W` with a Schwartz function `F`. -/
theorem fourier_integral_genHeatKernel_mul_schwartz {N : ℕ} {W : MvPolynomial (Fin N) ℂ}
    (hW : IsRapidDecaySymbol W) (F : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin N) ↦ ∫ y, genHeatKernel W (x - y) * F y) ξ =
      Complex.exp (MvPolynomial.eval (fun j ↦ 2 * Real.pi * Complex.I * (ξ j : ℂ)) W) *
        𝓕 F ξ := by
  have hconv : (fun x : EuclideanSpace ℝ (Fin N) ↦ ∫ y, genHeatKernel W (x - y) * F y) =
      (genHeatKernel W) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (F : EuclideanSpace ℝ (Fin N) → ℂ) := by
    ext x; rw [MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.mul_apply']
    simpa only [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
      (fun y : EuclideanSpace ℝ (Fin N) ↦ genHeatKernel W y * F (x - y)) volume x)
  rw [hconv, Real.fourier_mul_convolution_eq (integrable_genHeatKernel hW) F.integrable ξ,
    fourier_genHeatKernel hW ξ, SchwartzMap.fourier_coe]

end Multivariate

section Univariate

private lemma norm_I_mul_pow_cexp_1D (w : Polynomial ℂ) (k : ℕ) (z p : ℝ) :
    ‖(Complex.I * (p : ℂ)) ^ k *
        Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ)))‖ =
      |p| ^ k * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖ := by
  rw [norm_mul, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.exp_add, norm_mul,
    show Complex.I * (p : ℂ) * (z : ℂ) = ((p * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma hasTemperateGrowth_eval_mul_1D (c : ℂ) (w : Polynomial ℂ) :
    (fun p : ℝ ↦ w.eval (c * (p : ℂ))).HasTemperateGrowth := by
  induction w using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [Polynomial.eval_add] using hP.fun_add hQ
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using (Function.HasTemperateGrowth.const a).fun_mul
      (((Function.HasTemperateGrowth.const c).fun_mul Complex.hasTemperateGrowth_ofReal).pow n)

private lemma integrable_pow_mul_norm_symbol1D {w : Polynomial ℂ} (hw : IsRapidDecaySymbol1D w)
    (m : ℕ) :
    Integrable (fun η : ℝ ↦
      |η| ^ m * ‖Complex.exp (w.eval (2 * Real.pi * Complex.I * (η : ℂ)))‖) volume := by
  have hsm : Integrable (fun p : ℝ ↦
      |p| ^ m * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖)
      (Measure.map (fun x : ℝ ↦ (2 * Real.pi) • x) volume) := by
    rw [Measure.map_addHaar_smul volume (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
    exact (hw m).smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun η : ℝ ↦ |2 * Real.pi * η| ^ m *
      ‖Complex.exp (w.eval (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)))‖) volume :=
    (integrable_map_measure ((continuous_abs.pow m).fun_mul
      (hasTemperateGrowth_eval_mul_1D Complex.I w).1.continuous.cexp.norm).aestronglyMeasurable
      (continuous_const_smul (2 * Real.pi)).aemeasurable).mp hsm
  refine (hcomp.const_mul ((2 * Real.pi)⁻¹ ^ m)).mono' ((continuous_abs.pow m |>.fun_mul
    (hasTemperateGrowth_eval_mul_1D (2 * Real.pi * Complex.I)
      w).1.continuous.cexp.norm).aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.norm_of_nonneg (by positivity), abs_mul, abs_of_pos hpi, mul_pow,
    show Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (η : ℂ) by
      push_cast; ring,
    ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpi.ne', one_pow, one_mul]

private lemma integrable_pow_mul_iteratedFDeriv_symbol1D {w : Polynomial ℂ}
    (hw : IsRapidDecaySymbol1D w) (k n : ℕ) :
    Integrable (fun η : ℝ ↦ ‖η‖ ^ k * ‖iteratedFDeriv ℝ n
      (fun x : ℝ ↦ Complex.exp (w.eval (2 * Real.pi * Complex.I * (x : ℂ)))) η‖) volume := by
  let g : ℝ → ℂ := fun x ↦ w.eval ((2 * Real.pi * Complex.I) * (x : ℂ))
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_eval_mul_1D (2 * Real.pi * Complex.I) w
  obtain ⟨k₁, C₁, _, h₁⟩ := hg.norm_iteratedFDeriv_le_uniform n
  let C : ℝ := (n ! : ℝ) * (1 + C₁) ^ n
  let M : ℕ := k + k₁ * n
  have hpow_int : Integrable (fun η : ℝ ↦
      C * (2 ^ M * (|η| ^ k + |η| ^ (k + M))) * ‖Complex.exp (g η)‖) volume :=
    (((integrable_pow_mul_norm_symbol1D hw k).const_mul (C * 2 ^ M)).add
      ((integrable_pow_mul_norm_symbol1D hw (k + M)).const_mul (C * 2 ^ M))).congr
        (ae_of_all _ fun η ↦ by dsimp only [Pi.add_apply]; ring)
  have hexp_cd : ContDiff ℝ ∞ (Complex.exp ∘ g) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp hg.1
  refine hpow_int.mono' ((continuous_norm.pow k).fun_mul
    (hexp_cd.continuous_iteratedFDeriv (mod_cast le_top)).norm).aestronglyMeasurable
    (ae_of_all _ fun η ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i g η‖ ≤ ((1 + C₁) * (1 + ‖η‖) ^ k₁) ^ i := fun i _ hin ↦
    (h₁ i hin η).trans ((by gcongr; linarith : C₁ * (1 + ‖η‖) ^ k₁ ≤ _).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith [norm_nonneg η]))) (by omega)))
  have hcomp := norm_iteratedFDeriv_comp_le ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ)
    hg.1 (mod_cast le_top) η (fun i _ ↦ (TauCeti.norm_iteratedFDeriv_real_cexp i (g η)).le) hD
  have h1p := one_add_pow_le_two_pow_mul (norm_nonneg η) M
  have hpow_le : (1 + ‖η‖) ^ (k₁ * n) ≤ (1 + ‖η‖) ^ M :=
    pow_le_pow_right₀ (by linarith [norm_nonneg η]) (Nat.le_add_left _ _)
  simp only [Real.norm_eq_abs] at hcomp h1p hpow_le ⊢
  calc |η| ^ k * ‖iteratedFDeriv ℝ n (Complex.exp ∘ g) η‖
      ≤ |η| ^ k * ((n ! : ℝ) * ‖Complex.exp (g η)‖ * ((1 + C₁) * (1 + |η|) ^ k₁) ^ n) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (abs_nonneg _) _)
    _ = |η| ^ k * (C * (1 + |η|) ^ (k₁ * n) * ‖Complex.exp (g η)‖) := by
        dsimp only [C]; rw [mul_pow, ← pow_mul]; ring
    _ ≤ |η| ^ k * (C * (1 + |η|) ^ M * ‖Complex.exp (g η)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _))
          (pow_nonneg (abs_nonneg _) _)
    _ ≤ |η| ^ k * (C * (2 ^ M * (1 + |η| ^ M)) * ‖Complex.exp (g η)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1p (by positivity)) (norm_nonneg _))
          (pow_nonneg (abs_nonneg _) _)
    _ = C * (2 ^ M * (|η| ^ k + |η| ^ (k + M))) * ‖Complex.exp (g η)‖ := by rw [pow_add]; ring

private lemma genHeatKernel1D_eq_fourierInv_symbol (w : Polynomial ℂ) :
    genHeatKernel1D w = 𝓕⁻ (fun η : ℝ ↦
      Complex.exp (w.eval (2 * Real.pi * Complex.I * (η : ℂ)))) := by
  ext z
  rw [genHeatKernel1D_def, Real.fourierInv_eq']
  have hsmul := Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
    (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))))
    (2 * Real.pi) (hR := by positivity)
  rw [Module.finrank_self, pow_one] at hsmul
  have hsmulC : (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ,
        Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))) =
      ∫ η : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ) * (z : ℂ) +
        w.eval (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ))) := by
    rw [show (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ,
        Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))) =
        (2 * Real.pi)⁻¹ • ∫ p : ℝ,
          Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))) from by
        rw [Complex.real_smul]; push_cast; rfl, ← hsmul]
    rfl
  rw [hsmulC]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, ← Complex.exp_add, inner, star_trivial, RCLike.re_to_real]
  congr 2
  · push_cast; ring
  · congr 1; push_cast; ring

/-- Smoothness of `genHeatKernel1D w` for univariate rapid-decay symbols `w`. -/
theorem contDiff_genHeatKernel1D {w : Polynomial ℂ} (hw : IsRapidDecaySymbol1D w) :
    ContDiff ℝ ∞ (genHeatKernel1D w) := by
  rw [show genHeatKernel1D w = fun z ↦ (𝓕 fun η : ℝ ↦
      Complex.exp (w.eval (2 * Real.pi * Complex.I * (η : ℂ)))) (-z) from
    funext fun z ↦ by rw [genHeatKernel1D_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg]]
  exact (Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun m _ ↦ by
    simpa [Real.norm_eq_abs] using integrable_pow_mul_norm_symbol1D hw m).comp contDiff_neg

/-- Continuity of `genHeatKernel1D w` whenever `η ↦ exp (w (i η))` is integrable. -/
theorem continuous_genHeatKernel1D {w : Polynomial ℂ}
    (hw : Integrable (fun p : ℝ ↦ Complex.exp (w.eval (Complex.I * (p : ℂ)))) volume) :
    Continuous (genHeatKernel1D w) := by
  have hcont : Continuous (fun z : ℝ ↦ ∫ p : ℝ,
      Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ)))) :=
    continuous_of_dominated (fun z ↦ by fun_prop) (fun z ↦ ae_of_all _ fun p ↦ by
      simpa using (norm_I_mul_pow_cexp_1D w 0 z p).le) hw.norm (ae_of_all _ fun p ↦ by fun_prop)
  rw [show genHeatKernel1D w = fun z : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ,
      Complex.exp (Complex.I * (p : ℂ) * (z : ℂ) + w.eval (Complex.I * (p : ℂ))) from
    _root_.funext (genHeatKernel1D_def w)]
  exact continuous_const.mul hcont

/-- Rapid moment decay of `genHeatKernel1D w` for every univariate rapid-decay symbol `w`:
`z ↦ |z| ^ m * ‖genHeatKernel1D w z‖` is Lebesgue integrable on `ℝ` for every `m : ℕ`. -/
theorem integrable_abs_pow_mul_genHeatKernel1D {w : Polynomial ℂ} (hw : IsRapidDecaySymbol1D w)
    (m : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ m * ‖genHeatKernel1D w z‖) volume := by
  let σ : ℝ → ℂ := fun η ↦ Complex.exp (w.eval (2 * Real.pi * Complex.I * (η : ℂ)))
  have hσ_cd : ContDiff ℝ ∞ σ := ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
    (hasTemperateGrowth_eval_mul_1D (2 * Real.pi * Complex.I) w).1
  have hσ_int : ∀ k n : ℕ, (k : ℕ∞) ≤ ⊤ → (n : ℕ∞) ≤ ⊤ →
      Integrable (fun η ↦ ‖η‖ ^ k * ‖iteratedFDeriv ℝ n σ η‖) volume :=
    fun k n _ _ ↦ integrable_pow_mul_iteratedFDeriv_symbol1D hw k n
  have hm := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (⊤ : ℕ∞)) (N := (⊤ : ℕ∞)) hσ_cd
    hσ_int (k := 0) (n := m) le_top le_top
  have hm2 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := (⊤ : ℕ∞)) (N := (⊤ : ℕ∞)) hσ_cd
    hσ_int (k := 0) (n := m + 2) le_top le_top
  let C₀ := (2 * Real.pi) ^ 0 * (2 * (0 : ℝ) + 2) ^ m *
    ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
      ∫ η, ‖η‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ η‖
  let C₁ := (2 * Real.pi) ^ 0 * (2 * (0 : ℝ) + 2) ^ (m + 2) *
    ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 2 + 1),
      ∫ η, ‖η‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ η‖
  have hC0 : 0 ≤ C₀ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  have hC1 : 0 ≤ C₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
  refine ((integrable_one_add_norm (E := ℝ) (r := (2 : ℝ))
    (by rw [Module.finrank_self]; norm_num)).const_mul (2 ^ 2 * (C₀ + C₁))).mono'
      ((continuous_abs.pow m).mul
        (contDiff_genHeatKernel1D hw).continuous.norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    show genHeatKernel1D w x = 𝓕 σ (-x) from by
      rw [genHeatKernel1D_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg],
    show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.norm_eq_abs]
  have hAm : |x| ^ m * ‖𝓕 σ (-x)‖ ≤ C₀ := by
    have := hm (-x); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_neg] at this
    exact this.trans_eq (by simp [C₀])
  have hAm2 : |x| ^ (m + 2) * ‖𝓕 σ (-x)‖ ≤ C₁ := by
    have := hm2 (-x); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_neg] at this
    exact this.trans_eq (by simp [C₁])
  calc (|x| ^ m * ‖𝓕 σ (-x)‖) * (1 + |x|) ^ 2
      ≤ (|x| ^ m * ‖𝓕 σ (-x)‖) * (2 ^ 2 * (1 + |x| ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul (abs_nonneg x) 2) (by positivity)
    _ = 2 ^ 2 * (|x| ^ m * ‖𝓕 σ (-x)‖ + |x| ^ (m + 2) * ‖𝓕 σ (-x)‖) := by
        rw [pow_add]; ring
    _ ≤ 2 ^ 2 * (C₀ + C₁) := by gcongr

/-- Integrability of `genHeatKernel1D w` on `ℝ` for every univariate rapid-decay symbol `w`. -/
theorem integrable_genHeatKernel1D {w : Polynomial ℂ} (hw : IsRapidDecaySymbol1D w) :
    Integrable (genHeatKernel1D w) volume :=
  (integrable_norm_iff (contDiff_genHeatKernel1D hw).continuous.aestronglyMeasurable).mp
    (by simpa only [pow_zero, one_mul] using integrable_abs_pow_mul_genHeatKernel1D hw 0)

/-- Fourier transform of `genHeatKernel1D w`:
`𝓕 (genHeatKernel1D w) ξ = Complex.exp (w.eval (2 * π * i * ξ))`. -/
theorem fourier_genHeatKernel1D {w : Polynomial ℂ} (hw : IsRapidDecaySymbol1D w) (ξ : ℝ) :
    𝓕 (genHeatKernel1D w) ξ = Complex.exp (w.eval (2 * Real.pi * Complex.I * (ξ : ℂ))) := by
  let σ : ℝ → ℂ := fun η ↦ Complex.exp (w.eval (2 * Real.pi * Complex.I * (η : ℂ)))
  have hσ_cont : Continuous σ :=
    (hasTemperateGrowth_eval_mul_1D (2 * Real.pi * Complex.I) w).1.continuous.cexp
  have hσ_int : Integrable σ volume := (integrable_norm_iff hσ_cont.aestronglyMeasurable).mp
    (by simpa [σ] using integrable_pow_mul_norm_symbol1D hw 0)
  have hF_int : Integrable (𝓕 σ) volume := by
    rw [show 𝓕 σ = fun x ↦ genHeatKernel1D w (-x) from funext fun x ↦ by
      rw [genHeatKernel1D_eq_fourierInv_symbol, Real.fourierInv_eq_fourier_neg, neg_neg]]
    exact (integrable_genHeatKernel1D hw).comp_neg
  simpa [σ, genHeatKernel1D_eq_fourierInv_symbol w] using
    congrFun (hσ_cont.fourier_fourierInv_eq hσ_int hF_int) ξ

private lemma hasDerivAt_genHeatKernel1D_int (w : Polynomial ℂ) (hw : IsRapidDecaySymbol1D w)
    (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ k *
        Complex.exp (Complex.I * (p : ℂ) * ((u - y : ℝ) : ℂ) + w.eval (Complex.I * (p : ℂ))))
      ((2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ (k + 1) *
        Complex.exp (Complex.I * (p : ℂ) * ((x - y : ℝ) : ℂ) + w.eval (Complex.I * (p : ℂ))))
      x := by
  have hint (m : ℕ) (u : ℝ) : Integrable (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ m *
      Complex.exp (Complex.I * (p : ℂ) * ((u - y : ℝ) : ℂ) + w.eval (Complex.I * (p : ℂ))))
      volume :=
    (hw m).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ (norm_I_mul_pow_cexp_1D w m (u - y) p).le)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun u ↦ (hint k u).aestronglyMeasurable) (hint k x)
    (hint (k + 1) x).aestronglyMeasurable
    (ae_of_all _ fun p u _ ↦ (norm_I_mul_pow_cexp_1D w (k + 1) (u - y) p).le)
    (hw (k + 1)) (ae_of_all _ fun p u _ ↦ ?_)).2).const_mul _
  have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (p : ℂ) * ((z - y : ℝ) : ℂ) +
      w.eval (Complex.I * (p : ℂ))) (Complex.I * (p : ℂ)) u := by
    simpa [Complex.ofReal_sub] using
      ((((hasDerivAt_id (u : ℂ)).comp_ofReal.sub_const (y : ℂ)).const_mul
        (Complex.I * (p : ℂ))).add_const (w.eval (Complex.I * (p : ℂ))))
  convert (hlin.cexp.const_mul ((Complex.I * (p : ℂ)) ^ k)) using 1; rw [pow_succ]; ring

/-- Parametric differentiation of the shifted 1D generalized heat kernel under the
Fourier integral at arbitrary `(x, y)`. -/
theorem iteratedDeriv_genHeatKernel1D_at (w : Polynomial ℂ) (hw : IsRapidDecaySymbol1D w)
    (k : ℕ) (x y : ℝ) :
    iteratedDeriv k (fun z : ℝ ↦ genHeatKernel1D w (z - y)) x =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ k *
        Complex.exp (Complex.I * (p : ℂ) * ((x - y : ℝ) : ℂ) +
          w.eval (Complex.I * (p : ℂ))) := by
  induction k generalizing x with
  | zero => simp [genHeatKernel1D_def]
  | succ k ih =>
    rw [iteratedDeriv_succ, _root_.funext ih]
    exact (hasDerivAt_genHeatKernel1D_int w hw k x y).deriv

/-- Parametric differentiation of the shifted 1D generalized heat kernel at `x = 0`. -/
theorem iteratedDeriv_genHeatKernel1D_zero (w : Polynomial ℂ) (hw : IsRapidDecaySymbol1D w)
    (i : ℕ) (y : ℝ) :
    iteratedDeriv i (fun x : ℝ ↦ genHeatKernel1D w (x - y)) 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ,
        (Complex.I * (p : ℂ)) ^ i * Complex.exp (-Complex.I * (p : ℂ) * (y : ℂ) +
          w.eval (Complex.I * (p : ℂ))) := by
  simpa [neg_mul] using iteratedDeriv_genHeatKernel1D_at w hw i 0 y

/-- Differentiating `x ↦ ∫ y, genHeatKernel1D w (x - y) * ψ y` under both integrals at
`x = 0`. -/
theorem iteratedDeriv_integral_genHeatKernel1D_zero (w : Polynomial ℂ)
    (hw : IsRapidDecaySymbol1D w) {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) (i : ℕ) :
    iteratedDeriv i (fun x : ℝ ↦ ∫ y : ℝ, genHeatKernel1D w (x - y) * ψ y) 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ, (∫ p : ℝ,
        (Complex.I * (p : ℂ)) ^ i * Complex.exp (-Complex.I * (p : ℂ) * (y : ℂ) +
          w.eval (Complex.I * (p : ℂ)))) * ψ y := by
  let C : ℕ → ℝ := fun k ↦ (2 * Real.pi)⁻¹ *
    ∫ p : ℝ, |p| ^ k * ‖Complex.exp (w.eval (Complex.I * (p : ℂ)))‖
  have hbd (k : ℕ) (s y : ℝ) :
      ‖iteratedDeriv k (fun x : ℝ ↦ genHeatKernel1D w (x - y)) s‖ ≤ C k := by
    rw [iteratedDeriv_genHeatKernel1D_at w hw k s y, norm_mul, norm_inv, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hw k)
        (ae_of_all _ fun p ↦ (norm_I_mul_pow_cexp_1D w k (s - y) p).le))) (by positivity)
  have hint_deriv (k : ℕ) (s : ℝ) : Integrable (fun y : ℝ ↦
      iteratedDeriv k (fun x : ℝ ↦ genHeatKernel1D w (x - y)) s * ψ y) volume := by
    refine (hψ.norm.const_mul (C k)).mono' ?_ (ae_of_all _ fun y ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd k s y) (norm_nonneg _))
    have hcont : Continuous (fun y : ℝ ↦
        iteratedDeriv k (fun x : ℝ ↦ genHeatKernel1D w (x - y)) s) := by
      simp_rw [iteratedDeriv_genHeatKernel1D_at w hw k s]
      exact continuous_const.mul (continuous_of_dominated (fun y ↦ by fun_prop)
        (fun y ↦ ae_of_all _ fun p ↦ (norm_I_mul_pow_cexp_1D w k (s - y) p).le)
        (hw k) (ae_of_all _ fun p ↦ by fun_prop))
    exact hcont.aestronglyMeasurable.mul hψ.aestronglyMeasurable
  have hgen : ∀ k s, iteratedDeriv k (fun x : ℝ ↦ ∫ y : ℝ, genHeatKernel1D w (x - y) * ψ y) s =
      ∫ y : ℝ, iteratedDeriv k (fun x : ℝ ↦ genHeatKernel1D w (x - y)) s * ψ y := by
    intro k; induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s; rw [iteratedDeriv_succ, _root_.funext ih]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
        (Eventually.of_forall fun x ↦ (hint_deriv k x).aestronglyMeasurable)
        (hint_deriv k s) (hint_deriv (k + 1) s).aestronglyMeasurable
        (ae_of_all _ fun y x _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd (k + 1) x y) (norm_nonneg _))
        (hψ.norm.const_mul (C (k + 1))) (ae_of_all _ fun y x _ ↦ ?_)).2.deriv
      have hfn : (fun u : ℝ ↦ iteratedDeriv k (fun z ↦ genHeatKernel1D w (z - y)) u) = fun u ↦
          (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, (Complex.I * (p : ℂ)) ^ k *
            Complex.exp (Complex.I * (p : ℂ) * ((u - y : ℝ) : ℂ) +
              w.eval (Complex.I * (p : ℂ))) :=
        _root_.funext fun u ↦ iteratedDeriv_genHeatKernel1D_at w hw k u y
      rw [iteratedDeriv_genHeatKernel1D_at w hw (k + 1) x y]
      simpa only [hfn] using (hasDerivAt_genHeatKernel1D_int w hw k x y).mul_const (ψ y)
  rw [hgen i 0, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [iteratedDeriv_genHeatKernel1D_zero w hw i y]; ring

/-- Concrete `N = 2` quadratic witness for `genHeatKernel` and `IsRapidDecaySymbol`. -/
theorem genHeatKernel_two_dim_quadratic_witness (x y : EuclideanSpace ℝ (Fin 2)) :
    IsRapidDecaySymbol ((1 : ℂ) • ∑ j : Fin 2, MvPolynomial.X j ^ 2) ∧
    genHeatKernel ((1 : ℂ) • ∑ j : Fin 2, MvPolynomial.X j ^ 2) (x - y) =
      (TauCeti.heatKernel (E := ℝ) 1 (x 0 - y 0) : ℂ) *
        (TauCeti.heatKernel (E := ℝ) 1 (x 1 - y 1) : ℂ) := by
  refine ⟨isRapidDecaySymbol_quadratic_diag (N := 2) (c := 1) (by norm_num), ?_⟩
  simpa [Complex.ofReal_one, Fin.prod_univ_two] using
    genHeatKernel_quadratic_eq_prod_heatKernel (N := 2) (t := 1) one_pos x y

end Univariate

end Fourier
