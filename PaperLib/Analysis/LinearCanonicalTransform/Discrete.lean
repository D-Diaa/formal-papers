/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Discrete-Time and Discrete Linear Canonical Transforms

This module develops the discrete-time linear canonical transform (DTLCT), the discrete linear
canonical transform (DLCT), chirp-modulated discrete LCT convolution, and first- and second-order
discrete LCT difference filters.

## Main declarations

* `MeasureTheory.discreteChirp`, `MeasureTheory.upChirpSeq`, `MeasureTheory.downChirpSeq`,
  `MeasureTheory.lctStepPhase`, `MeasureTheory.star_discreteChirp_mul_pred`: discrete quadratic
  chirp modulation and step-phase identities.
* `MeasureTheory.dtlct`, `MeasureTheory.idtlct`, `MeasureTheory.idtlct_eq_intervalIntegral_of_pos`,
  `MeasureTheory.integral_lctKernel1D_mul_inv`, `MeasureTheory.idtlct_dtlct`,
  `MeasureTheory.idtlct_dtlct_of_finite`, `MeasureTheory.integral_norm_sq_dtlct`: discrete-time
  LCT, bandlimited kernel orthogonality, exact inversion, and Parseval identity.
* `MeasureTheory.dlct`, `MeasureTheory.idlctFrom`, `MeasureTheory.idlctSymm`,
  `MeasureTheory.idlctSymm_eq_idlctFrom`, `MeasureTheory.idlctFrom_dlct`,
  `MeasureTheory.idlctSymm_dlct`, `MeasureTheory.sum_norm_sq_dlct`,
  `MeasureTheory.dlct_downChirp_sparse`, `MeasureTheory.sqrt_omega0_mul_lctNormConst_of_pos`:
  discrete LCT, shifted and symmetric inversions, discrete Parseval identity, and sparse
  down-chirp exponential-sum reduction.
* `MeasureTheory.lctConv`, `MeasureTheory.upChirpSeq_lctConv`, `MeasureTheory.lctConv_comm`,
  `MeasureTheory.lctConv_assoc`, `MeasureTheory.dtlct_lctConv`, `MeasureTheory.lctDiffSpectrum`,
  `MeasureTheory.lctDiffFilter`, `MeasureTheory.norm_lctDiffSpectrum`,
  `MeasureTheory.dtlct_lctDiffFilter`, `MeasureTheory.idtlct_lctDiffSpectrum`,
  `MeasureTheory.lctConv_lctDiffFilter_eq_backwardDiff`, `MeasureTheory.lctConv_lctDiffFilter`,
  `MeasureTheory.lctConv_lctDiffFilter_second`: LCT discrete convolution theorem and discrete
  difference filter API.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Interval MatrixGroups Real Topology

namespace MeasureTheory

/-! ### Private kernel and exponential helpers -/

private lemma norm_exp_neg_ofReal_mul_I (r : ℝ) :
    ‖Complex.exp (-((r : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (-((r : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma star_exp_neg_ofReal_mul_I (r : ℝ) :
    star (Complex.exp (-((r : ℂ) * Complex.I))) = Complex.exp ((r : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.mul_conj z; rw [Complex.normSq_eq_norm_sq] at h; exact h

private lemma lctNormConst_ne_zero {b : ℝ} (hb : b ≠ 0) : lctNormConst b ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_lctNormConst hb]; positivity

private lemma norm_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    ‖lctKernel1D A x u‖ = (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹ := by
  rw [lctKernel1D_apply, norm_mul, norm_mul, norm_mul, norm_lctNormConst hb,
    Complex.norm_exp_ofReal_mul_I, norm_exp_neg_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    mul_one, mul_one, mul_one]

@[fun_prop]
private lemma continuous_lctKernel1D_right (A : SL(2, ℝ)) (x : ℝ) :
    Continuous (fun u : ℝ ↦ lctKernel1D A x u) := by simp_rw [lctKernel1D_apply]; fun_prop

@[fun_prop]
private lemma continuous_lctKernel1D_left (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun x : ℝ ↦ lctKernel1D A x u) := by simp_rw [lctKernel1D_apply]; fun_prop

private lemma lctNormConst_mul_neg {b : ℝ} (hb : b ≠ 0) :
    lctNormConst b * lctNormConst (-b) = (((2 * Real.pi * |b|)⁻¹ : ℝ) : ℂ) := by
  rw [lctNormConst_eq hb, lctNormConst_eq (neg_ne_zero.mpr hb), abs_neg]
  have hphase : lctPhaseFactor b * lctPhaseFactor (-b) = 1 :=
    (mul_comm _ _).trans (lctPhaseFactor_mul_neg hb)
  have hreal : ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) =
      (((2 * Real.pi * |b|)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (by
      rw [show |b| ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (|b| ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹) =
          (|b| ^ (-(1 / 2 : ℝ)) * |b| ^ (-(1 / 2 : ℝ))) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) by ring,
        ← Real.rpow_add (abs_pos.mpr hb), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, ← mul_inv, Real.mul_self_sqrt Real.two_pi_pos.le, ← mul_inv, mul_comm])
  linear_combination (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)) * hphase + hreal

private lemma star_lctNormConst {b : ℝ} (hb : b ≠ 0) :
    star (lctNormConst b) = lctNormConst (-b) := by
  have hnorm_sq : lctNormConst b * star (lctNormConst b) = (((2 * Real.pi * |b|)⁻¹ : ℝ) : ℂ) := by
    rw [mul_star_eq_norm_sq, norm_lctNormConst hb, inv_pow, Real.sq_sqrt (by positivity)]
  exact mul_left_cancel₀ (lctNormConst_ne_zero hb) (hnorm_sq.trans (lctNormConst_mul_neg hb).symm)

private lemma sl2_inv_zero_zero (A : SL(2, ℝ)) : (A⁻¹) 0 0 = A 1 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_zero_one (A : SL(2, ℝ)) : (A⁻¹) 0 1 = -A 0 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_one_one (A : SL(2, ℝ)) : (A⁻¹) 1 1 = A 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma star_lctKernel1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x u : ℝ) :
    star (lctKernel1D A x u) = lctKernel1D A⁻¹ u x := by
  rw [lctKernel1D_apply, lctKernel1D_apply, sl2_inv_zero_one, sl2_inv_zero_zero, sl2_inv_one_one]
  rw [star_mul, star_mul, star_mul, star_lctNormConst hb, star_exp_ofReal_mul_I,
    star_exp_neg_ofReal_mul_I, star_exp_ofReal_mul_I]
  have h1 : Complex.exp (-(((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((A 0 0 * x ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (((u * x / A 0 1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((x * u / -A 0 1 : ℝ) : ℂ) * Complex.I)) := by
    congr 1; push_cast; ring
  have h3 : Complex.exp (-(((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((A 1 1 * u ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [h1, h2, h3]; ring

private lemma lctKernel1D_mul_inv_eq {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x ω y : ℝ) :
    lctKernel1D A x ω * lctKernel1D A⁻¹ ω y =
      (((2 * Real.pi * |A 0 1|)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((A 0 0 * (x ^ 2 - y ^ 2) / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((y - x) / A 0 1 : ℝ) : ℂ) * Complex.I * (ω : ℂ)) := by
  rw [lctKernel1D_apply, lctKernel1D_apply, sl2_inv_zero_one, sl2_inv_zero_zero, sl2_inv_one_one]
  set E1 : ℂ := Complex.exp (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(((ω * x / A 0 1 : ℝ) : ℂ) * Complex.I)) *
    Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((A 1 1 * ω ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((y * ω / -A 0 1 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((A 0 0 * y ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I))
  have hexp : E1 =
      Complex.exp (((A 0 0 * (x ^ 2 - y ^ 2) / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((y - x) / A 0 1 : ℝ) : ℂ) * Complex.I * (ω : ℂ)) := by
    dsimp only [E1]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hb]; ring
  have hrew : lctNormConst (A 0 1) *
      Complex.exp (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((ω * x / A 0 1 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
      (lctNormConst (-A 0 1) *
        Complex.exp (((A 1 1 * ω ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((y * ω / -A 0 1 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((A 0 0 * y ^ 2 / (2 * -A 0 1) : ℝ) : ℂ) * Complex.I)) =
      (lctNormConst (A 0 1) * lctNormConst (-A 0 1)) * E1 := by dsimp only [E1]; ring
  rw [hrew, lctNormConst_mul_neg hb, hexp, ← mul_assoc]

private lemma summable_integral_norm_of_bound {ι : Type*} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ι → ℝ → ℂ} {b : ι → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (hbound : ∀ i ω, ‖F i ω‖ ≤ b i) (hb : Summable b) :
    Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun i ↦ ?_) (hb.mul_right (μ.real Set.univ))
  calc ∫ ω, ‖F i ω‖ ∂μ ≤ ∫ _ : ℝ, b i ∂μ :=
        integral_mono (hF_int i).norm (integrable_const _) (hbound i)
    _ = b i * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

private def sumDiffEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

@[simp]
private lemma sumDiffEquiv_apply (p : ℤ × ℤ) : sumDiffEquiv p = (p.1 + p.2, p.1) := by rfl

/-! ### Discrete chirp modulation and difference operators -/

section DiscreteChirp

/-- Discrete quadratic chirp factor `exp(i a (n T)² / (2b))` at sample index `n : ℤ`. -/
def discreteChirp (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((A 0 0 * (n * T) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)

theorem discreteChirp_def (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : discreteChirp A T n =
    Complex.exp (((A 0 0 * (n * T) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem discreteChirp_apply (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : discreteChirp A T n =
    Complex.exp (((A 0 0 * (n * T) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Up-chirp modulation `n ↦ discreteChirp A T n * g n` on sequences `ℤ → ℂ`. -/
def upChirpSeq (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) : ℂ := discreteChirp A T n * g n

theorem upChirpSeq_def (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) :
    upChirpSeq A T g n = discreteChirp A T n * g n := by rfl

@[simp, grind =]
theorem upChirpSeq_apply (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) :
    upChirpSeq A T g n = discreteChirp A T n * g n := by rfl

/-- Down-chirp demodulation `n ↦ star (discreteChirp A T n) * g n` on sequences `ℤ → ℂ`. -/
def downChirpSeq (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) : ℂ :=
  star (discreteChirp A T n) * g n

theorem downChirpSeq_def (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) :
    downChirpSeq A T g n = star (discreteChirp A T n) * g n := by rfl

@[simp, grind =]
theorem downChirpSeq_apply (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (n : ℤ) :
    downChirpSeq A T g n = star (discreteChirp A T n) * g n := by rfl

/-- Incremental chirp step phase `exp(-i a (2n - 1) T² / (2b))` between indices `n - 1` and `n`. -/
def lctStepPhase (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-(((A 0 0 * ((2 * n - 1 : ℤ) : ℝ) * T ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I))

theorem lctStepPhase_def (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : lctStepPhase A T n =
    Complex.exp
      (-(((A 0 0 * ((2 * n - 1 : ℤ) : ℝ) * T ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) := by rfl

@[simp, grind =]
theorem lctStepPhase_apply (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : lctStepPhase A T n =
    Complex.exp
      (-(((A 0 0 * ((2 * n - 1 : ℤ) : ℝ) * T ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) := by rfl

theorem norm_discreteChirp (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : ‖discreteChirp A T n‖ = 1 := by
  rw [discreteChirp_apply, Complex.norm_exp_ofReal_mul_I]

theorem norm_lctStepPhase (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : ‖lctStepPhase A T n‖ = 1 := by
  rw [lctStepPhase_apply, norm_exp_neg_ofReal_mul_I]

theorem discreteChirp_mul_star (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) :
    discreteChirp A T n * star (discreteChirp A T n) = 1 := by
  rw [mul_star_eq_norm_sq, norm_discreteChirp, one_pow, Complex.ofReal_one]

theorem star_discreteChirp_mul (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) :
    star (discreteChirp A T n) * discreteChirp A T n = 1 := by
  rw [mul_comm, discreteChirp_mul_star]

@[simp]
theorem downChirpSeq_upChirpSeq (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) :
    downChirpSeq A T (upChirpSeq A T g) = g := by
  ext n; rw [downChirpSeq_apply, upChirpSeq_apply, ← mul_assoc, star_discreteChirp_mul, one_mul]

@[simp]
theorem upChirpSeq_downChirpSeq (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) :
    upChirpSeq A T (downChirpSeq A T g) = g := by
  ext n; rw [upChirpSeq_apply, downChirpSeq_apply, ← mul_assoc, discreteChirp_mul_star, one_mul]

/-- Step-phase identity
`star (discreteChirp A T n) * discreteChirp A T (n - 1) = lctStepPhase A T n`. -/
theorem star_discreteChirp_mul_pred (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) :
    star (discreteChirp A T n) * discreteChirp A T (n - 1) = lctStepPhase A T n := by
  rw [discreteChirp_apply, discreteChirp_apply, lctStepPhase_apply, star_exp_ofReal_mul_I,
    ← neg_mul, ← Complex.ofReal_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

end DiscreteChirp

/-! ### Discrete-time linear canonical transform (DTLCT) -/

section DTLCT

/-- Discrete-time linear canonical transform (DTLCT) of a sequence `g : ℤ → ℂ` with sampling
period `T` and canonical matrix `A : SL(2, ℝ)`. -/
def dtlct (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (ω : ℝ) : ℂ :=
  T * ∑' n : ℤ, g n * lctKernel1D A (n * T) ω

theorem dtlct_def (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (ω : ℝ) :
    dtlct A T g ω = T * ∑' n : ℤ, g n * lctKernel1D A (n * T) ω := by rfl

@[simp, grind =]
theorem dtlct_apply (A : SL(2, ℝ)) (T : ℝ) (g : ℤ → ℂ) (ω : ℝ) :
    dtlct A T g ω = T * ∑' n : ℤ, g n * lctKernel1D A (n * T) ω := by rfl

/-- Inverse discrete-time linear canonical transform (IDTLCT) reconstructing sample `n : ℤ` from
the bandlimited spectrum `G : ℝ → ℂ` on `[-π |A 0 1| / T, π |A 0 1| / T]`. -/
def idtlct (A : SL(2, ℝ)) (T : ℝ) (G : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ ω in Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T),
    G ω * lctKernel1D A⁻¹ ω (n * T)

theorem idtlct_def (A : SL(2, ℝ)) (T : ℝ) (G : ℝ → ℂ) (n : ℤ) : idtlct A T G n =
    ∫ ω in Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T),
      G ω * lctKernel1D A⁻¹ ω (n * T) := by rfl

@[simp, grind =]
theorem idtlct_apply (A : SL(2, ℝ)) (T : ℝ) (G : ℝ → ℂ) (n : ℤ) : idtlct A T G n =
    ∫ ω in Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T),
      G ω * lctKernel1D A⁻¹ ω (n * T) := by rfl

/-- When `0 < A 0 1` and `0 < T`, `idtlct A T G n` equals the interval integral over
`(-π * A 0 1 / T)..(π * A 0 1 / T)`. -/
theorem idtlct_eq_intervalIntegral_of_pos {A : SL(2, ℝ)} (hb : 0 < A 0 1) {T : ℝ}
    (hT : 0 < T) (G : ℝ → ℂ) (n : ℤ) :
    idtlct A T G n =
      ∫ ω in (-Real.pi * A 0 1 / T)..(Real.pi * A 0 1 / T),
        G ω * lctKernel1D A⁻¹ ω (n * T) := by
  have hpos : 0 < Real.pi * A 0 1 / T := div_pos (mul_pos Real.pi_pos hb) hT
  have hle : -Real.pi * A 0 1 / T ≤ Real.pi * A 0 1 / T := by rw [neg_mul, neg_div]; linarith
  rw [idtlct_apply, abs_of_pos hb, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle]

/-- Orthogonality of the discrete-time LCT kernels `lctKernel1D A (k * T)` and
`lctKernel1D A⁻¹ · (n * T)` over `[-π |A 0 1| / T, π |A 0 1| / T]`. -/
theorem integral_lctKernel1D_mul_inv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {T : ℝ} (hT : 0 < T)
    (k n : ℤ) :
    ∫ ω in Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T),
      lctKernel1D A (k * T) ω * lctKernel1D A⁻¹ ω (n * T) =
        if k = n then (T : ℂ)⁻¹ else 0 := by
  set a : ℝ := -Real.pi * |A 0 1| / T
  set b : ℝ := Real.pi * |A 0 1| / T
  have hb_pos : 0 < |A 0 1| := abs_pos.mpr hb
  have hab : a ≤ b := by
    have hb0 : 0 < b := div_pos (mul_pos Real.pi_pos hb_pos) hT
    linarith [show a = -b by simp only [a, b]; ring]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let c : ℝ := ((n - k : ℤ) : ℝ) * (T / A 0 1)
  have hint_eq : ∀ ω : ℝ, lctKernel1D A (k * T) ω * lctKernel1D A⁻¹ ω (n * T) =
      (((2 * Real.pi * |A 0 1|)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((A 0 0 * ((k * T) ^ 2 - (n * T) ^ 2) / (2 * A 0 1) : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ)) := fun ω ↦ by
    rw [lctKernel1D_mul_inv_eq hb]; congr 2; push_cast; simp only [c]; push_cast; ring
  simp_rw [hint_eq, intervalIntegral.integral_const_mul]
  split_ifs with hkn
  · subst hkn
    simp only [show c = 0 by simp [c], sub_self, zero_div, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one,
      show ((b - a : ℝ) : ℂ) = (((2 * Real.pi * |A 0 1| / T : ℝ) : ℂ)) by
        congr 1; simp only [a, b]; ring]
    norm_cast; field_simp [hT.ne', Real.pi_pos.ne', hb_pos.ne']
  · have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkn)))
      (div_ne_zero hT.ne' hb)
    have hderiv : ∀ ω ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ ↦ ((c : ℂ) * Complex.I)⁻¹ * Complex.exp ((c : ℂ) * Complex.I * y))
          (Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ))) ω := fun ω _ ↦ by
      refine (((Complex.hasDerivAt_exp _).comp ω (by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ω)).const_mul
          ((c : ℂ) * Complex.I))).const_mul ((c : ℂ) * Complex.I)⁻¹).congr_deriv ?_
      rw [mul_left_comm, inv_mul_cancel₀ (mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero),
        mul_one]
    have hint_zero : ∫ ω in a..b, Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) a b)]
      have hexp_eq : Complex.exp ((c : ℂ) * Complex.I * (b : ℂ)) =
          Complex.exp ((c : ℂ) * Complex.I * (a : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        let s : ℤ := if 0 < A 0 1 then 1 else -1
        have hs : |A 0 1| / A 0 1 = (s : ℝ) := by
          dsimp only [s]
          rcases hb.lt_or_gt with hlt | hgt
          · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg hlt, Int.cast_neg, Int.cast_one]
            field_simp [hlt.ne]
          · rw [ite_eq_left hgt, abs_of_pos hgt, Int.cast_one]
            field_simp [hgt.ne']
        refine ⟨(n - k) * s, ?_⟩
        have hreal : c * (b - a) = (((n - k) * s : ℤ) : ℝ) * (2 * Real.pi) := by
          calc c * (b - a)
              = ((n - k : ℤ) : ℝ) * (T / A 0 1) * (2 * Real.pi * |A 0 1| / T) := by
                simp only [c, a, b]; ring
            _ = ((n - k : ℤ) : ℝ) * (|A 0 1| / A 0 1) * (2 * Real.pi) := by
                field_simp [hT.ne', hb]
            _ = (((n - k) * s : ℤ) : ℝ) * (2 * Real.pi) := by rw [hs]; push_cast; ring
        have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hreal
        push_cast at hcast ⊢
        exact eq_add_of_sub_eq' (by linear_combination hcast)
      simp [hexp_eq]
    rw [hint_zero, mul_zero]

/-- Exact inversion of the discrete-time LCT (`idtlct A T (dtlct A T g) n = g n`) for `ℓ¹`
sequences when `A 0 1 ≠ 0` and `0 < T`. -/
theorem idtlct_dtlct {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {T : ℝ} (hT : 0 < T)
    {g : ℤ → ℂ} (hg : Summable (fun n : ℤ ↦ ‖g n‖)) (n : ℤ) :
    idtlct A T (dtlct A T g) n = g n := by
  set S : Set ℝ := Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T)
  let μ : Measure ℝ := volume.restrict S
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, S]⟩
  have hrew : ∀ ω : ℝ, dtlct A T g ω * lctKernel1D A⁻¹ ω (n * T) =
      (T : ℂ) * ∑' k : ℤ, g k * (lctKernel1D A (k * T) ω * lctKernel1D A⁻¹ ω (n * T)) := fun ω ↦ by
    rw [dtlct_apply, mul_assoc, ← tsum_mul_right]
    exact congrArg _ (tsum_congr fun k ↦ by ring)
  rw [idtlct_apply]
  change ∫ ω, dtlct A T g ω * lctKernel1D A⁻¹ ω (n * T) ∂μ = g n
  simp_rw [hrew, integral_const_mul]
  let F : ℤ → ℝ → ℂ := fun k ω ↦ g k * (lctKernel1D A (k * T) ω * lctKernel1D A⁻¹ ω (n * T))
  have hb' : (A⁻¹) 0 1 ≠ 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  let C : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹ * (Real.sqrt (2 * Real.pi * |(A⁻¹) 0 1|))⁻¹
  have hbound : ∀ k ω, ‖F k ω‖ ≤ ‖g k‖ * C := fun k ω ↦ by
    rw [norm_mul, norm_mul, norm_lctKernel1D hb, norm_lctKernel1D hb']
  have hF_int : ∀ k : ℤ, Integrable (F k) μ := fun k ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖g k‖ * C)
      (.of_forall (hbound k))
  rw [← integral_tsum_of_summable_integral_norm hF_int
    (summable_integral_norm_of_bound hF_int hbound (hg.mul_right C))]
  have hterm : ∀ k : ℤ, ∫ ω, F k ω ∂μ = if k = n then g n * (T : ℂ)⁻¹ else 0 := fun k ↦ by
    dsimp only [F]; rw [integral_const_mul, integral_lctKernel1D_mul_inv hb hT k n]
    split_ifs with hkn
    · subst hkn; rfl
    · rw [mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq n (fun _ ↦ g n * (T : ℂ)⁻¹), ← mul_assoc, mul_comm (T : ℂ) (g n), mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'), mul_one]

/-- Exact inversion of the discrete-time LCT for finitely supported sequences `g : ℤ → ℂ`
without an explicit `Summable` hypothesis. -/
theorem idtlct_dtlct_of_finite {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {T : ℝ} (hT : 0 < T)
    {g : ℤ → ℂ} (hsupp : ∃ N : ℕ, ∀ n : ℤ, N ≤ Int.natAbs n → g n = 0) (n : ℤ) :
    idtlct A T (dtlct A T g) n = g n := by
  rcases hsupp with ⟨N, hN⟩
  refine idtlct_dtlct hb hT ?_ n
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rw [hN k (by omega), norm_zero]

/-- Parseval identity for the discrete-time LCT:
`∫ ω in [-π |A 0 1| / T, π |A 0 1| / T], ‖dtlct A T g ω‖² dω = T * ∑' n, ‖g n‖²`. -/
theorem integral_norm_sq_dtlct {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {T : ℝ} (hT : 0 < T)
    {g : ℤ → ℂ} (hg : Summable (fun n : ℤ ↦ ‖g n‖)) :
    ∫ ω in Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T),
      ‖dtlct A T g ω‖ ^ 2 = T * ∑' n : ℤ, ‖g n‖ ^ 2 := by
  set S : Set ℝ := Set.Icc (-Real.pi * |A 0 1| / T) (Real.pi * |A 0 1| / T)
  let μ : Measure ℝ := volume.restrict S
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, S]⟩
  let cK : ℝ := (Real.sqrt (2 * Real.pi * |A 0 1|))⁻¹
  have hcont_dtlct : Continuous (dtlct A T g) :=
    continuous_const.mul (continuous_tsum (fun n ↦ by fun_prop) (hg.mul_right cK)
      fun n ω ↦ by rw [norm_mul, norm_lctKernel1D hb])
  have hc_lhs : ∫ ω, ((‖dtlct A T g ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ ω, ‖dtlct A T g ω‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hcont_dtlct.norm.pow 2).integrableOn_Icc
  have hprod_expand : ∀ ω : ℝ, ((‖dtlct A T g ω‖ ^ 2 : ℝ) : ℂ) =
      (T : ℂ) ^ 2 * ∑' p : ℤ × ℤ,
        (g p.1 * star (g p.2)) * (lctKernel1D A (p.1 * T) ω * lctKernel1D A⁻¹ ω (p.2 * T)) := by
    intro ω
    rw [← mul_star_eq_norm_sq, dtlct_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hconj : (starRingEnd ℂ) (∑' k : ℤ, g k * lctKernel1D A (k * T) ω) =
        ∑' k : ℤ, (starRingEnd ℂ) (g k * lctKernel1D A (k * T) ω) := by
      simpa only [Complex.conjCLE_apply] using Complex.conjCLE.map_tsum
    have hsum1 : Summable (fun k : ℤ ↦ ‖g k * lctKernel1D A (k * T) ω‖) := by
      simpa only [norm_mul, norm_lctKernel1D hb] using hg.mul_right cK
    have hsum2 : Summable (fun n : ℤ ↦ ‖(starRingEnd ℂ) (g n * lctKernel1D A (n * T) ω)‖) := by
      simpa only [← Complex.star_def, norm_star] using hsum1
    rw [hconj, show (T : ℂ) * (∑' k : ℤ, g k * lctKernel1D A (k * T) ω) *
        ((∑' n : ℤ, (starRingEnd ℂ) (g n * lctKernel1D A (n * T) ω)) * (T : ℂ)) =
        (T : ℂ) ^ 2 * ((∑' k : ℤ, g k * lctKernel1D A (k * T) ω) *
          (∑' n : ℤ, (starRingEnd ℂ) (g n * lctKernel1D A (n * T) ω))) by ring,
      tsum_mul_tsum_of_summable_norm hsum1 hsum2]
    refine congrArg _ (tsum_congr fun p ↦ ?_)
    rw [← Complex.star_def, star_mul, star_lctKernel1D hb]; ring
  let F : ℤ × ℤ → ℝ → ℂ :=
    fun p ω ↦ (g p.1 * star (g p.2)) * (lctKernel1D A (p.1 * T) ω * lctKernel1D A⁻¹ ω (p.2 * T))
  have hb' : (A⁻¹) 0 1 ≠ 0 := by simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hb]
  let C : ℝ := cK * (Real.sqrt (2 * Real.pi * |(A⁻¹) 0 1|))⁻¹
  have hbound : ∀ p ω, ‖F p ω‖ ≤ (‖g p.1‖ * ‖g p.2‖) * C := fun p ω ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_lctKernel1D hb, norm_lctKernel1D hb',
      mul_assoc]
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) μ := fun p ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((‖g p.1‖ * ‖g p.2‖) * C) (.of_forall (hbound p))
  have hsum_prod : Summable (fun p : ℤ × ℤ ↦ ‖g p.1‖ * ‖g p.2‖) :=
    hg.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hc_eq : ((∫ ω, ‖dtlct A T g ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((T * ∑' n : ℤ, ‖g n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hc_lhs]
    simp_rw [hprod_expand, integral_const_mul]
    rw [← integral_tsum_of_summable_integral_norm hF_int
      (summable_integral_norm_of_bound hF_int hbound (hsum_prod.mul_right C))]
    have hterm : ∀ p : ℤ × ℤ,
        ∫ ω, F p ω ∂μ =
          if p.1 = p.2 then (g p.1 * star (g p.1)) * (T : ℂ)⁻¹ else 0 := fun p ↦ by
      dsimp only [F]; rw [integral_const_mul, integral_lctKernel1D_mul_inv hb hT p.1 p.2]
      split_ifs with hp
      · rw [hp]
      · rw [mul_zero]
    simp_rw [hterm]
    have hsum_ite : Summable (fun p : ℤ × ℤ ↦
        if p.1 = p.2 then (g p.1 * star (g p.1)) * (T : ℂ)⁻¹ else 0) := by
      refine Summable.of_norm_bounded (hsum_prod.mul_right T⁻¹) fun p ↦ ?_
      split_ifs with hp
      · rw [hp, norm_mul, norm_mul, norm_star, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hT.le]
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hT.le)
    rw [hsum_ite.tsum_prod]
    simp_rw [fun k : ℤ ↦ tsum_ite_eq' k (fun _ ↦ (g k * star (g k)) * (T : ℂ)⁻¹),
      tsum_mul_right, mul_star_eq_norm_sq]
    have hg_sq : Summable (fun n : ℤ ↦ ‖g n‖ ^ 2) := by
      rw [show (fun n : ℤ ↦ ‖g n‖ ^ 2) =
          fun n : ℤ ↦ (fun p : ℤ × ℤ ↦ ‖g p.1‖ * ‖g p.2‖) (n, n) from funext fun n ↦ sq ‖g n‖]
      exact hsum_prod.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hcast_sum : (∑' k : ℤ, ((‖g k‖ ^ 2 : ℝ) : ℂ)) = ((∑' n : ℤ, ‖g n‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.map_tsum hg_sq).symm
    rw [hcast_sum]
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    push_cast; field_simp [hTc]
  exact Complex.ofReal_injective hc_eq

end DTLCT

/-! ### Discrete linear canonical transform (DLCT) -/

section DLCT

/-- Discrete linear canonical transform (DLCT) of length `N` with time step `T` and total window
`τ` (frequency step `2π |A 0 1| / τ`). -/
def dlct (A : SL(2, ℝ)) (τ T : ℝ) (N : ℕ) (g : ℤ → ℂ) (m : ℤ) : ℂ :=
  T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
    ∑ n ∈ Finset.range N, g n * lctKernel1D A (n * T) (m * (2 * Real.pi / τ) * A 0 1)

theorem dlct_def (A : SL(2, ℝ)) (τ T : ℝ) (N : ℕ) (g : ℤ → ℂ) (m : ℤ) : dlct A τ T N g m =
    T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ n ∈ Finset.range N, g n * lctKernel1D A (n * T) (m * (2 * Real.pi / τ) * A 0 1) := by rfl

@[simp, grind =]
theorem dlct_apply (A : SL(2, ℝ)) (τ T : ℝ) (N : ℕ) (g : ℤ → ℂ) (m : ℤ) : dlct A τ T N g m =
    T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ n ∈ Finset.range N, g n * lctKernel1D A (n * T) (m * (2 * Real.pi / τ) * A 0 1) := by rfl

/-- Inverse discrete linear canonical transform over `N` consecutive frequency indices starting at
`m₀ : ℤ` (with time step `τ / N`). -/
def idlctFrom (A : SL(2, ℝ)) (τ : ℝ) (m₀ : ℤ) (N : ℕ) (G : ℤ → ℂ) (n : ℤ) : ℂ :=
  Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
    ∑ m ∈ Finset.Ico m₀ (m₀ + N),
      G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / N))

theorem idlctFrom_def (A : SL(2, ℝ)) (τ : ℝ) (m₀ : ℤ) (N : ℕ) (G : ℤ → ℂ) (n : ℤ) :
    idlctFrom A τ m₀ N G n = Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ m ∈ Finset.Ico m₀ (m₀ + N),
        G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / N)) := by rfl

@[simp, grind =]
theorem idlctFrom_apply (A : SL(2, ℝ)) (τ : ℝ) (m₀ : ℤ) (N : ℕ) (G : ℤ → ℂ) (n : ℤ) :
    idlctFrom A τ m₀ N G n = Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ m ∈ Finset.Ico m₀ (m₀ + N),
        G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / N)) := by rfl

/-- Symmetric inverse discrete linear canonical transform over `m ∈ [-M, M]` (`N = 2 * M + 1`
frequency bins). -/
def idlctSymm (A : SL(2, ℝ)) (τ : ℝ) (M : ℕ) (G : ℤ → ℂ) (n : ℤ) : ℂ :=
  Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / (2 * M + 1 : ℕ)))

theorem idlctSymm_def (A : SL(2, ℝ)) (τ : ℝ) (M : ℕ) (G : ℤ → ℂ) (n : ℤ) :
    idlctSymm A τ M G n = Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / (2 * M + 1 : ℕ))) := by
  rfl

@[simp, grind =]
theorem idlctSymm_apply (A : SL(2, ℝ)) (τ : ℝ) (M : ℕ) (G : ℤ → ℂ) (n : ℤ) :
    idlctSymm A τ M G n = Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        G m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * (τ / (2 * M + 1 : ℕ))) := by
  rfl

/-- Identification of the symmetric inverse DLCT `idlctSymm` with `idlctFrom` at `m₀ = -M` and
`N = 2 * M + 1`. -/
theorem idlctSymm_eq_idlctFrom (A : SL(2, ℝ)) (τ : ℝ) (M : ℕ) {N : ℕ}
    (hN : N = 2 * M + 1) (G : ℤ → ℂ) (n : ℤ) :
    idlctSymm A τ M G n = idlctFrom A τ (-(M : ℤ)) N G n := by
  subst hN
  rw [idlctSymm_apply, idlctFrom_apply]
  congr 2; ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private lemma sum_lctKernel1D_mul_inv_Ico {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ}
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) (hτ : τ = N * T) (m₀ : ℤ) {k n : ℕ}
    (hk : k < N) (hn : n < N) :
    ∑ m ∈ Finset.Ico m₀ (m₀ + N),
      lctKernel1D A (k * T) (m * (2 * Real.pi / τ) * A 0 1) *
        lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * T) =
      if k = n then (((2 * Real.pi * |A 0 1|)⁻¹ * N : ℝ) : ℂ) else 0 := by
  have hτ_pos : 0 < τ := by rw [hτ]; positivity
  have hrew : ∀ m : ℤ,
      lctKernel1D A (k * T) (m * (2 * Real.pi / τ) * A 0 1) *
        lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * T) =
      (((2 * Real.pi * |A 0 1|)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((A 0 0 * ((k * T) ^ 2 - (n * T) ^ 2) / (2 * A 0 1) : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - k : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) := by
    intro m; rw [lctKernel1D_mul_inv_eq hb]; congr 2; push_cast; rw [hτ]; push_cast
    field_simp [hb, hT.ne', (Nat.cast_ne_zero.mpr hN.ne')]
  simp_rw [hrew, ← Finset.mul_sum]
  split_ifs with hkn
  · subst hkn
    simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, zero_div, Complex.exp_zero,
      Finset.sum_const, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul]
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]; push_cast; ring
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - k : ℤ) : ℂ) / (N : ℂ))
    have hsum_eq : ∑ m ∈ Finset.Ico m₀ (m₀ + N),
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - k : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - k : ℤ) : ℂ) * (m₀ : ℂ) / (N : ℂ)) *
          ∑ j ∈ Finset.range N, ζ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ (m - m₀).toNat)
        (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
        (fun j hj ↦ ⟨m₀ + j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega, by omega⟩)
        (fun m hm ↦ ?_)
      rw [Finset.mem_Ico] at hm
      rw [show (m : ℂ) = (m₀ : ℂ) + ((m - m₀).toNat : ℂ) by
        exact_mod_cast (show m = m₀ + ((m - m₀).toNat : ℤ) by omega),
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      rcases hζ1 with ⟨q, hq⟩
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hdiv : (((n : ℤ) - k : ℤ) : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ hpiI
        calc (2 * Real.pi * Complex.I : ℂ) * ((((n : ℤ) - k : ℤ) : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (((n : ℤ) - k : ℤ) : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hint : (n : ℤ) - k = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hNc).mp hdiv
      have hlt : ((n : ℤ) - k).natAbs < N := by omega
      rw [hint, Int.natAbs_mul, Int.natAbs_natCast] at hlt
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hint; exact hkn (by omega)
      · have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0; nlinarith
    have hζ_pow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(n : ℤ) - k, ?_⟩; field_simp [Nat.cast_ne_zero.mpr hN.ne']
    rw [hsum_eq, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero, mul_zero]

private lemma dlct_scale_sq_mul {b τ T : ℝ} (hb : b ≠ 0) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (hτ : τ = N * T) :
    Real.sqrt (2 * Real.pi * |b| / τ) ^ 2 * ((2 * Real.pi * |b|)⁻¹ * N) * T = 1 := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hτ_pos : 0 < τ := by rw [hτ]; positivity
  rw [Real.sq_sqrt (by positivity)]
  calc (2 * Real.pi * |b| / τ) * ((2 * Real.pi * |b|)⁻¹ * N) * T
      = (2 * Real.pi * |b| / τ) * (2 * Real.pi * |b|)⁻¹ * (N * T) := by ring
    _ = (2 * Real.pi * |b| / τ) * (2 * Real.pi * |b|)⁻¹ * τ := by rw [← hτ]
    _ = 1 := by field_simp [hτ_pos.ne', Real.pi_pos.ne', hb_pos.ne']

/-- Exact inversion of the discrete LCT (`idlctFrom A τ m₀ N (dlct A τ T N g) n = g n`) for
`n < N` when `τ = N * T`. -/
theorem idlctFrom_dlct {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (hτ : τ = N * T) (m₀ : ℤ) (g : ℤ → ℂ) {n : ℕ} (hn : n < N) :
    idlctFrom A τ m₀ N (dlct A τ T N g) n = g n := by
  have hτ_div : τ / N = T := by rw [hτ]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [idlctFrom_apply, hτ_div, Int.cast_natCast]
  have hrew : ∀ m : ℤ,
      dlct A τ T N g m * lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * T) =
      ∑ k ∈ Finset.range N,
        (T : ℂ) * (Real.sqrt (2 * Real.pi * |A 0 1| / τ) : ℂ) * g k *
          (lctKernel1D A (k * T) (m * (2 * Real.pi / τ) * A 0 1) *
            lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * T)) := fun m ↦ by
    rw [dlct_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range N,
      ∑ m ∈ Finset.Ico m₀ (m₀ + N),
        (T : ℂ) * (Real.sqrt (2 * Real.pi * |A 0 1| / τ) : ℂ) * g k *
          (lctKernel1D A (k * T) (m * (2 * Real.pi / τ) * A 0 1) *
            lctKernel1D A⁻¹ (m * (2 * Real.pi / τ) * A 0 1) (n * T)) =
      if k = n then (T : ℂ) * (Real.sqrt (2 * Real.pi * |A 0 1| / τ) : ℂ) * g n *
        (((2 * Real.pi * |A 0 1|)⁻¹ * N : ℝ) : ℂ) else 0 := by
    intro k hk
    simp_rw [← Finset.mul_sum, sum_lctKernel1D_mul_inv_Ico hb hT hN hτ m₀
      (Finset.mem_range.mp hk) hn]
    split_ifs with hkn
    · subst hkn; rfl
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr hn, ↓reduceIte]
  have hreal : Real.sqrt (2 * Real.pi * |A 0 1| / τ) *
      (T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) * ((2 * Real.pi * |A 0 1|)⁻¹ * N)) = 1 := by
    linear_combination dlct_scale_sq_mul hb hT hN hτ
  have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ) * g n) hreal
  push_cast at hcast ⊢
  linear_combination hcast

/-- Integer-index version of `idlctFrom_dlct` for `0 ≤ n` and `n < N`. -/
theorem idlctFrom_dlct_int {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (hτ : τ = N * T) (m₀ : ℤ) (g : ℤ → ℂ) {n : ℤ}
    (hn0 : 0 ≤ n) (hn : n < N) :
    idlctFrom A τ m₀ N (dlct A τ T N g) n = g n := by
  lift n to ℕ using hn0; exact idlctFrom_dlct hb hT hN hτ m₀ g (by exact_mod_cast hn)

/-- Exact symmetric inversion `idlctSymm A τ M (dlct A τ T (2 * M + 1) g) n = g n` for
`n < 2 * M + 1` when `τ = (2 * M + 1 : ℕ) * T`. -/
theorem idlctSymm_dlct {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ} (hT : 0 < T)
    (M : ℕ) (hτ : τ = (2 * M + 1 : ℕ) * T) (g : ℤ → ℂ) {n : ℕ} (hn : n < 2 * M + 1) :
    idlctSymm A τ M (dlct A τ T (2 * M + 1) g) n = g n := by
  rw [idlctSymm_eq_idlctFrom A τ M rfl]
  exact idlctFrom_dlct hb hT (Nat.succ_pos _) hτ (-(M : ℤ)) g hn

/-- Discrete Parseval identity for the DLCT:
`∑ m ∈ Ico m₀ (m₀ + N), ‖dlct A τ T N g m‖² = T * ∑ n ∈ range N, ‖g n‖²`. -/
theorem sum_norm_sq_dlct {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (hτ : τ = N * T) (m₀ : ℤ) (g : ℤ → ℂ) :
    ∑ m ∈ Finset.Ico m₀ (m₀ + N), ‖dlct A τ T N g m‖ ^ 2 =
      T * ∑ n ∈ Finset.range N, ‖g n‖ ^ 2 := by
  let ωm : ℤ → ℝ := fun m ↦ m * (2 * Real.pi / τ) * A 0 1
  let c : ℂ := ((T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) : ℝ) : ℂ)
  have hc_eq : ((∑ m ∈ Finset.Ico m₀ (m₀ + N), ‖dlct A τ T N g m‖ ^ 2 : ℝ) : ℂ) =
      ((T * ∑ n ∈ Finset.range N, ‖g n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ m : ℤ, ((‖dlct A τ T N g m‖ : ℂ) ^ 2) =
        c ^ 2 * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (g k * star (g n)) * (lctKernel1D A (k * T) (ωm m) * lctKernel1D A⁻¹ (ωm m) (n * T)) := by
      intro m
      have hsq : ((‖dlct A τ T N g m‖ : ℂ) ^ 2) = dlct A τ T N g m * star (dlct A τ T N g m) := by
        exact_mod_cast (mul_star_eq_norm_sq (dlct A τ T N g m)).symm
      rw [hsq, dlct_apply, show (T : ℂ) * (Real.sqrt (2 * Real.pi * |A 0 1| / τ) : ℂ) = c from
          (Complex.ofReal_mul _ _).symm,
        star_mul,
        show star c = c from by dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal],
        star_sum, mul_comm _ c, ← mul_assoc _ c, mul_comm _ c, ← mul_assoc c c, ← sq,
        mul_assoc (c ^ 2)]
      refine congrArg _ (by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [star_mul, star_lctKernel1D hb]; ring)
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico m₀ (m₀ + N), ∑ n ∈ Finset.range N,
        (g k * star (g n)) * (lctKernel1D A (k * T) (ωm m) * lctKernel1D A⁻¹ (ωm m) (n * T)) =
        ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, (g k * star (g n)) *
          ∑ m ∈ Finset.Ico m₀ (m₀ + N),
            lctKernel1D A (k * T) (ωm m) * lctKernel1D A⁻¹ (ωm m) (n * T) :=
      Finset.sum_congr rfl fun k _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [hswap]
    have hinner : ∀ k ∈ Finset.range N,
        ∑ n ∈ Finset.range N, (g k * star (g n)) *
          ∑ m ∈ Finset.Ico m₀ (m₀ + N),
            lctKernel1D A (k * T) (ωm m) * lctKernel1D A⁻¹ (ωm m) (n * T) =
        (g k * star (g k)) * (((2 * Real.pi * |A 0 1|)⁻¹ * N : ℝ) : ℂ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hterm_n : ∀ n ∈ Finset.range N,
          (g k * star (g n)) *
            ∑ m ∈ Finset.Ico m₀ (m₀ + N),
              lctKernel1D A (k * T) (ωm m) * lctKernel1D A⁻¹ (ωm m) (n * T) =
          if n = k then (g k * star (g k)) * (((2 * Real.pi * |A 0 1|)⁻¹ * N : ℝ) : ℂ) else 0 := by
        intro n hn
        rw [sum_lctKernel1D_mul_inv_Ico hb hT hN hτ m₀ hk (Finset.mem_range.mp hn)]
        by_cases h : n = k
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm_n, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hk, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    have hreal : (T * Real.sqrt (2 * Real.pi * |A 0 1| / τ)) ^ 2 *
        ((2 * Real.pi * |A 0 1|)⁻¹ * N) = T := by
      linear_combination T * dlct_scale_sq_mul hb hT hN hτ
    have hconst : c ^ 2 * (((2 * Real.pi * |A 0 1|)⁻¹ * N : ℝ) : ℂ) = (T : ℂ) := by
      dsimp only [c]; exact_mod_cast hreal
    simp_rw [fun k : ℤ ↦ show g k * star (g k) = ((‖g k‖ : ℂ) ^ 2) by
      exact_mod_cast mul_star_eq_norm_sq (g k)]
    rw [mul_left_comm (c ^ 2), hconst, mul_comm]
  exact Complex.ofReal_injective hc_eq

/-- Exact exponential-sum formula for the DLCT of a `K`-sparse down-chirp modulated signal. -/
theorem dlct_downChirp_sparse {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (τ T : ℝ)
    (N K : ℕ) (c : Fin K → ℂ) (idx : Fin K → ℕ) (hidx : ∀ k : Fin K, idx k < N) (m : ℤ) :
    let d : ℤ → ℂ := fun n ↦ ∑ k : Fin K, c k * (if n = (idx k : ℤ) then 1 else 0)
    dlct A τ T N (downChirpSeq A T d) m =
      T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) * lctNormConst (A 0 1) *
        Complex.exp (((A 1 1 * (m * (2 * Real.pi / τ) * A 0 1) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) *
          Complex.I) *
        ∑ k : Fin K, c k *
          Complex.exp (-(((idx k : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I) := by
  intro d
  rw [dlct_apply]
  have hker : ∀ n : ℕ,
      downChirpSeq A T d n * lctKernel1D A (n * T) (m * (2 * Real.pi / τ) * A 0 1) =
      lctNormConst (A 0 1) *
        Complex.exp (((A 1 1 * (m * (2 * Real.pi / τ) * A 0 1) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) *
          Complex.I) *
        (d n * Complex.exp (-(((n : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I)) := by
    intro n
    rw [downChirpSeq_apply, lctKernel1D_apply]
    have hchirp : star (discreteChirp A T n) *
        Complex.exp (((A 0 0 * ((n : ℝ) * T) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [discreteChirp_apply] using star_discreteChirp_mul A T n
    have hexp : Complex.exp (-(((m * (2 * Real.pi / τ) * A 0 1 * ((n : ℝ) * T) / A 0 1 : ℝ) : ℂ) *
        Complex.I)) =
        Complex.exp (-(((n : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I) := by
      congr 2; push_cast; field_simp [hb]
    rw [hexp]
    linear_combination (lctNormConst (A 0 1) *
      Complex.exp (((A 1 1 * (m * (2 * Real.pi / τ) * A 0 1) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) *
        Complex.I) *
      (d n * Complex.exp (-(((n : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I))) * hchirp
  simp_rw [hker, ← Finset.mul_sum]
  have hsum_swap : ∑ n ∈ Finset.range N,
      d n * Complex.exp (-(((n : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I) =
      ∑ k : Fin K, c k *
        Complex.exp (-(((idx k : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I) := by
    simp only [d, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_n : ∀ n ∈ Finset.range N,
        c k * (if (n : ℤ) = (idx k : ℤ) then (1 : ℂ) else 0) *
          Complex.exp (-(((n : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I) =
        if n = idx k then
          c k * Complex.exp (-(((idx k : ℝ) * T * m * (2 * Real.pi / τ) : ℝ) : ℂ) * Complex.I)
        else 0 := fun n _ ↦ by by_cases h : n = idx k <;> simp [h]
    rw [Finset.sum_congr rfl hterm_n, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr (hidx k), ↓reduceIte]
  rw [hsum_swap]; ring

/-- DFT-frequency form of `dlct_downChirp_sparse` when `τ = N * T` (`0 < T`, `0 < N`). -/
theorem dlct_downChirp_sparse_eq_dft {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {τ T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) (hτ : τ = N * T) (K : ℕ) (c : Fin K → ℂ) (idx : Fin K → ℕ)
    (hidx : ∀ k : Fin K, idx k < N) (m : ℤ) :
    let d : ℤ → ℂ := fun n ↦ ∑ k : Fin K, c k * (if n = (idx k : ℤ) then 1 else 0)
    dlct A τ T N (downChirpSeq A T d) m =
      T * Real.sqrt (2 * Real.pi * |A 0 1| / τ) * lctNormConst (A 0 1) *
        Complex.exp (((A 1 1 * (m * (2 * Real.pi / τ) * A 0 1) ^ 2 / (2 * A 0 1) : ℝ) : ℂ) *
          Complex.I) *
        ∑ k : Fin K, c k *
          Complex.exp (-(((idx k : ℝ) * m * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I) := by
  intro d
  rw [dlct_downChirp_sparse hb τ T N K c idx hidx m]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 3; push_cast; rw [hτ]; push_cast; field_simp [hT.ne', (Nat.cast_ne_zero.mpr hN.ne')]

/-- Principal-branch identity relating the discrete frequency step `√(2π b / τ)` and
`lctNormConst b` to `(-i / τ)^{1/2}` for `0 < b` and `0 < τ`. -/
theorem sqrt_omega0_mul_lctNormConst_of_pos {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    (Real.sqrt (2 * Real.pi * b / τ) : ℂ) * lctNormConst b =
      (-Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [lctNormConst_eq hb.ne', lctPhaseFactor_of_pos hb, abs_of_pos hb]
  have hreal : Real.sqrt (2 * Real.pi * b / τ) *
      (b ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹) = τ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.two_pi_pos.le,
      Real.sqrt_eq_rpow b, Real.rpow_neg hb.le, Real.sqrt_eq_rpow τ, Real.rpow_neg hτ.le]
    field_simp [(Real.rpow_pos_of_pos hb _).ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  have hcpow : (-Complex.I / (τ : ℂ)) ^ (1 / 2 : ℂ) =
      ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
    have hτ_inv : 0 < τ⁻¹ := inv_pos.mpr hτ
    have hlog_negI : (-Complex.I) ^ (1 / 2 : ℂ) =
        Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log, norm_neg,
        Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_I]
      congr 1; push_cast; ring
    have hpow_tau : Complex.exp (((Real.log τ⁻¹ : ℝ) : ℂ) * (1 / 2 : ℂ)) =
        ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Real.log_inv, Complex.ofReal_neg, Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [show -Complex.I / (τ : ℂ) = ((τ⁻¹ : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hτ_inv.ne')
        (neg_ne_zero.mpr Complex.I_ne_zero)),
      Complex.log_ofReal_mul hτ_inv (neg_ne_zero.mpr Complex.I_ne_zero), add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), hlog_negI, hpow_tau]
  rw [hcpow, show (Real.sqrt (2 * Real.pi * b / τ) : ℂ) *
      (Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
        ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (2 * Real.pi * b / τ) *
        (b ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹) : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) by push_cast; ring, hreal]

end DLCT

/-! ### LCT discrete convolution and difference filters -/

section LCTConvolution

/-- Chirp-modulated discrete linear canonical convolution of sequences `f, g : ℤ → ℂ`. -/
def lctConv (A : SL(2, ℝ)) (T : ℝ) (f g : ℤ → ℂ) (n : ℤ) : ℂ :=
  lctNormConst (A 0 1) * star (discreteChirp A T n) *
    ∑' k : ℤ, upChirpSeq A T f k * upChirpSeq A T g (n - k)

theorem lctConv_def (A : SL(2, ℝ)) (T : ℝ) (f g : ℤ → ℂ) (n : ℤ) : lctConv A T f g n =
    lctNormConst (A 0 1) * star (discreteChirp A T n) *
      ∑' k : ℤ, upChirpSeq A T f k * upChirpSeq A T g (n - k) := by rfl

@[simp, grind =]
theorem lctConv_apply (A : SL(2, ℝ)) (T : ℝ) (f g : ℤ → ℂ) (n : ℤ) : lctConv A T f g n =
    lctNormConst (A 0 1) * star (discreteChirp A T n) *
      ∑' k : ℤ, upChirpSeq A T f k * upChirpSeq A T g (n - k) := by rfl

/-- Up-chirp modulation turns LCT convolution into standard discrete convolution scaled by
`lctNormConst (A 0 1)`. -/
theorem upChirpSeq_lctConv (A : SL(2, ℝ)) (T : ℝ) (f g : ℤ → ℂ) (n : ℤ) :
    upChirpSeq A T (lctConv A T f g) n =
      lctNormConst (A 0 1) * ∑' k : ℤ, upChirpSeq A T f k * upChirpSeq A T g (n - k) := by
  rw [upChirpSeq_apply, lctConv_apply]
  linear_combination (lctNormConst (A 0 1) *
    ∑' k : ℤ, upChirpSeq A T f k * upChirpSeq A T g (n - k)) * discreteChirp_mul_star A T n

/-- Commutativity of LCT discrete convolution: `lctConv A T f g = lctConv A T g f`. -/
theorem lctConv_comm (A : SL(2, ℝ)) (T : ℝ) (f g : ℤ → ℂ) :
    lctConv A T f g = lctConv A T g f := by
  ext n; rw [lctConv_apply, lctConv_apply]; congr 1
  rw [← (Equiv.subLeft n).tsum_eq]
  exact tsum_congr fun k ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Associativity of LCT discrete convolution on `ℓ¹(ℤ)`. -/
theorem lctConv_assoc (A : SL(2, ℝ)) (T : ℝ) {f g h : ℤ → ℂ}
    (hf : Summable (fun n : ℤ ↦ ‖f n‖)) (hg : Summable (fun n : ℤ ↦ ‖g n‖))
    (hh : Summable (fun n : ℤ ↦ ‖h n‖)) :
    lctConv A T (lctConv A T f g) h = lctConv A T f (lctConv A T g h) := by
  ext n
  rw [lctConv_apply, lctConv_apply]
  simp_rw [upChirpSeq_lctConv, ← tsum_mul_left, ← tsum_mul_right]
  have hF : Summable (fun k : ℤ ↦ ‖upChirpSeq A T f k‖) := by
    simpa only [upChirpSeq_apply, norm_mul, norm_discreteChirp, one_mul] using hf
  have hG : Summable (fun k : ℤ ↦ ‖upChirpSeq A T g k‖) := by
    simpa only [upChirpSeq_apply, norm_mul, norm_discreteChirp, one_mul] using hg
  have hH : Summable (fun k : ℤ ↦ ‖upChirpSeq A T h k‖) := by
    simpa only [upChirpSeq_apply, norm_mul, norm_discreteChirp, one_mul] using hh
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k : ℤ, ‖upChirpSeq A T h k‖ ≤ M :=
    ⟨∑' k : ℤ, ‖upChirpSeq A T h k‖, fun k ↦ hH.le_tsum k fun _ _ ↦ norm_nonneg _⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hsum_jk : Summable (fun p : ℤ × ℤ ↦
      upChirpSeq A T f p.1 * upChirpSeq A T g p.2 * upChirpSeq A T h (n - p.1 - p.2)) := by
    refine Summable.of_norm_bounded
      ((hF.mul_of_nonneg hG (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right M) fun p ↦ ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  have hsum_mj : Summable (fun q : ℤ × ℤ ↦
      upChirpSeq A T f q.2 * upChirpSeq A T g (q.1 - q.2) * upChirpSeq A T h (n - q.1)) := by
    rw [← sumDiffEquiv.summable_iff]
    refine hsum_jk.congr fun p ↦ ?_
    simp only [Function.comp_apply, sumDiffEquiv_apply, add_sub_cancel_left, sub_add_eq_sub_sub]
  simp_rw [fun m j : ℤ ↦ show lctNormConst (A 0 1) * (upChirpSeq A T f j *
      upChirpSeq A T g (m - j)) * upChirpSeq A T h (n - m) =
      lctNormConst (A 0 1) *
        (upChirpSeq A T f j * upChirpSeq A T g (m - j) * upChirpSeq A T h (n - m)) by ring,
    fun j k : ℤ ↦ show upChirpSeq A T f j * (lctNormConst (A 0 1) *
      (upChirpSeq A T g k * upChirpSeq A T h (n - j - k))) =
      lctNormConst (A 0 1) *
        (upChirpSeq A T f j * upChirpSeq A T g k * upChirpSeq A T h (n - j - k)) by ring,
    tsum_mul_left]
  congr 2
  rw [← hsum_mj.tsum_prod, ← sumDiffEquiv.tsum_eq]
  refine (tsum_congr fun p ↦ ?_).trans hsum_jk.tsum_prod
  simp only [sumDiffEquiv_apply, add_sub_cancel_left, sub_add_eq_sub_sub]

/-- Discrete-time LCT convolution theorem: DTLCT maps `lctConv A T f g` to the chirp-weighted
pointwise product of `dtlct A T f` and `dtlct A T g`. -/
theorem dtlct_lctConv (A : SL(2, ℝ)) {T : ℝ} (hT : 0 < T)
    {f g : ℤ → ℂ} (hf : Summable (fun n : ℤ ↦ ‖f n‖)) (hg : Summable (fun n : ℤ ↦ ‖g n‖))
    (ω : ℝ) :
    dtlct A T (lctConv A T f g) ω =
      (Complex.exp (-(((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) / T) *
        dtlct A T f ω * dtlct A T g ω := by
  let E : ℂ := Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)
  let E_inv : ℂ := Complex.exp (-(((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I))
  let C : ℂ := lctNormConst (A 0 1)
  let phase : ℤ → ℂ := fun m ↦ Complex.exp (-(((ω * (m * T) / A 0 1 : ℝ) : ℂ) * Complex.I))
  have hphase_add : ∀ j k : ℤ, phase j * phase k = phase (j + k) := fun j k ↦ by
    simp only [phase, ← Complex.exp_add]; congr 1; push_cast; ring
  have hker : ∀ (u : ℤ → ℂ) (m : ℤ),
      u m * lctKernel1D A (m * T) ω = C * E * (upChirpSeq A T u m * phase m) := fun u m ↦ by
    rw [upChirpSeq_apply, lctKernel1D_apply, discreteChirp_apply]; dsimp only [C, E, phase]; ring
  rw [dtlct_apply, dtlct_apply, dtlct_apply]
  simp_rw [hker, upChirpSeq_lctConv]
  have hF : Summable (fun j : ℤ ↦ ‖upChirpSeq A T f j * phase j‖) := by
    simpa only [phase, norm_mul, upChirpSeq_apply, norm_discreteChirp, norm_exp_neg_ofReal_mul_I,
      one_mul, mul_one] using hf
  have hG : Summable (fun k : ℤ ↦ ‖upChirpSeq A T g k * phase k‖) := by
    simpa only [phase, norm_mul, upChirpSeq_apply, norm_discreteChirp, norm_exp_neg_ofReal_mul_I,
      one_mul, mul_one] using hg
  have hsum_jk : Summable (fun p : ℤ × ℤ ↦
      upChirpSeq A T f p.1 * upChirpSeq A T g p.2 * phase (p.1 + p.2)) := by
    refine (hF.mul_of_nonneg hG (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      fun p ↦ ?_
    simp only [phase, norm_mul, upChirpSeq_apply, norm_discreteChirp, one_mul,
      norm_exp_neg_ofReal_mul_I, mul_one, le_rfl]
  have hsum_nj : Summable (fun q : ℤ × ℤ ↦
      upChirpSeq A T f q.2 * upChirpSeq A T g (q.1 - q.2) * phase q.1) := by
    rw [← sumDiffEquiv.summable_iff]
    refine hsum_jk.congr fun p ↦ ?_
    simp only [Function.comp_apply, sumDiffEquiv_apply, add_sub_cancel_left]
  have htsum_conv :
      (∑' n : ℤ, C * (∑' j : ℤ, upChirpSeq A T f j * upChirpSeq A T g (n - j)) * phase n) =
      C * ((∑' j : ℤ, upChirpSeq A T f j * phase j) *
        (∑' k : ℤ, upChirpSeq A T g k * phase k)) := by
    have hL : (∑' n : ℤ, C * (∑' j : ℤ, upChirpSeq A T f j * upChirpSeq A T g (n - j)) * phase n) =
        C * ∑' n : ℤ, ∑' j : ℤ, upChirpSeq A T f j * upChirpSeq A T g (n - j) * phase n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc, ← tsum_mul_right]
    rw [hL]
    congr 1
    rw [← hsum_nj.tsum_prod, ← sumDiffEquiv.tsum_eq,
      tsum_mul_tsum_of_summable_norm hF hG]
    exact tsum_congr fun p ↦ by
      simp only [sumDiffEquiv_apply, add_sub_cancel_left, ← hphase_add]; ring
  rw [show lctNormConst (A 0 1) = C from rfl]
  change (T : ℂ) * ∑' n : ℤ, C * E * (C * (∑' j : ℤ, upChirpSeq A T f j *
      upChirpSeq A T g (n - j)) * phase n) =
    (E_inv / (T : ℂ)) * ((T : ℂ) * ∑' j : ℤ, C * E * (upChirpSeq A T f j * phase j)) *
      ((T : ℂ) * ∑' k : ℤ, C * E * (upChirpSeq A T g k * phase k))
  simp_rw [tsum_mul_left]
  rw [htsum_conv]
  have hE_inv : E_inv * E = 1 := by
    dsimp only [E_inv, E]; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  set S1 : ℂ := ∑' j : ℤ, upChirpSeq A T f j * phase j
  set S2 : ℂ := ∑' k : ℤ, upChirpSeq A T g k * phase k
  calc (T : ℂ) * (C * E * (C * (S1 * S2)))
      = (E_inv * E) * ((T : ℂ)⁻¹ * (T : ℂ)) * ((T : ℂ) * C ^ 2 * E * S1 * S2) := by
        rw [hE_inv, inv_mul_cancel₀ hTc]; ring
    _ = (E_inv / (T : ℂ)) * ((T : ℂ) * (C * E * S1)) * ((T : ℂ) * (C * E * S2)) := by ring

/-- Frequency response `lctDiffSpectrum A T ω` of the first-order discrete LCT backward
difference operator. -/
def lctDiffSpectrum (A : SL(2, ℝ)) (T : ℝ) (ω : ℝ) : ℂ :=
  T * Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
    (1 - Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I)))

theorem lctDiffSpectrum_def (A : SL(2, ℝ)) (T : ℝ) (ω : ℝ) : lctDiffSpectrum A T ω =
    T * Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
      (1 - Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I))) := by rfl

@[simp, grind =]
theorem lctDiffSpectrum_apply (A : SL(2, ℝ)) (T : ℝ) (ω : ℝ) : lctDiffSpectrum A T ω =
    T * Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
      (1 - Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I))) := by rfl

/-- Impulse response `lctDiffFilter A T` of the first-order discrete LCT backward difference
operator. -/
def lctDiffFilter (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : ℂ :=
  (lctNormConst (A 0 1))⁻¹ * star (discreteChirp A T n) *
    ((if n = 0 then 1 else 0) - (if n = 1 then 1 else 0))

theorem lctDiffFilter_def (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : lctDiffFilter A T n =
    (lctNormConst (A 0 1))⁻¹ * star (discreteChirp A T n) *
      ((if n = 0 then 1 else 0) - (if n = 1 then 1 else 0)) := by rfl

@[simp, grind =]
theorem lctDiffFilter_apply (A : SL(2, ℝ)) (T : ℝ) (n : ℤ) : lctDiffFilter A T n =
    (lctNormConst (A 0 1))⁻¹ * star (discreteChirp A T n) *
      ((if n = 0 then 1 else 0) - (if n = 1 then 1 else 0)) := by rfl

/-- Magnitude response of the LCT difference spectrum:
`‖lctDiffSpectrum A T ω‖ = 2 * |T| * |sin(ω T / (2 A 0 1))|`. -/
theorem norm_lctDiffSpectrum (A : SL(2, ℝ)) (T : ℝ) (ω : ℝ) :
    ‖lctDiffSpectrum A T ω‖ = 2 * |T| * |Real.sin (ω * T / (2 * A 0 1))| := by
  rw [lctDiffSpectrum_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  set θ : ℝ := ω * T / (2 * A 0 1)
  have h1m : 1 - Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    have hexp2 : Complex.exp (-((θ : ℂ) * Complex.I)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    have hmul_exp : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
    have hcos : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 :=
      eq_sub_of_add_eq (by exact_mod_cast Real.cos_sq_add_sin_sq θ)
    have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
    rw [← hmul_exp, hexp2]
    calc 1 - ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
        = 1 - (Real.cos θ : ℂ) ^ 2 + 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * Complex.I -
            (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 2 * (Real.sin θ : ℂ) ^ 2 + 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * Complex.I := by
          rw [hcos, Complex.I_sq]; ring
      _ = ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
            (2 * Complex.I * (Real.sin θ : ℂ)) := by
          linear_combination 2 * (Real.sin θ : ℂ) ^ 2 * hI2
  rw [h1m, norm_mul, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- The DTLCT of `lctDiffFilter A T` equals `lctDiffSpectrum A T`. -/
theorem dtlct_lctDiffFilter {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (T ω : ℝ) :
    dtlct A T (lctDiffFilter A T) ω = lctDiffSpectrum A T ω := by
  rw [dtlct_apply, lctDiffSpectrum_apply]
  have hfin : ∑' n : ℤ, lctDiffFilter A T n * lctKernel1D A (n * T) ω =
      ∑ n ∈ ({0, 1} : Finset ℤ), lctDiffFilter A T n * lctKernel1D A (n * T) ω := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [lctDiffFilter_apply, ite_eq_right hn.1, ite_eq_right hn.2, sub_zero, mul_zero, zero_mul]
  rw [hfin, Finset.sum_pair (by decide)]
  have hC : (lctNormConst (A 0 1))⁻¹ * lctNormConst (A 0 1) = 1 :=
    inv_mul_cancel₀ (lctNormConst_ne_zero hb)
  have h0 : lctDiffFilter A T 0 * lctKernel1D A ((0 : ℤ) * T) ω =
      Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [lctDiffFilter_apply, lctKernel1D_apply, discreteChirp_apply]
    simp only [↓reduceIte, zero_ne_one, sub_zero, mul_one, Int.cast_zero, zero_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, star_one, neg_zero]
    linear_combination (Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) * hC
  have h1 : lctDiffFilter A T 1 * lctKernel1D A ((1 : ℤ) * T) ω =
      -Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I)) := by
    rw [lctDiffFilter_apply, lctKernel1D_apply]
    have hchirp1 : star (discreteChirp A T 1) *
        Complex.exp (((A 0 0 * T ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [discreteChirp_apply] using star_discreteChirp_mul A T 1
    simp only [one_ne_zero, ↓reduceIte, zero_sub, Int.cast_one, one_mul]
    set Eω : ℂ := Complex.exp (((A 1 1 * ω ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((ω * T / A 0 1 : ℝ) : ℂ) * Complex.I))
    have hstep1 : -((lctNormConst (A 0 1))⁻¹ * lctNormConst (A 0 1)) *
        (star (discreteChirp A T 1) *
          Complex.exp (((A 0 0 * T ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) * Eω = -Eω := by
      rw [hC, hchirp1, mul_one, neg_one_mul]
    linear_combination hstep1
  rw [h0, h1]; ring

/-- Inverse DTLCT of `lctDiffSpectrum A T` recovers `lctDiffFilter A T`. -/
theorem idtlct_lctDiffSpectrum {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    idtlct A T (lctDiffSpectrum A T) n = lctDiffFilter A T n := by
  rw [show lctDiffSpectrum A T = dtlct A T (lctDiffFilter A T) from
    funext fun ω ↦ (dtlct_lctDiffFilter hb T ω).symm]
  refine idtlct_dtlct_of_finite hb hT ⟨2, fun k hk ↦ ?_⟩ n
  rw [lctDiffFilter_apply, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, mul_zero]

/-- Convolution with `lctDiffFilter A T` computes the chirp-modulated backward difference
`star (discreteChirp A T n) * backwardDiff (1 : ℤ) (upChirpSeq A T u) n`. -/
theorem lctConv_lctDiffFilter_eq_backwardDiff {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (T : ℝ)
    (u : ℤ → ℂ) (n : ℤ) :
    lctConv A T u (lctDiffFilter A T) n =
      star (discreteChirp A T n) * backwardDiff (1 : ℤ) (upChirpSeq A T u) n := by
  rw [lctConv_apply]
  have hup : ∀ m : ℤ, upChirpSeq A T (lctDiffFilter A T) m =
      (lctNormConst (A 0 1))⁻¹ * ((if m = 0 then 1 else 0) - (if m = 1 then 1 else 0)) := fun m ↦ by
    rw [upChirpSeq_apply, lctDiffFilter_apply]
    linear_combination ((lctNormConst (A 0 1))⁻¹ *
      ((if m = 0 then (1 : ℂ) else 0) - (if m = 1 then 1 else 0))) *
      discreteChirp_mul_star A T m
  have hfin : ∑' k : ℤ, upChirpSeq A T u k * upChirpSeq A T (lctDiffFilter A T) (n - k) =
      ∑ k ∈ ({n, n - 1} : Finset ℤ),
        upChirpSeq A T u k * upChirpSeq A T (lctDiffFilter A T) (n - k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hup, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, mul_zero, mul_zero]
  rw [hfin, Finset.sum_pair (by omega),
    show upChirpSeq A T (lctDiffFilter A T) (n - n) = (lctNormConst (A 0 1))⁻¹ by
      rw [hup, sub_self, ite_eq_left rfl, ite_eq_right zero_ne_one, sub_zero, mul_one],
    show upChirpSeq A T (lctDiffFilter A T) (n - (n - 1)) = -(lctNormConst (A 0 1))⁻¹ by
      rw [hup, show n - (n - 1) = 1 by ring, ite_eq_right one_ne_zero, ite_eq_left rfl,
        zero_sub, mul_neg_one],
    backwardDiff_apply]
  linear_combination (star (discreteChirp A T n) *
    (upChirpSeq A T u n - upChirpSeq A T u (n - 1))) * mul_inv_cancel₀ (lctNormConst_ne_zero hb)

/-- Convolution with `lctDiffFilter A T` computes the step-phase backward difference
`u n - lctStepPhase A T n * u (n - 1)`. -/
theorem lctConv_lctDiffFilter {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (T : ℝ) (u : ℤ → ℂ) (n : ℤ) :
    lctConv A T u (lctDiffFilter A T) n = u n - lctStepPhase A T n * u (n - 1) := by
  rw [lctConv_lctDiffFilter_eq_backwardDiff hb, backwardDiff_apply, upChirpSeq_apply,
    upChirpSeq_apply]
  linear_combination u n * star_discreteChirp_mul A T n -
    u (n - 1) * star_discreteChirp_mul_pred A T n

/-- Iterated convolution with `lctDiffFilter A T` computes the chirp-modulated second backward
difference `star (discreteChirp A T n) * backwardDiff (1 : ℤ) (backwardDiff (1 : ℤ)
(upChirpSeq A T u)) n`. -/
theorem lctConv_lctDiffFilter_second {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (T : ℝ)
    (u : ℤ → ℂ) (n : ℤ) :
    lctConv A T (lctConv A T u (lctDiffFilter A T)) (lctDiffFilter A T) n =
      star (discreteChirp A T n) *
        backwardDiff (1 : ℤ) (backwardDiff (1 : ℤ) (upChirpSeq A T u)) n := by
  rw [lctConv_lctDiffFilter_eq_backwardDiff hb]
  congr 2; ext m
  rw [upChirpSeq_apply, lctConv_lctDiffFilter_eq_backwardDiff hb, ← mul_assoc,
    discreteChirp_mul_star, one_mul]

end LCTConvolution

end MeasureTheory

end
