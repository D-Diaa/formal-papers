module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
import TauCeti.Probability.Distributions.MarchenkoPastur.Stability
import TauCeti.Probability.McDiarmid.Basic

/-!
# Sample Covariance Resolvent Estimates and Concentration

This module develops reusable complex-resolvent estimates, leave-one-out Sherman–Morrison
identities, McDiarmid almost-sure concentration, and expected resolvent convergence to the
Marchenko–Pastur law for real sample covariance matrices under standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.PosSemidef.im_mul_one_add_mul_quadForm_resolvent_ge`,
  `PaperLib.Matrix.PosSemidef.one_add_mul_quadForm_resolvent_ne_zero`,
  `PaperLib.Matrix.PosSemidef.norm_inv_one_add_mul_quadForm_resolvent_le`,
  `PaperLib.Matrix.PosSemidef.one_add_mul_resolventTransform_ne_zero`,
  `PaperLib.Matrix.PosSemidef.norm_inv_one_add_mul_resolventTransform_le`: upper half-plane lower
  bounds and inverse norm estimates for quadratic forms and Stieltjes transforms of positive
  semidefinite real matrices.
* `PaperLib.Matrix.realPartResolvent`, `PaperLib.Matrix.imagPartResolvent`,
  `PaperLib.Matrix.IsHermitian.posSemidef_realPartResolvent_shifted`,
  `PaperLib.Matrix.IsHermitian.l2_opNorm_realPartResolvent_shifted_le`,
  `PaperLib.Matrix.IsHermitian.posSemidef_imagPartResolvent_smul`,
  `PaperLib.Matrix.IsHermitian.l2_opNorm_imagPartResolvent_smul_le`,
  `PaperLib.Matrix.norm_quadForm_resolvent_sub_trace_le`: decomposition of the complex
  resolvent of a real symmetric matrix into bounded real positive semidefinite contractions.
* `PaperLib.Matrix.leaveOneOutSampleCovariance`,
  `PaperLib.Matrix.posSemidef_leaveOneOutSampleCovariance`,
  `PaperLib.Matrix.isHermitian_leaveOneOutSampleCovariance`,
  `PaperLib.Matrix.sampleCovariance_eq_leaveOneOut_add`,
  `PaperLib.Matrix.norm_resolventTransform_sampleCovariance_sub_leaveOneOut_le`,
  `PaperLib.Matrix.sampleCovariance_quadratic_residual_eq`: leave-one-out sample covariance
  matrices and the Sherman–Morrison quadratic residual identity for the Stieltjes transform.
* `PaperLib.ProbabilityTheory.ae_tendsto_resolventTransform_sampleCovariance_sub_mean`: almost-sure
  vanishing of sample covariance Stieltjes-transform fluctuations via McDiarmid's inequality and
  Borel–Cantelli.
* `PaperLib.ProbabilityTheory.tendsto_integral_resolventTransform_sampleCovariance_marchenkoPastur`:
  convergence of the expected sample covariance Stieltjes transform to the Marchenko–Pastur
  Stieltjes transform under quadratic-form weak concentration.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace PaperLib.Matrix

private lemma isHermitian_map_ofReal {n : Type*} {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    (S.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  have h := congr_fun (congr_fun hS i) j
  simpa [conjTranspose_apply] using congr_arg Complex.ofReal h

section RealResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma map_ofReal_mul_transpose_eq_one {U : Matrix n n ℝ} (hU : U * Uᵀ = 1) :
    U.map Complex.ofReal * (U.map Complex.ofReal)ᵀ = 1 := by
  ext i j
  have h := congr_arg Complex.ofReal (congr_fun (congr_fun hU i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] at h ⊢
  exact h

private lemma inv_sub_smul_one_real_eq {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (S.map Complex.ofReal - z • 1)⁻¹ =
      ((hS.eigenvectorUnitary : Matrix n n ℝ).map Complex.ofReal) *
        diagonal (fun j ↦ ((hS.eigenvalues j : ℂ) - z)⁻¹) *
        ((hS.eigenvectorUnitary : Matrix n n ℝ).map Complex.ofReal)ᵀ := by
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  let Uℂ : Matrix n n ℂ := U.map Complex.ofReal
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hS.eigenvectorUnitary.2.2
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hS.eigenvectorUnitary.2.1
  have hUℂ_mul : Uℂ * Uℂᵀ = 1 := map_ofReal_mul_transpose_eq_one hU_mul
  have hUℂ_mul' : Uℂᵀ * Uℂ = 1 := by
    have h := map_ofReal_mul_transpose_eq_one (U := Uᵀ) (by simpa using hU_mul')
    have htr : Uᵀ.map Complex.ofReal = Uℂᵀ := rfl
    rwa [htr, Matrix.transpose_transpose] at h
  have hS_spec : S = U * diagonal hS.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hS.spectral_theorem
  have hSℂ_spec : S.map Complex.ofReal - z • 1 =
      Uℂ * diagonal (fun j ↦ (hS.eigenvalues j : ℂ) - z) * Uℂᵀ := by
    have h1 : S.map Complex.ofReal = Uℂ * diagonal (fun j ↦ (hS.eigenvalues j : ℂ)) * Uℂᵀ := by
      ext i j
      have h := congr_arg Complex.ofReal (congr_fun (congr_fun hS_spec i) j)
      simp only [Uℂ, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        apply_ite Complex.ofReal, Complex.ofReal_zero] at h ⊢
      exact h
    have hdiag_z : diagonal (fun _ : n ↦ z) = z • (1 : Matrix n n ℂ) := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]
    have h2 : z • (1 : Matrix n n ℂ) = Uℂ * diagonal (fun _ : n ↦ z) * Uℂᵀ := by
      rw [hdiag_z, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUℂ_mul]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  have hne (j : n) : (hS.eigenvalues j : ℂ) - z ≠ 0 := fun h0 ↦
    hz (by simpa using congr_arg Complex.im h0)
  refine Matrix.inv_eq_right_inv ?_
  rw [hSℂ_spec]
  calc (Uℂ * diagonal (fun j ↦ (hS.eigenvalues j : ℂ) - z) * Uℂᵀ) *
        (Uℂ * diagonal (fun j ↦ ((hS.eigenvalues j : ℂ) - z)⁻¹) * Uℂᵀ)
      = Uℂ * (diagonal (fun j ↦ (hS.eigenvalues j : ℂ) - z) * (Uℂᵀ * Uℂ) *
          diagonal (fun j ↦ ((hS.eigenvalues j : ℂ) - z)⁻¹)) * Uℂᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUℂ_mul', Matrix.mul_one, diagonal_mul_diagonal]
                simp [mul_inv_cancel₀ (hne _), hUℂ_mul]

private lemma inv_sub_smul_one_real_apply {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i j : n) :
    (S.map Complex.ofReal - z • 1)⁻¹ i j =
      ∑ k, ((hS.eigenvectorUnitary : Matrix n n ℝ) i k : ℂ) *
        ((hS.eigenvalues k : ℂ) - z)⁻¹ *
        ((hS.eigenvectorUnitary : Matrix n n ℝ) j k : ℂ) := by
  rw [inv_sub_smul_one_real_eq hS hz, Matrix.mul_apply]; simp [Matrix.mul_diagonal]

private lemma quadForm_inv_sub_smul_one_real {S : Matrix n n ℝ} (hS : S.IsHermitian)
    (u : n → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (fun i ↦ (u i : ℂ)) ⬝ᵥ ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (u i : ℂ))) =
      ∑ k, (((((hS.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ u) k : ℝ) ^ 2 : ℝ) : ℂ) *
        ((hS.eigenvalues k : ℂ) - z)⁻¹ := by
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  let Uℂ : Matrix n n ℂ := U.map Complex.ofReal
  let uℂ : n → ℂ := fun i ↦ (u i : ℂ)
  have hUℂu : Uℂᵀ *ᵥ uℂ = fun k ↦ ((Uᵀ *ᵥ u) k : ℂ) := by
    ext k; simp [Uℂ, uℂ, Matrix.mulVec, dotProduct]
  have hvec : uℂ ᵥ* Uℂ = Uℂᵀ *ᵥ uℂ := by
    ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [inv_sub_smul_one_real_eq hS hz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hvec, hUℂu]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma normSq_real_sub (lam : ℝ) (z : ℂ) :
    Complex.normSq ((lam : ℂ) - z) = (lam - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]; ring

private lemma im_mul_inv_real_sub_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * ((lam : ℂ) - z)⁻¹).im := by
  have heq : (z * ((lam : ℂ) - z)⁻¹).im = lam * z.im / ((lam - z.re) ^ 2 + z.im ^ 2) := by
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, normSq_real_sub]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]; ring
  rw [heq]; positivity

private lemma resolventTransform_spectralMeasure_real {S : Matrix n n ℝ} [Nonempty n]
    (hS : S.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (S.spectralMeasure hS : Measure ℝ) z =
      ((Fintype.card n : ℕ) : ℂ)⁻¹ * (S.map Complex.ofReal - z • 1)⁻¹.trace := by
  have hSℂ := isHermitian_map_ofReal hS
  rw [← Matrix.spectralMeasure_map_ofReal S hSℂ]
  exact Matrix.resolventTransform_spectralMeasure (S.map Complex.ofReal) hSℂ
    (hSℂ.notMem_spectrum_of_im_ne_zero (by simpa using hz))

private lemma trace_inv_sub_smul_one_real {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (S.map Complex.ofReal - z • 1)⁻¹.trace = ∑ j, ((hS.eigenvalues j : ℂ) - z)⁻¹ := by
  let U : Matrix n n ℝ := hS.eigenvectorUnitary
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hS.eigenvectorUnitary.2.1
  have hUℂ_mul' : (U.map Complex.ofReal)ᵀ * U.map Complex.ofReal = 1 := by
    have h := map_ofReal_mul_transpose_eq_one (U := Uᵀ) (by simpa using hU_mul')
    have htr : Uᵀ.map Complex.ofReal = (U.map Complex.ofReal)ᵀ := rfl
    rwa [htr, Matrix.transpose_transpose] at h
  rw [inv_sub_smul_one_real_eq hS hz, Matrix.trace_mul_cycle, hUℂ_mul', Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma norm_inv_le_of_im_mul_ge {z w : ℂ} (hz : 0 < z.im) (him : z.im ≤ (z * w).im) :
    w ≠ 0 ∧ ‖w⁻¹‖ ≤ ‖z‖ / z.im := by
  have hw : w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, Complex.zero_im] at him; linarith
  refine ⟨hw, ?_⟩
  have hnorm : z.im ≤ ‖z‖ * ‖w‖ := by
    calc z.im ≤ (z * w).im := him
      _ ≤ |(z * w).im| := le_abs_self _
      _ ≤ ‖z * w‖ := Complex.abs_im_le_norm _
      _ = ‖z‖ * ‖w‖ := norm_mul z w
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 hw) hz]
  simpa [mul_comm] using hnorm

private lemma im_mul_one_add_mul_resolventTransform_ge [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {y : ℝ} (hy : 0 ≤ y) {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (z * (1 + (y : ℂ) *
      resolventTransform (S.spectralMeasure hS.isHermitian : Measure ℝ) z)).im := by
  rw [resolventTransform_spectralMeasure_real hS.isHermitian hz.ne',
    trace_inv_sub_smul_one_real hS.isHermitian hz.ne', mul_add, mul_one, Complex.add_im]
  have hcoeff : z * ((y : ℂ) * (((Fintype.card n : ℕ) : ℂ)⁻¹ *
      ∑ j, ((hS.isHermitian.eigenvalues j : ℂ) - z)⁻¹)) =
      ((y * ((Fintype.card n : ℝ)⁻¹) : ℝ) : ℂ) *
        ∑ j, z * ((hS.isHermitian.eigenvalues j : ℂ) - z)⁻¹ := by
    simp only [Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcoeff, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  have hnn : 0 ≤ y * (Fintype.card n : ℝ)⁻¹ *
      ∑ j, (z * ((hS.isHermitian.eigenvalues j : ℂ) - z)⁻¹).im :=
    mul_nonneg (mul_nonneg hy (by positivity))
      (Finset.sum_nonneg fun j _ ↦ im_mul_inv_real_sub_nonneg (hS.eigenvalues_nonneg j) hz)
  linarith

/-- For a real positive semidefinite matrix `S`, `c ≥ 0`, `u : n → ℝ`, and `0 < z.im`,
the imaginary part of `z * (1 + c * uᵀ (S - z I)⁻¹ u)` is bounded below by `z.im`. -/
theorem PosSemidef.im_mul_one_add_mul_quadForm_resolvent_ge {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (z * (1 + (c : ℂ) * ((fun i ↦ (u i : ℂ)) ⬝ᵥ
      ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (u i : ℂ)))))).im := by
  rw [quadForm_inv_sub_smul_one_real hS.isHermitian u hz.ne', mul_add, mul_one, Complex.add_im]
  have hcoeff : z * ((c : ℂ) * ∑ k,
      (((((hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ u) k : ℝ) ^ 2 : ℝ) : ℂ) *
        ((hS.isHermitian.eigenvalues k : ℂ) - z)⁻¹) =
      (c : ℂ) * ∑ k,
        (((((hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ u) k : ℝ) ^ 2 : ℝ) : ℂ) *
          (z * ((hS.isHermitian.eigenvalues k : ℂ) - z)⁻¹) := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcoeff, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  have hnn : 0 ≤ c * ∑ k,
      ((((((hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ u) k : ℝ) ^ 2 : ℝ) : ℂ) *
        (z * ((hS.isHermitian.eigenvalues k : ℂ) - z)⁻¹)).im :=
    mul_nonneg hc (Finset.sum_nonneg fun k _ ↦ by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (sq_nonneg _) (im_mul_inv_real_sub_nonneg (hS.eigenvalues_nonneg k) hz))
  linarith

/-- For a real positive semidefinite matrix `S`, `c ≥ 0`, `u : n → ℝ`, and `0 < z.im`,
`1 + c * uᵀ (S - z I)⁻¹ u ≠ 0`. -/
theorem PosSemidef.one_add_mul_quadForm_resolvent_ne_zero {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    1 + (c : ℂ) * ((fun i ↦ (u i : ℂ)) ⬝ᵥ
      ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (u i : ℂ)))) ≠ 0 :=
  (norm_inv_le_of_im_mul_ge hz (PosSemidef.im_mul_one_add_mul_quadForm_resolvent_ge hS hc u hz)).1

/-- For a real positive semidefinite matrix `S`, `c ≥ 0`, `u : n → ℝ`, and `0 < z.im`,
`‖(1 + c * uᵀ (S - z I)⁻¹ u)⁻¹‖ ≤ ‖z‖ / z.im`. -/
theorem PosSemidef.norm_inv_one_add_mul_quadForm_resolvent_le {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (u : n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖(1 + (c : ℂ) * ((fun i ↦ (u i : ℂ)) ⬝ᵥ
      ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (u i : ℂ)))))⁻¹‖ ≤ ‖z‖ / z.im :=
  (norm_inv_le_of_im_mul_ge hz (PosSemidef.im_mul_one_add_mul_quadForm_resolvent_ge hS hc u hz)).2

/-- For a real positive semidefinite matrix `S`, `y ≥ 0`, and `0 < z.im`,
`1 + y * s_S(z) ≠ 0`, where `s_S` is the resolvent transform of `S.spectralMeasure`. -/
theorem PosSemidef.one_add_mul_resolventTransform_ne_zero [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {y : ℝ} (hy : 0 ≤ y) {z : ℂ} (hz : 0 < z.im) :
    1 + (y : ℂ) * resolventTransform (S.spectralMeasure hS.isHermitian : Measure ℝ) z ≠ 0 :=
  (norm_inv_le_of_im_mul_ge hz (im_mul_one_add_mul_resolventTransform_ge hS hy hz)).1

/-- For a real positive semidefinite matrix `S`, `y ≥ 0`, and `0 < z.im`,
`‖(1 + y * s_S(z))⁻¹‖ ≤ ‖z‖ / z.im`. -/
theorem PosSemidef.norm_inv_one_add_mul_resolventTransform_le [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {y : ℝ} (hy : 0 ≤ y) {z : ℂ} (hz : 0 < z.im) :
    ‖(1 + (y : ℂ) * resolventTransform (S.spectralMeasure hS.isHermitian : Measure ℝ) z)⁻¹‖ ≤
      ‖z‖ / z.im :=
  (norm_inv_le_of_im_mul_ge hz (im_mul_one_add_mul_resolventTransform_ge hS hy hz)).2

/-- Entrywise real part of the complex resolvent `(S.map Complex.ofReal - z • 1)⁻¹`. -/
def realPartResolvent (S : Matrix n n ℝ) (z : ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ((S.map Complex.ofReal - z • 1)⁻¹ i j).re

/-- Unfolding lemma for `PaperLib.Matrix.realPartResolvent`. -/
theorem realPartResolvent_def (S : Matrix n n ℝ) (z : ℂ) :
    realPartResolvent S z = Matrix.of fun i j ↦ ((S.map Complex.ofReal - z • 1)⁻¹ i j).re := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.realPartResolvent`. -/
@[simp]
theorem realPartResolvent_apply (S : Matrix n n ℝ) (z : ℂ) (i j : n) :
    realPartResolvent S z i j = ((S.map Complex.ofReal - z • 1)⁻¹ i j).re := by rfl

/-- Entrywise imaginary part of the complex resolvent `(S.map Complex.ofReal - z • 1)⁻¹`. -/
def imagPartResolvent (S : Matrix n n ℝ) (z : ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ((S.map Complex.ofReal - z • 1)⁻¹ i j).im

/-- Unfolding lemma for `PaperLib.Matrix.imagPartResolvent`. -/
theorem imagPartResolvent_def (S : Matrix n n ℝ) (z : ℂ) :
    imagPartResolvent S z = Matrix.of fun i j ↦ ((S.map Complex.ofReal - z • 1)⁻¹ i j).im := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.imagPartResolvent`. -/
@[simp]
theorem imagPartResolvent_apply (S : Matrix n n ℝ) (z : ℂ) (i j : n) :
    imagPartResolvent S z i j = ((S.map Complex.ofReal - z • 1)⁻¹ i j).im := by rfl

private lemma realPartResolvent_eq_conjStarAlgAut {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    realPartResolvent S z = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
        (diagonal fun k ↦ (((hS.eigenvalues k : ℂ) - z)⁻¹).re) := by
  ext i j
  rw [realPartResolvent_apply, inv_sub_smul_one_real_apply hS hz, Complex.re_sum,
    Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_diagonal, Complex.mul_re]

private lemma imagPartResolvent_eq_conjStarAlgAut {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    imagPartResolvent S z = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
        (diagonal fun k ↦ (((hS.eigenvalues k : ℂ) - z)⁻¹).im) := by
  ext i j
  rw [imagPartResolvent_apply, inv_sub_smul_one_real_apply hS hz, Complex.im_sum,
    Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_diagonal, Complex.mul_im, Complex.mul_re]

private lemma posSemidef_conjStarAlgAut_diagonal {U : unitary (Matrix n n ℝ)} {d : n → ℝ}
    (hd : ∀ k, 0 ≤ d k) : (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d)).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (posSemidef_diagonal_iff.2 hd).mul_mul_conjTranspose_same (U : Matrix n n ℝ)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_conjStarAlgAut_diagonal_le {U : unitary (Matrix n n ℝ)} {d : n → ℝ}
    (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1) :
    ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d)‖ ≤ 1 := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun k ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 k)]; exact hd1 k

private lemma realPart_shifted_diag_eq {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (2 : ℝ)⁻¹ • (1 + z.im • realPartResolvent S z) =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
        (diagonal fun k ↦ (2 : ℝ)⁻¹ * (1 + z.im * (((hS.eigenvalues k : ℂ) - z)⁻¹).re)) := by
  rw [realPartResolvent_eq_conjStarAlgAut hS hz]
  have h1 : (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
      (diagonal fun _ ↦ (1 : ℝ)) := by rw [diagonal_one, map_one]
  rw [h1, ← map_smul, ← map_add, ← map_smul]; congr 1; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply, smul_eq_mul]; split_ifs <;> ring

private lemma imagPart_smul_diag_eq {S : Matrix n n ℝ} (hS : S.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    z.im • imagPartResolvent S z = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
        (diagonal fun k ↦ z.im * (((hS.eigenvalues k : ℂ) - z)⁻¹).im) := by
  rw [imagPartResolvent_eq_conjStarAlgAut hS hz, ← map_smul, ← diagonal_smul]; rfl

private lemma abs_im_mul_re_inv_le_one (lam : ℝ) {z : ℂ} (hz : 0 < z.im) :
    |z.im * (((lam : ℂ) - z)⁻¹).re| ≤ 1 := by
  rw [Complex.inv_re, normSq_real_sub, Complex.sub_re, Complex.ofReal_re]
  have hden : 0 < (lam - z.re) ^ 2 + z.im ^ 2 := by positivity
  rw [← mul_div_assoc, abs_div, abs_of_pos hden, div_le_one hden, abs_mul, abs_of_pos hz]
  nlinarith [sq_nonneg (|lam - z.re| - z.im), sq_abs (lam - z.re)]

private lemma im_mul_im_inv_bounds (lam : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ z.im * (((lam : ℂ) - z)⁻¹).im ∧ z.im * (((lam : ℂ) - z)⁻¹).im ≤ 1 := by
  rw [Complex.inv_im, normSq_real_sub, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  have hden : 0 < (lam - z.re) ^ 2 + z.im ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_le_one hden]; nlinarith [sq_nonneg (lam - z.re)]

/-- For a real symmetric matrix `S` and `0 < z.im`, the shifted real part
`2⁻¹ • (1 + z.im • realPartResolvent S z)` is positive semidefinite. -/
theorem IsHermitian.posSemidef_realPartResolvent_shifted {S : Matrix n n ℝ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ((2 : ℝ)⁻¹ • (1 + z.im • realPartResolvent S z)).PosSemidef := by
  rw [realPart_shifted_diag_eq hS hz.ne']
  exact posSemidef_conjStarAlgAut_diagonal fun k ↦ by
    linarith [(abs_le.1 (abs_im_mul_re_inv_le_one (hS.eigenvalues k) hz)).1]

open scoped Matrix.Norms.L2Operator in
/-- For a real symmetric matrix `S` and `0 < z.im`, the shifted real part
`2⁻¹ • (1 + z.im • realPartResolvent S z)` has `ℓ²` operator norm at most `1`. -/
theorem IsHermitian.l2_opNorm_realPartResolvent_shifted_le {S : Matrix n n ℝ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖(2 : ℝ)⁻¹ • (1 + z.im • realPartResolvent S z)‖ ≤ 1 := by
  rw [realPart_shifted_diag_eq hS hz.ne']
  exact l2_opNorm_conjStarAlgAut_diagonal_le
    (fun k ↦ by linarith [(abs_le.1 (abs_im_mul_re_inv_le_one (hS.eigenvalues k) hz)).1])
    (fun k ↦ by linarith [(abs_le.1 (abs_im_mul_re_inv_le_one (hS.eigenvalues k) hz)).2])

/-- For a real symmetric matrix `S` and `0 < z.im`, `z.im • imagPartResolvent S z` is positive
semidefinite. -/
theorem IsHermitian.posSemidef_imagPartResolvent_smul {S : Matrix n n ℝ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    (z.im • imagPartResolvent S z).PosSemidef := by
  rw [imagPart_smul_diag_eq hS hz.ne']
  exact posSemidef_conjStarAlgAut_diagonal fun k ↦ (im_mul_im_inv_bounds (hS.eigenvalues k) hz).1

open scoped Matrix.Norms.L2Operator in
/-- For a real symmetric matrix `S` and `0 < z.im`, `z.im • imagPartResolvent S z` has `ℓ²`
operator norm at most `1`. -/
theorem IsHermitian.l2_opNorm_imagPartResolvent_smul_le {S : Matrix n n ℝ}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖z.im • imagPartResolvent S z‖ ≤ 1 := by
  rw [imagPart_smul_diag_eq hS hz.ne']
  exact l2_opNorm_conjStarAlgAut_diagonal_le
    (fun k ↦ (im_mul_im_inv_bounds (hS.eigenvalues k) hz).1)
    (fun k ↦ (im_mul_im_inv_bounds (hS.eigenvalues k) hz).2)

/-- Decomposition bound for the centered complex resolvent quadratic form of a real matrix `S` at
`0 < z.im` in terms of `A₁ = 2⁻¹ • (1 + z.im • realPartResolvent S z)`, `1`, and
`A₂ = z.im • imagPartResolvent S z`. -/
theorem norm_quadForm_resolvent_sub_trace_le (S : Matrix n n ℝ)
    (u : n → ℝ) {z : ℂ} (hz : 0 < z.im) :
    let A₁ : Matrix n n ℝ := (2 : ℝ)⁻¹ • (1 + z.im • realPartResolvent S z)
    let A₂ : Matrix n n ℝ := z.im • imagPartResolvent S z
    let F : Matrix n n ℝ → ℝ := fun A ↦ ((u ⬝ᵥ (A *ᵥ u)) - A.trace) / (Fintype.card n : ℝ)
    ‖(((fun i ↦ (u i : ℂ)) ⬝ᵥ
        ((S.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (u i : ℂ)))) -
        (S.map Complex.ofReal - z • 1)⁻¹.trace) / (Fintype.card n : ℂ)‖ ≤
      (2 / z.im) * |F A₁| + (1 / z.im) * |F 1| + (1 / z.im) * |F A₂| := by
  intro A₁ A₂ F
  set R : Matrix n n ℂ := (S.map Complex.ofReal - z • 1)⁻¹
  set w : ℂ := (((fun i ↦ (u i : ℂ)) ⬝ᵥ (R *ᵥ (fun i ↦ (u i : ℂ)))) - R.trace) /
    (Fintype.card n : ℂ)
  have hre_R : realPartResolvent S z = (2 / z.im) • A₁ - (1 / z.im) • (1 : Matrix n n ℝ) := by
    ext i j; simp only [A₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hzim : z.im ≠ 0 := hz.ne'; field_simp; ring
  have him_R : imagPartResolvent S z = (1 / z.im) • A₂ := by
    ext i j; simp only [A₂, Matrix.smul_apply, smul_eq_mul]
    have hzim : z.im ≠ 0 := hz.ne'; field_simp
  have hw_re : w.re = (2 / z.im) * F A₁ - (1 / z.im) * F 1 := by
    have h1 : w.re = F (realPartResolvent S z) := by
      dsimp only [w, F]
      rw [show (Fintype.card n : ℂ) = ((Fintype.card n : ℝ) : ℂ) by simp, Complex.div_ofReal_re,
        Complex.sub_re]
      congr 1; congr 1
      · simp only [dotProduct, Matrix.mulVec, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [realPartResolvent_apply, R]
      · simp only [Matrix.trace, Matrix.diag, Complex.re_sum, realPartResolvent_apply, R]
    rw [h1, hre_R]; dsimp only [F]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Matrix.trace_sub, Matrix.trace_smul]; ring
  have hw_im : w.im = (1 / z.im) * F A₂ := by
    have h1 : w.im = F (imagPartResolvent S z) := by
      dsimp only [w, F]
      rw [show (Fintype.card n : ℂ) = ((Fintype.card n : ℝ) : ℂ) by simp, Complex.div_ofReal_im,
        Complex.sub_im]
      congr 1; congr 1
      · simp only [dotProduct, Matrix.mulVec, Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [imagPartResolvent_apply, R]
      · simp only [Matrix.trace, Matrix.diag, Complex.im_sum, imagPartResolvent_apply, R]
    rw [h1, him_R]; dsimp only [F]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.trace_smul]; ring
  have hre_bound : |w.re| ≤ (2 / z.im) * |F A₁| + (1 / z.im) * |F 1| := by
    rw [hw_re]
    calc |(2 / z.im) * F A₁ - (1 / z.im) * F 1|
        ≤ |(2 / z.im) * F A₁| + |(1 / z.im) * F 1| := abs_sub _ _
      _ = (2 / z.im) * |F A₁| + (1 / z.im) * |F 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hz), abs_of_pos (div_pos one_pos hz)]
  have him_bound : |w.im| ≤ (1 / z.im) * |F A₂| := by
    rw [hw_im, abs_mul, abs_of_pos (div_pos one_pos hz)]
  calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    _ ≤ (2 / z.im) * |F A₁| + (1 / z.im) * |F 1| + (1 / z.im) * |F A₂| := by linarith

end RealResolvent

section LeaveOneOut

/-- The leave-one-out real sample covariance matrix obtained by omitting column `k` from `X`
(while keeping the normalization factor `1 / N`). -/
def leaveOneOutSampleCovariance {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (N : ℝ)) • ∑ j ∈ Finset.univ.erase k,
    Matrix.vecMulVec (fun i ↦ X i j) (fun i ↦ X i j)

/-- Unfolding lemma for `PaperLib.Matrix.leaveOneOutSampleCovariance`. -/
theorem leaveOneOutSampleCovariance_def {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) :
    leaveOneOutSampleCovariance X k =
      (1 / (N : ℝ)) • ∑ j ∈ Finset.univ.erase k,
        Matrix.vecMulVec (fun i ↦ X i j) (fun i ↦ X i j) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.leaveOneOutSampleCovariance`. -/
@[simp]
theorem leaveOneOutSampleCovariance_apply {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ)
    (k : Fin N) (i j : Fin p) :
    leaveOneOutSampleCovariance X k i j =
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, X i l * X j l := by
  rw [leaveOneOutSampleCovariance_def]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every leave-one-out sample covariance matrix is positive semidefinite. -/
theorem posSemidef_leaveOneOutSampleCovariance {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ)
    (k : Fin N) : (leaveOneOutSampleCovariance X k).PosSemidef := by
  rw [leaveOneOutSampleCovariance_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction _ (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star (fun i ↦ X i j)

/-- Every leave-one-out sample covariance matrix is Hermitian (symmetric). -/
theorem isHermitian_leaveOneOutSampleCovariance {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ)
    (k : Fin N) : (leaveOneOutSampleCovariance X k).IsHermitian :=
  (posSemidef_leaveOneOutSampleCovariance X k).isHermitian

/-- Rank-one update decomposition relating `Matrix.sampleCovariance` and
`PaperLib.Matrix.leaveOneOutSampleCovariance`. -/
theorem sampleCovariance_eq_leaveOneOut_add {p N : ℕ} (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) :
    Matrix.sampleCovariance X =
      leaveOneOutSampleCovariance X k +
        (1 / (N : ℝ)) • Matrix.vecMulVec (fun i ↦ X i k) (fun i ↦ X i k) := by
  ext i j
  rw [Matrix.sampleCovariance_apply, Matrix.add_apply, leaveOneOutSampleCovariance_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, smul_eq_mul, Fintype.card_fin,
    ← mul_add, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  simp

/-- Leaving out one column changes the Stieltjes transform of `Matrix.sampleCovariance` by at most
`1 / (p * |z.im|)`. -/
theorem norm_resolventTransform_sampleCovariance_sub_leaveOneOut_le {p N : ℕ}
    [Nonempty (Fin p)] (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform
        ((Matrix.sampleCovariance X).spectralMeasure (Matrix.isHermitian_sampleCovariance X)
          : Measure ℝ) z -
      resolventTransform
        ((leaveOneOutSampleCovariance X k).spectralMeasure
          (isHermitian_leaveOneOutSampleCovariance X k) : Measure ℝ) z‖ ≤
      1 / ((p : ℝ) * |z.im|) := by
  set S : Matrix (Fin p) (Fin p) ℝ := Matrix.sampleCovariance X
  set Sk : Matrix (Fin p) (Fin p) ℝ := leaveOneOutSampleCovariance X k
  have hSℂ : (S.map Complex.ofReal).IsHermitian :=
    isHermitian_map_ofReal (Matrix.isHermitian_sampleCovariance X)
  have hSkℂ : (Sk.map Complex.ofReal).IsHermitian :=
    isHermitian_map_ofReal (isHermitian_leaveOneOutSampleCovariance X k)
  rw [← Matrix.spectralMeasure_map_ofReal S hSℂ, ← Matrix.spectralMeasure_map_ofReal Sk hSkℂ]
  have hbd := hSℂ.norm_resolventTransform_spectralMeasure_sub_le_rank hSkℂ hz
  have hdiff : S.map Complex.ofReal - Sk.map Complex.ofReal =
      Matrix.vecMulVec (fun i ↦ ((1 / (N : ℝ) : ℝ) : ℂ) * (X i k : ℂ)) (fun i ↦ (X i k : ℂ)) := by
    ext i j
    have h := congr_fun (congr_fun (sampleCovariance_eq_leaveOneOut_add X k) i) j
    simp only [S, Sk, Matrix.sub_apply, Matrix.map_apply, Matrix.vecMulVec_apply]
    rw [h]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    push_cast; ring
  have hrank : (S.map Complex.ofReal - Sk.map Complex.ofReal).rank ≤ 1 := by
    rw [hdiff]; exact Matrix.rank_vecMulVec_le _ _
  refine hbd.trans ?_
  rw [Fintype.card_fin]
  have hp : 0 < p := by simpa using Fintype.card_pos_iff.2 ‹Nonempty (Fin p)›
  exact div_le_div_of_nonneg_right (by exact_mod_cast hrank)
    (mul_pos (Nat.cast_pos.2 hp) (abs_pos.2 hz)).le

private lemma trace_vecMulVec_mul {m : Type*} [Fintype m] (u v : m → ℂ) (R : Matrix m m ℂ) :
    (Matrix.vecMulVec u v * R).trace = v ⬝ᵥ (R *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Sherman–Morrison quadratic residual identity for sample covariance matrices.**
For `p ≥ 1`, `N ≥ 1`, and `0 < z.im`, letting `y = p / N`, `s = s_{S_N}(z)`, and
`q_k = x_kᵀ (S_{N, (k)} - z I)⁻¹ x_k`, the Marchenko–Pastur quadratic expression satisfies
`y * z * s^2 + (z + y - 1) * s + 1 =`
`- y⁻¹ * (1 + y * s) * N⁻¹ * ∑ k, ((1 + N⁻¹ * q_k)⁻¹ - (1 + y * s)⁻¹)`. -/
theorem sampleCovariance_quadratic_residual_eq {p N : ℕ} [Nonempty (Fin p)] (hN : 0 < N)
    (X : Matrix (Fin p) (Fin N) ℝ) {z : ℂ} (hz : 0 < z.im) :
    let y : ℂ := ((p : ℝ) / (N : ℝ) : ℝ)
    let s : ℂ := resolventTransform
      ((Matrix.sampleCovariance X).spectralMeasure (Matrix.isHermitian_sampleCovariance X)
        : Measure ℝ) z
    let q : Fin N → ℂ := fun k ↦
      (fun i ↦ (X i k : ℂ)) ⬝ᵥ
        (((leaveOneOutSampleCovariance X k).map Complex.ofReal - z • 1)⁻¹ *ᵥ
          (fun i ↦ (X i k : ℂ)))
    y * z * (s * s) + (z + y - 1) * s + 1 =
      -y⁻¹ * (1 + y * s) *
        (((N : ℂ)⁻¹) * ∑ k : Fin N, ((1 + ((N : ℂ)⁻¹) * q k)⁻¹ - (1 + y * s)⁻¹)) := by
  intro y s q
  set S : Matrix (Fin p) (Fin p) ℂ := (Matrix.sampleCovariance X).map Complex.ofReal
  set R : Matrix (Fin p) (Fin p) ℂ := (S - z • 1)⁻¹
  have hp_pos : 0 < p := by simpa using Fintype.card_pos_iff.2 ‹Nonempty (Fin p)›
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hy_val : y = (p : ℂ) / (N : ℂ) := by simp [y]
  have hS_herm : S.IsHermitian := isHermitian_map_ofReal (Matrix.isHermitian_sampleCovariance X)
  have hs_eq : s = (p : ℂ)⁻¹ * R.trace := by
    simpa [s, S, R, Fintype.card_fin] using
      resolventTransform_spectralMeasure_real (Matrix.isHermitian_sampleCovariance X) hz.ne'
  have hSR : S * R = z • R + 1 := by
    have hmul : (S - z • 1) * R = 1 := Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 (hS_herm.isUnit_sub_smul_one_of_im_ne_zero hz.ne'))
    rw [sub_mul, smul_mul_assoc, one_mul] at hmul; rw [add_comm]; exact sub_eq_iff_eq_add.1 hmul
  have hSR_trace : (S * R).trace = (p : ℂ) * (z * s + 1) := by
    rw [hSR, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hs_eq,
      smul_eq_mul]; field_simp [hp]
  have hS_sum : S = ((N : ℂ)⁻¹) • ∑ k : Fin N,
      Matrix.vecMulVec (fun i ↦ (X i k : ℂ)) (fun i ↦ (X i k : ℂ)) := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.sampleCovariance_apply, Fintype.card_fin,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
    push_cast; simp [one_div]
  have hquad_k (k : Fin N) :
      ((N : ℂ)⁻¹) * ((fun i ↦ (X i k : ℂ)) ⬝ᵥ (R *ᵥ (fun i ↦ (X i k : ℂ)))) =
        1 - (1 + ((N : ℂ)⁻¹) * q k)⁻¹ := by
    set Sk := (leaveOneOutSampleCovariance X k).map Complex.ofReal
    set Rk := (Sk - z • 1)⁻¹; set uk : Fin p → ℂ := fun i ↦ (X i k : ℂ)
    have huk_star : star uk = uk := by ext i; simp [uk]
    have hSk_herm : Sk.IsHermitian :=
      isHermitian_map_ofReal (isHermitian_leaveOneOutSampleCovariance X k)
    have hS_eq_Sk : S = Sk + (((N : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec uk (star uk) := by
      ext i j; have h := congr_fun (congr_fun (sampleCovariance_eq_leaveOneOut_add X k) i) j
      simp only [S, Sk, uk, huk_star, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      rw [h]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        one_div]; push_cast; rfl
    have hR_eq : R = Rk - (((N : ℂ)⁻¹) / (1 + ((N : ℂ)⁻¹) * q k)) •
        Matrix.vecMulVec (Rk *ᵥ uk) (uk ᵥ* Rk) := by
      simpa [R, hS_eq_Sk, Rk, q, uk, huk_star] using
        hSk_herm.inv_add_smul_vecMulVec_sub_smul_one ((N : ℝ)⁻¹) uk hz.ne'
    have hden : 1 + ((N : ℂ)⁻¹) * q k ≠ 0 := by
      simpa [q, Rk, uk, huk_star] using
        hSk_herm.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero ((N : ℝ)⁻¹) uk hz.ne'
    have hmulvec : uk ⬝ᵥ (R *ᵥ uk) =
        q k - (((N : ℂ)⁻¹) / (1 + ((N : ℂ)⁻¹) * q k)) * (q k * q k) := by
      rw [hR_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      have h1 : Matrix.vecMulVec (Rk *ᵥ uk) (uk ᵥ* Rk) *ᵥ uk =
          ((uk ᵥ* Rk) ⬝ᵥ uk) • (Rk *ᵥ uk) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, dotProduct_smul, smul_eq_mul, ← Matrix.dotProduct_mulVec]
    rw [hmulvec]
    have hden' : q k + (N : ℂ) ≠ 0 := fun h0 ↦ hden <| by
      have hq : q k = -(N : ℂ) := by linear_combination h0
      rw [hq, mul_neg, inv_mul_cancel₀ hN', add_neg_cancel]
    rw [show 1 + ((N : ℂ)⁻¹) * q k = (q k + (N : ℂ)) / (N : ℂ) by field_simp [hN']; ring]
    field_simp [hden', hN']; ring
  have hSR_trace2 : (S * R).trace = (N : ℂ) - ∑ k : Fin N, (1 + ((N : ℂ)⁻¹) * q k)⁻¹ := by
    rw [hS_sum, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul, Finset.mul_sum]
    calc ∑ k : Fin N, ((N : ℂ)⁻¹) * (Matrix.vecMulVec (fun i ↦ (X i k : ℂ))
            (fun i ↦ (X i k : ℂ)) * R).trace
        = ∑ k : Fin N, (1 - (1 + ((N : ℂ)⁻¹) * q k)⁻¹) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [trace_vecMulVec_mul, hquad_k k]
      _ = (N : ℂ) - ∑ k : Fin N, (1 + ((N : ℂ)⁻¹) * q k)⁻¹ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  have h1ys : 1 + (p : ℂ) / (N : ℂ) * s ≠ 0 := by
    simpa [s] using PosSemidef.one_add_mul_resolventTransform_ne_zero
      (Matrix.posSemidef_sampleCovariance X) (y := (p : ℝ) / (N : ℝ)) (by positivity) hz
  have hsum_eq : ∑ k : Fin N, ((1 + ((N : ℂ)⁻¹) * q k)⁻¹ - (1 + y * s)⁻¹) =
      (∑ k : Fin N, (1 + ((N : ℂ)⁻¹) * q k)⁻¹) - (N : ℂ) * (1 + y * s)⁻¹ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_val : ∑ k : Fin N, (1 + ((N : ℂ)⁻¹) * q k)⁻¹ = (N : ℂ) - (p : ℂ) * (z * s + 1) := by
    linear_combination hSR_trace.symm.trans hSR_trace2
  have h1ys' : (p : ℂ) * s + (N : ℂ) ≠ 0 := fun h0 ↦ h1ys <| by
    have hps : (p : ℂ) * s = -(N : ℂ) := by linear_combination h0
    rw [div_mul_eq_mul_div, hps, neg_div, div_self hN', add_neg_cancel]
  rw [hsum_eq, hsum_val, hy_val,
    show 1 + (p : ℂ) / (N : ℂ) * s = ((p : ℂ) * s + (N : ℂ)) / (N : ℂ) by field_simp [hN']; ring]
  field_simp [hp, hN', h1ys']; ring

end LeaveOneOut

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open PaperLib
open PaperLib.Matrix

section SampleCovarianceConcentration

private lemma measurable_trace_matrix {p : ℕ} :
    Measurable fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace := by
  simpa [Matrix.trace, Matrix.diag] using
    Finset.measurable_sum (Finset.univ : Finset (Fin p)) fun i _ ↦
      Matrix.measurable_apply (i := i) (j := i)

private lemma measurable_sub_smul_one_inv {α : Type*} [MeasurableSpace α] {p : ℕ}
    {f : α → Matrix (Fin p) (Fin p) ℝ} (hf : Measurable f) (z : ℂ) :
    Measurable fun a ↦ ((f a).map Complex.ofReal - z • 1)⁻¹ := by
  refine TauCeti.measurable_matrix_inv.comp ?_
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply]
  exact (Complex.continuous_ofReal.measurable.comp (hf.eval_matrix (i := i) (j := j))).sub
    measurable_const

private lemma measurable_sampleCovariance_resolvent (p N : ℕ) [Nonempty (Fin p)]
    {z : ℂ} (hz : z.im ≠ 0) :
    Measurable fun cols : Fin N → Fin p → ℝ ↦
      resolventTransform
        ((Matrix.sampleCovariance (Matrix.of fun i k ↦ cols k i)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) : Measure ℝ) z := by
  have heq : (fun cols : Fin N → Fin p → ℝ ↦
      resolventTransform
        ((Matrix.sampleCovariance (Matrix.of fun i k ↦ cols k i)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) : Measure ℝ) z) =
      fun cols ↦ ((p : ℕ) : ℂ)⁻¹ *
        (((Matrix.sampleCovariance (Matrix.of fun i k ↦ cols k i)).map Complex.ofReal -
          z • 1)⁻¹).trace := by
    funext cols
    simpa [Fintype.card_fin] using Matrix.resolventTransform_spectralMeasure_real
      (Matrix.isHermitian_sampleCovariance (Matrix.of fun i k ↦ cols k i)) hz
  rw [heq]
  have hsc : Measurable fun cols : Fin N → Fin p → ℝ ↦
      Matrix.sampleCovariance (Matrix.of fun i k ↦ cols k i) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, smul_eq_mul, star_trivial,
      Matrix.of_apply]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ by fun_prop)
  exact measurable_const.mul (measurable_trace_matrix.comp (measurable_sub_smul_one_inv hsc z))

private lemma norm_sampleCovariance_resolvent_diff_le {p N : ℕ} [Nonempty (Fin p)]
    (k : Fin N) (cols cols' : Fin N → Fin p → ℝ)
    (hcols : ∀ l, l ≠ k → cols l = cols' l) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform
        ((Matrix.sampleCovariance (Matrix.of fun i j ↦ cols j i)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) : Measure ℝ) z -
      resolventTransform
        ((Matrix.sampleCovariance (Matrix.of fun i j ↦ cols' j i)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance _) : Measure ℝ) z‖ ≤
      2 / ((p : ℝ) * |z.im|) := by
  let M : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i j ↦ cols j i
  let M' : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i j ↦ cols' j i
  have hloo : Matrix.leaveOneOutSampleCovariance M k =
      Matrix.leaveOneOutSampleCovariance M' k := by
    ext i j
    simp only [Matrix.leaveOneOutSampleCovariance_apply, M, M', Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hcols l (Finset.ne_of_mem_erase hl)]
  set s := resolventTransform ((Matrix.sampleCovariance M).spectralMeasure
    (Matrix.isHermitian_sampleCovariance M) : Measure ℝ) z
  set s' := resolventTransform ((Matrix.sampleCovariance M').spectralMeasure
    (Matrix.isHermitian_sampleCovariance M') : Measure ℝ) z
  set sk := resolventTransform ((Matrix.leaveOneOutSampleCovariance M k).spectralMeasure
    (Matrix.isHermitian_leaveOneOutSampleCovariance M k) : Measure ℝ) z
  have h1 := Matrix.norm_resolventTransform_sampleCovariance_sub_leaveOneOut_le M k hz
  have h2 : ‖s' - sk‖ ≤ 1 / ((p : ℝ) * |z.im|) := by
    simpa [s', sk, hloo] using
      Matrix.norm_resolventTransform_sampleCovariance_sub_leaveOneOut_le M' k hz
  calc ‖s - s'‖ = ‖(s - sk) - (s' - sk)‖ := by ring_nf
    _ ≤ ‖s - sk‖ + ‖s' - sk‖ := norm_sub_le _ _
    _ ≤ 1 / ((p : ℝ) * |z.im|) + 1 / ((p : ℝ) * |z.im|) := add_le_add h1 h2
    _ = 2 / ((p : ℝ) * |z.im|) := by ring

private lemma norm_sub_mean_sq_eq_re_im {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) (ω : Ω) :
    ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 =
      ((f ω).re - ∫ ω', (f ω').re ∂P) ^ 2 + ((f ω).im - ∫ ω', (f ω').im ∂P) ^ 2 := by
  have hre : (∫ ω', f ω' ∂P).re = ∫ ω', (f ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hf).symm
  have him : (∫ ω', f ω' ∂P).im = ∫ ω', (f ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hf).symm
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    hre, him, sq, sq]

private lemma measureReal_abs_sub_integral_ge_le_of_bounded_differences
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i}
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : iIndepFun X P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ (i : ι) (x x' : ∀ j, α j), (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ∑ i, (c i / 2) ^ 2)) := by
  let ν : ∀ i, Measure (α i) := fun i ↦ P.map (X i)
  have hν (i : ι) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (hX i)).2 inferInstance
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi ν := hindep.map_fun_eq_pi_map hX
  have hXpi : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.2 hX
  have hmean : ∫ ω', f (fun i ↦ X i ω') ∂P = ∫ y, f y ∂Measure.pi ν := by
    rw [← hmap, integral_map hXpi hf.aestronglyMeasurable]
  rw [hmean]
  let m : ℝ := ∫ y, f y ∂Measure.pi ν
  let S : Set (∀ i, α i) := {x | ε ≤ |f x - m|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub_const m))
  have hpre : P.real {ω | ε ≤ |f (fun i ↦ X i ω) - m|} = (Measure.pi ν).real S := by
    rw [← hmap, Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hXpi hS_meas]; rfl
  rw [hpre]
  have hsubg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences ν f hf c hbd
  have hpos := hsubg.measure_ge_le hε
  have hneg := hsubg.neg.measure_ge_le hε
  simp only [Pi.neg_apply] at hneg
  have hincl : S ⊆ {x | ε ≤ f x - m} ∪ {x | ε ≤ -(f x - m)} := by
    intro x hx
    rcases le_or_gt 0 (f x - m) with h | h
    · left; simpa [S, abs_of_nonneg h] using hx
    · right; simpa [S, abs_of_neg h] using hx
  rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc] at hpos hneg
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Almost-sure McDiarmid concentration for sample covariance Stieltjes transforms.**
If `p(N)/N → ρ > 0` and the columns of `X N` are mutually independent and `P`-a.e. measurable,
then for every `z ∈ ℂ` with `z.im ≠ 0`, `s_{S_N}(z) - 𝔼[s_{S_N}(z)] → 0` almost surely as
`N → ∞`. -/
theorem ae_tendsto_resolventTransform_sampleCovariance_sub_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_meas : ∀ N (k : Fin N), AEMeasurable (fun ω (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦
        resolventTransform
          ((Matrix.sampleCovariance (X N ω)).spectralMeasure
            (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ) z -
        ∫ ω', resolventTransform
          ((Matrix.sampleCovariance (X N ω')).spectralMeasure
            (Matrix.isHermitian_sampleCovariance (X N ω')) : Measure ℝ) z ∂P)
      atTop (𝓝 0) := by
  let s (N : ℕ) (ω : Ω) : ℂ := resolventTransform
    ((Matrix.sampleCovariance (X N ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ) z
  let Δ (N : ℕ) (ω : Ω) : ℝ := ‖s N ω - ∫ ω', s N ω' ∂P‖
  have htail (N : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
      P.real {ω | ε ≤ Δ N ω} ≤
        4 * Real.exp (-((p N : ℝ) ^ 2 / (N : ℝ)) * z.im ^ 2 * ε ^ 2 / 4) := by
    let F : (Fin N → Fin (p N) → ℝ) → ℂ := fun cols ↦ resolventTransform
      ((Matrix.sampleCovariance (Matrix.of fun i j ↦ cols j i)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance _) : Measure ℝ) z
    have hF_meas : Measurable F := measurable_sampleCovariance_resolvent (p N) N hz
    have hX_eq (ω : Ω) : F (fun k i ↦ X N ω i k) = s N ω := by
      have hM : (Matrix.of fun i j ↦ X N ω i j) = X N ω := by ext i j; rfl
      simp [F, s, hM]
    have hs_int : Integrable (s N) P := Integrable.of_bound
      ((hF_meas.comp_aemeasurable (aemeasurable_pi_iff.2 (hX_meas N))).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall hX_eq)) (|z.im|⁻¹) (Filter.Eventually.of_forall fun ω ↦ by
        simpa [s] using MeasureTheory.norm_resolventTransform_le
          (μ := ((Matrix.sampleCovariance (X N ω)).spectralMeasure
            (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ)) hz)
    let δ : ℝ := ε / Real.sqrt 2
    have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
    have hincl : {ω | ε ≤ Δ N ω} ⊆
        {ω | δ ≤ |(s N ω).re - ∫ ω', (s N ω').re ∂P|} ∪
        {ω | δ ≤ |(s N ω).im - ∫ ω', (s N ω').im ∂P|} := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; by_contra! hlt
      have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
      have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
        dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      have hle : ε ^ 2 ≤ Δ N ω ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (s N ω - ∫ ω', s N ω' ∂P)]) hω
      linarith [hsq _ hlt.1, hsq _ hlt.2, norm_sub_mean_sq_eq_re_im hs_int ω]
    let c : Fin N → ℝ := fun _ ↦ 2 / ((p N : ℝ) * |z.im|)
    have hc_nn (k : Fin N) : 0 ≤ c k := by dsimp only [c]; positivity
    have hre := measureReal_abs_sub_integral_ge_le_of_bounded_differences
      (hX_meas N) (hX_indep N) (Complex.continuous_re.measurable.comp hF_meas) c hc_nn
      (fun k u v huv ↦ Complex.sub_re _ _ ▸ (Complex.abs_re_le_norm _).trans
        (norm_sampleCovariance_resolvent_diff_le k u v huv hz)) hδ
    have him := measureReal_abs_sub_integral_ge_le_of_bounded_differences
      (hX_meas N) (hX_indep N) (Complex.continuous_im.measurable.comp hF_meas) c hc_nn
      (fun k u v huv ↦ Complex.sub_im _ _ ▸ (Complex.abs_im_le_norm _).trans
        (norm_sampleCovariance_resolvent_diff_le k u v huv hz)) hδ
    simp only [Function.comp_apply, hX_eq] at hre him
    have hp_pos : 0 < p N := by simpa using Fintype.card_pos_iff.2 (‹∀ N, Nonempty (Fin (p N))› N)
    have hexp : -δ ^ 2 / (2 * ∑ k : Fin N, (c k / 2) ^ 2) =
        -((p N : ℝ) ^ 2 / (N : ℝ)) * z.im ^ 2 * ε ^ 2 / 4 := by
      have hp_ne : (p N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      have hz2 : z.im ^ 2 ≠ 0 := pow_ne_zero 2 hz
      have hsum : ∑ k : Fin N, (c k / 2) ^ 2 = (N : ℝ) / ((p N : ℝ) ^ 2 * z.im ^ 2) := by
        simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show 2 / ((p N : ℝ) * |z.im|) / 2 = 1 / ((p N : ℝ) * |z.im|) by ring, div_pow,
          one_pow, mul_pow, sq_abs]; ring
      rw [hsum]; dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [hexp] at hre him
    exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)
  have hbc (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, Δ N ω < (m + 1 : ℝ)⁻¹ := by
    let ε : ℝ := (m + 1 : ℝ)⁻¹; have hε : 0 < ε := by positivity
    let α : ℝ := (ρ / 2) ^ 2 * z.im ^ 2 * ε ^ 2 / 4
    have hα : 0 < α := by have := sq_pos_of_ne_zero hz; positivity
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      ((hlim.eventually (le_mem_nhds (half_lt_self hρ))).and (eventually_gt_atTop 0))
    have hbound (N : ℕ) : P {ω | ε ≤ Δ N ω} ≤
        (if N < N₀ then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (4 * (Real.exp (-α)) ^ N) := by
      by_cases hlt : N < N₀
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt h)]; exact le_add_right prob_le_one
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt), zero_add]
        have ⟨hratio, hNpos⟩ := hN₀ N (le_of_not_gt hlt)
        have hsq : (ρ / 2) ^ 2 * (N : ℝ) ≤ (p N : ℝ) ^ 2 / (N : ℝ) := by
          have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
          calc (ρ / 2) ^ 2 * (N : ℝ) ≤ ((p N : ℝ) / (N : ℝ)) ^ 2 * (N : ℝ) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 2) hN0.le
            _ = (p N : ℝ) ^ 2 / (N : ℝ) := by rw [div_pow]; field_simp [hN0.ne']
        have hexp_le : -((p N : ℝ) ^ 2 / (N : ℝ)) * z.im ^ 2 * ε ^ 2 / 4 ≤ -(N : ℝ) * α := by
          have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ z.im ^ 2 * ε ^ 2 / 4)
          dsimp only [α]; linarith
        have hreal2 : P.real {ω | ε ≤ Δ N ω} ≤ 4 * (Real.exp (-α)) ^ N := by
          refine (htail N hNpos hε.le).trans ?_; rw [← Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
        rw [← ofReal_measureReal (s := {ω | ε ≤ Δ N ω})]; exact ENNReal.ofReal_le_ofReal hreal2
    have hsum_geom : Summable (fun N : ℕ ↦ 4 * (Real.exp (-α)) ^ N) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hα))).mul_left 4
    have hsum_fin : (∑' N : ℕ, if N < N₀ then (1 : ℝ≥0∞) else 0) ≠ ∞ := by
      rw [tsum_eq_sum (s := Finset.range N₀) fun N hN ↦ by simp [Finset.mem_range.not.1 hN]]
      exact (ENNReal.sum_lt_top.2 fun _ _ ↦ by split_ifs <;> simp).ne
    have htsum : (∑' N, P {ω | ε ≤ Δ N ω}) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine ENNReal.add_ne_top.2 ⟨hsum_fin, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with _ hω using
      hω.mono fun _ hN ↦ lt_of_not_ge hN
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt η⁻¹
  have hm_lt : (m + 1 : ℝ)⁻¹ < η := (inv_lt_comm₀ hη (by positivity)).1 (hm.trans (by linarith))
  filter_upwards [hω m] with N hN
  simpa [Δ, s, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN.trans hm_lt

private lemma min_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases ha1 : 1 ≤ a
  · rw [min_eq_left ha1]
    exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  · by_cases hb1 : 1 ≤ b
    · rw [min_eq_left hb1]
      exact (min_le_left 1 (a + b)).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
    · rw [min_eq_right (le_of_not_ge ha1), min_eq_right (le_of_not_ge hb1)]
      exact min_le_right 1 (a + b)

private lemma min_one_mul_le {c a : ℝ} (ha : 0 ≤ a) : min 1 (c * a) ≤ max 1 c * min 1 a := by
  by_cases ha1 : 1 ≤ a
  · rw [min_eq_left ha1, mul_one]; exact (min_le_left 1 (c * a)).trans (le_max_left 1 c)
  · rw [min_eq_right (le_of_not_ge ha1)]
    exact (min_le_right 1 (c * a)).trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) ha)

private lemma min_one_add3_le {c₁ c₂ c₃ a₁ a₂ a₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    min 1 (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) ≤
      max 1 c₁ * min 1 a₁ + max 1 c₂ * min 1 a₂ + max 1 c₃ * min 1 a₃ := by
  have h1 := min_one_add_le (add_nonneg (mul_nonneg hc₁ ha₁) (mul_nonneg hc₂ ha₂))
    (mul_nonneg hc₃ ha₃)
  have h2 := min_one_add_le (mul_nonneg hc₁ ha₁) (mul_nonneg hc₂ ha₂)
  linarith [min_one_mul_le (c := c₁) ha₁, min_one_mul_le (c := c₂) ha₂,
    min_one_mul_le (c := c₃) ha₃]

private lemma measurable_quadForm_centered {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v : Ω → Fin m → ℝ} (hv : Measurable v) (B : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun ω ↦ ((v ω ⬝ᵥ (B *ᵥ v ω)) - B.trace) / (m : ℝ) := by
  have hdot : Measurable fun ω ↦ v ω ⬝ᵥ (B *ᵥ v ω) := by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hv).mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hv))
  exact (hdot.sub measurable_const).div_const _

private lemma integrable_min_one_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) :
    Integrable (fun ω ↦ min 1 |f ω|) P :=
  Integrable.of_bound
    (aemeasurable_const.min (continuous_abs.measurable.comp_aemeasurable hf)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)

private lemma tendsto_integral_min_one_abs_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℝ} (hf : ∀ N, Measurable (f N)) (hlim : TendstoInMeasure P f atTop 0) :
    Tendsto (fun N ↦ ∫ ω, min 1 |f N ω| ∂P) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let η : ℝ := min (ε / 2) 1; have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hreal_lim : Tendsto (fun N ↦ P.real {ω | η ≤ |f N ω|}) atTop (𝓝 0) := by
    simpa [Measure.real, Real.norm_eq_abs, Pi.zero_apply, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp)).comp
        ((MeasureTheory.tendstoInMeasure_iff_norm.1 hlim) η hη)
  filter_upwards [Metric.tendsto_nhds.1 hreal_lim (ε / 2) (by positivity)] with N hN
  have hN_lt : P.real {ω | η ≤ |f N ω|} < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN
  have hset : MeasurableSet {ω | η ≤ |f N ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf N))
  have hle : ∫ ω, min 1 |f N ω| ∂P ≤ η + P.real {ω | η ≤ |f N ω|} := by
    have hpt (ω : Ω) : min 1 |f N ω| ≤ η + {ω' | η ≤ |f N ω'|}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hω : η ≤ |f N ω|
      · have hmem : ω ∈ {ω' | η ≤ |f N ω'|} := hω
        rw [Set.indicator_of_mem hmem]; linarith [min_le_left 1 |f N ω|]
      · have hnmem : ω ∉ {ω' | η ≤ |f N ω'|} := hω
        rw [Set.indicator_of_notMem hnmem, add_zero]
        exact (min_le_right 1 |f N ω|).trans (le_of_not_ge hω)
    calc ∫ ω, min 1 |f N ω| ∂P
        ≤ ∫ ω, (η + {ω' | η ≤ |f N ω'|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
          integral_mono (integrable_min_one_abs (hf N).aemeasurable)
            ((integrable_const η).add ((integrable_const (1 : ℝ)).indicator hset)) hpt
      _ = η + P.real {ω | η ≤ |f N ω|} := by
          rw [integral_add (integrable_const η) ((integrable_const (1 : ℝ)).indicator hset),
            integral_const, probReal_univ, one_smul, integral_indicator_const _ hset, smul_eq_mul,
            mul_one]
  have hnn : 0 ≤ ∫ ω, min 1 |f N ω| ∂P := integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith [min_le_left (ε / 2) 1]

private lemma integrable_norm_mp_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Ω → ℂ} (hs : AEMeasurable s P) {y : ℝ} {z : ℂ} (hz : 0 < z.im)
    (hs_bd : ∀ ω, ‖s ω‖ ≤ z.im⁻¹) :
    Integrable (fun ω ↦ ‖(y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω + 1‖) P := by
  refine Integrable.of_bound (continuous_norm.measurable.comp_aemeasurable
      ((((aemeasurable_const.mul (hs.mul hs)).add (aemeasurable_const.mul hs)).add
        aemeasurable_const))).aestronglyMeasurable
    (|y| * ‖z‖ * z.im⁻¹ ^ 2 + ‖z + (y : ℂ) - 1‖ * z.im⁻¹ + 1)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖(y : ℂ) * z * (s ω * s ω)‖ ≤ |y| * ‖z‖ * z.im⁻¹ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hs_bd ω) (hs_bd ω) (norm_nonneg _) (by positivity)) (by positivity)
  have h2 : ‖(z + (y : ℂ) - 1) * s ω‖ ≤ ‖z + (y : ℂ) - 1‖ * z.im⁻¹ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hs_bd ω) (norm_nonneg _)
  calc ‖(y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω + 1‖
      ≤ ‖(y : ℂ) * z * (s ω * s ω)‖ + ‖(z + (y : ℂ) - 1) * s ω‖ + 1 := by
        have := norm_add_le ((y : ℂ) * z * (s ω * s ω) + (z + (y : ℂ) - 1) * s ω) 1
        have := norm_add_le ((y : ℂ) * z * (s ω * s ω)) ((z + (y : ℂ) - 1) * s ω)
        rw [norm_one] at *; linarith
    _ ≤ |y| * ‖z‖ * z.im⁻¹ ^ 2 + ‖z + (y : ℂ) - 1‖ * z.im⁻¹ + 1 := by linarith

private lemma norm_inv_one_add_sub_le {p N : ℕ} [Nonempty (Fin p)] (hN : 0 < N)
    (X : Matrix (Fin p) (Fin N) ℝ) (k : Fin N) {z : ℂ} (hz : 0 < z.im) :
    let y : ℝ := (p : ℝ) / (N : ℝ)
    let s : ℂ := resolventTransform ((Matrix.sampleCovariance X).spectralMeasure
      (Matrix.isHermitian_sampleCovariance X) : Measure ℝ) z
    let sk : ℂ := resolventTransform ((Matrix.leaveOneOutSampleCovariance X k).spectralMeasure
      (Matrix.isHermitian_leaveOneOutSampleCovariance X k) : Measure ℝ) z
    let q : ℂ := (fun i ↦ (X i k : ℂ)) ⬝ᵥ
      (((Matrix.leaveOneOutSampleCovariance X k).map Complex.ofReal - z • 1)⁻¹ *ᵥ
        (fun i ↦ (X i k : ℂ)))
    ‖(1 + ((N : ℂ)⁻¹) * q)⁻¹ - (1 + (y : ℂ) * s)⁻¹‖ ≤
      max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y) * min 1 ‖q / (p : ℂ) - sk‖ +
        ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ) := by
  intro y s sk q
  set A := 1 + ((N : ℂ)⁻¹) * q; set B := 1 + (y : ℂ) * s
  have hp_pos : 0 < p := by simpa using Fintype.card_pos_iff.2 ‹Nonempty (Fin p)›
  have hy_pos : 0 < y := div_pos (Nat.cast_pos.2 hp_pos) (Nat.cast_pos.2 hN)
  have hSk := Matrix.posSemidef_leaveOneOutSampleCovariance X k
  have hA_ne : A ≠ 0 := by
    simpa [A, q] using PosSemidef.one_add_mul_quadForm_resolvent_ne_zero hSk
      (c := (N : ℝ)⁻¹) (by positivity) (fun i ↦ X i k) hz
  have hA_inv : ‖A⁻¹‖ ≤ ‖z‖ / z.im := by
    simpa [A, q] using PosSemidef.norm_inv_one_add_mul_quadForm_resolvent_le hSk
      (c := (N : ℝ)⁻¹) (by positivity) (fun i ↦ X i k) hz
  have hB_ne : B ≠ 0 :=
    PosSemidef.one_add_mul_resolventTransform_ne_zero
      (Matrix.posSemidef_sampleCovariance X) hy_pos.le hz
  have hB_inv : ‖B⁻¹‖ ≤ ‖z‖ / z.im :=
    PosSemidef.norm_inv_one_add_mul_resolventTransform_le
      (Matrix.posSemidef_sampleCovariance X) hy_pos.le hz
  by_cases h1 : 1 ≤ ‖q / (p : ℂ) - sk‖
  · rw [min_eq_left h1, mul_one]
    have htriv : ‖A⁻¹ - B⁻¹‖ ≤ 2 * (‖z‖ / z.im) := (norm_sub_le _ _).trans (by linarith)
    have hM₁ : 2 * (‖z‖ / z.im) ≤ max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y) := le_max_left _ _
    have hM₂ : 0 ≤ ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ) := by positivity
    linarith
  · rw [min_eq_right (le_of_not_ge h1)]
    have hdiff : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by field_simp [hA_ne, hB_ne]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hBA : B - A = (y : ℂ) * (s - q / (p : ℂ)) := by
      dsimp only [A, B, y]; push_cast; field_simp [hp_ne, hN_ne]; ring
    have hs_diff : ‖s - sk‖ ≤ 1 / ((p : ℝ) * z.im) := by
      simpa [s, sk, abs_of_pos hz] using
        Matrix.norm_resolventTransform_sampleCovariance_sub_leaveOneOut_le X k hz.ne'
    have hnorm_BA : ‖B - A‖ ≤ y * ‖q / (p : ℂ) - sk‖ + 1 / ((N : ℝ) * z.im) := by
      rw [hBA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
      have htri : ‖s - q / (p : ℂ)‖ ≤ ‖q / (p : ℂ) - sk‖ + ‖s - sk‖ := by
        rw [show s - q / (p : ℂ) = (s - sk) - (q / (p : ℂ) - sk) by ring]
        linarith [norm_sub_le (s - sk) (q / (p : ℂ) - sk)]
      have hprod : y * (1 / ((p : ℝ) * z.im)) = 1 / ((N : ℝ) * z.im) := by
        dsimp only [y]; have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'; field_simp [hp']
      have hle := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hs_diff _)) hy_pos.le
      rwa [mul_add, hprod] at hle
    have hmul_inv : ‖A⁻¹‖ * ‖B⁻¹‖ ≤ (‖z‖ / z.im) ^ 2 := by
      rw [sq]; exact mul_le_mul hA_inv hB_inv (norm_nonneg _) (by positivity)
    calc ‖A⁻¹ - B⁻¹‖ = (‖A⁻¹‖ * ‖B⁻¹‖) * ‖B - A‖ := by rw [hdiff, norm_mul, norm_mul]; ring
      _ ≤ (‖z‖ / z.im) ^ 2 * (y * ‖q / (p : ℂ) - sk‖ + 1 / ((N : ℝ) * z.im)) :=
          mul_le_mul hmul_inv hnorm_BA (norm_nonneg _) (by positivity)
      _ = ((‖z‖ / z.im) ^ 2 * y) * ‖q / (p : ℂ) - sk‖ + ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ) := by
          ring
      _ ≤ max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y) * ‖q / (p : ℂ) - sk‖ +
            ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ) := by gcongr; exact le_max_right _ _

/-- **Convergence of expected sample covariance Stieltjes transforms to the Marchenko–Pastur law.**
Under `p(N)/N → ρ > 0`, i.i.d. columns distributed as `x N`, and quadratic-form weak concentration
for deterministic real positive semidefinite contractions, the expected Stieltjes transform of
`Matrix.sampleCovariance (X N)` converges to the Marchenko–Pastur Stieltjes transform at every
`z ∈ ℂ` with `0 < z.im`. -/
theorem tendsto_integral_resolventTransform_sampleCovariance_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ} (hx_meas : ∀ N, Measurable (x N))
    (hA : open scoped Matrix.Norms.L2Operator in
      ∀ A : ∀ N, Matrix (Fin (p N)) (Fin (p N)) ℝ,
        (∀ N, (A N).PosSemidef) →
        (∀ N, ‖A N‖ ≤ 1) →
        TendstoInMeasure P
          (fun N ω ↦ ((x N ω ⬝ᵥ (A N *ᵥ x N ω)) - (A N).trace) / (p N : ℝ)) atTop 0)
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun N ↦ ∫ ω, resolventTransform
        ((Matrix.sampleCovariance (X N ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ) z ∂P)
      atTop
      (𝓝 (resolventTransform (TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩) z)) := by
  let Φ (N : ℕ) (A : Matrix (Fin (p N)) (Fin (p N)) ℝ) (u : Fin (p N) → ℝ) : ℝ :=
    ((u ⬝ᵥ (A *ᵥ u)) - A.trace) / (p N : ℝ)
  let Sset (N : ℕ) : Set ℝ :=
    {r : ℝ | ∃ A : Matrix (Fin (p N)) (Fin (p N)) ℝ,
      A.PosSemidef ∧ (open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) ∧
      r = ∫ ω, min 1 |Φ N A (x N ω)| ∂P}
  let δ (N : ℕ) : ℝ := sSup (Sset N)
  have hSset_ne (N : ℕ) : (Sset N).Nonempty :=
    ⟨∫ ω, min 1 |Φ N 0 (x N ω)| ∂P, 0, Matrix.PosSemidef.zero,
      by open scoped Matrix.Norms.L2Operator in simp, rfl⟩
  have hSset_bdd (N : ℕ) : BddAbove (Sset N) := by
    refine ⟨1, ?_⟩; rintro r ⟨A, _, _, rfl⟩
    have hint := integrable_min_one_abs (P := P)
      (measurable_quadForm_centered (hx_meas N) A).aemeasurable
    exact (integral_mono hint (integrable_const 1) fun _ ↦ min_le_left _ _).trans (by simp)
  have hδ_le (N : ℕ) (A : Matrix (Fin (p N)) (Fin (p N)) ℝ) (hApsd : A.PosSemidef)
      (hAnorm : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) :
      ∫ ω, min 1 |Φ N A (x N ω)| ∂P ≤ δ N := le_csSup (hSset_bdd N) ⟨A, hApsd, hAnorm, rfl⟩
  have hδ_nonneg (N : ℕ) : 0 ≤ δ N :=
    le_trans (integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _))
      (hδ_le N 0 Matrix.PosSemidef.zero (by open scoped Matrix.Norms.L2Operator in simp))
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hex (N : ℕ) : ∃ A : Matrix (Fin (p N)) (Fin (p N)) ℝ,
        A.PosSemidef ∧ (open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ 1) ∧
        δ N - (N + 1 : ℝ)⁻¹ < ∫ ω, min 1 |Φ N A (x N ω)| ∂P := by
      obtain ⟨r, ⟨A, hpsd, hnorm, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hSset_ne N)
        (sub_lt_self (δ N) (inv_pos.2 (Nat.cast_add_one_pos N)))
      exact ⟨A, hpsd, hnorm, hr⟩
    choose A hApsd hAnorm hAgt using hex
    have hI_lim := tendsto_integral_min_one_abs_of_tendstoInMeasure
      (fun N ↦ measurable_quadForm_centered (hx_meas N) (A N)) (hA A hApsd hAnorm)
    have hinv_lim : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero hδ_nonneg (fun N ↦ le_of_lt (sub_lt_iff_lt_add.1 (hAgt N))) ?_
    simpa using hI_lim.add hinv_lim
  let Cz : ℝ := max 1 (2 / z.im) + 2 * max 1 (1 / z.im)
  let s (N : ℕ) (ω : Ω) : ℂ := resolventTransform
    ((Matrix.sampleCovariance (X N ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ) z
  let q (N : ℕ) (k : Fin N) (ω : Ω) : ℂ := (fun i ↦ (X N ω i k : ℂ)) ⬝ᵥ
    (((Matrix.leaveOneOutSampleCovariance (X N ω) k).map Complex.ofReal - z • 1)⁻¹ *ᵥ
      (fun i ↦ (X N ω i k : ℂ)))
  let sk (N : ℕ) (k : Fin N) (ω : Ω) : ℂ := resolventTransform
    ((Matrix.leaveOneOutSampleCovariance (X N ω) k).spectralMeasure
      (Matrix.isHermitian_leaveOneOutSampleCovariance (X N ω) k) : Measure ℝ) z
  have hX_meas (N : ℕ) (k : Fin N) : AEMeasurable (fun ω (i : Fin (p N)) ↦ X N ω i k) P :=
    (hX_ident N k).aemeasurable_fst
  let hfun (N : ℕ) : (Fin (p N) → ℝ) × Matrix (Fin (p N)) (Fin (p N)) ℝ → ℝ := fun uS ↦
    min 1 ‖(((fun i ↦ (uS.1 i : ℂ)) ⬝ᵥ
        ((uS.2.map Complex.ofReal - z • 1)⁻¹ *ᵥ (fun i ↦ (uS.1 i : ℂ)))) -
        (uS.2.map Complex.ofReal - z • 1)⁻¹.trace) / (p N : ℂ)‖
  have hh_meas (N : ℕ) : Measurable (hfun N) := by
    have hR := measurable_sub_smul_one_inv (p := p N) (measurable_snd (α := Fin (p N) → ℝ)) z
    have hquad : Measurable (fun uS : (Fin (p N) → ℝ) × Matrix (Fin (p N)) (Fin (p N)) ℝ ↦
        (fun i ↦ (uS.1 i : ℂ)) ⬝ᵥ ((uS.2.map Complex.ofReal - z • 1)⁻¹ *ᵥ
          (fun i ↦ (uS.1 i : ℂ)))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum _ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_fst)).mul
          (Finset.measurable_sum _ fun j _ ↦ (hR.eval_matrix (i := i) (j := j)).mul
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply j).comp measurable_fst)))
    exact measurable_const.min
      (continuous_norm.measurable.comp ((hquad.sub (measurable_trace_matrix.comp hR)).div_const _))
  let gLoo (N : ℕ) (k : Fin N) :
      (↑(Finset.univ.erase k) → Fin (p N) → ℝ) → Matrix (Fin (p N)) (Fin (p N)) ℝ :=
    fun cols ↦ (1 / (N : ℝ)) • ∑ j : ↑(Finset.univ.erase k), Matrix.vecMulVec (cols j) (cols j)
  have hgLoo_meas (N : ℕ) (k : Fin N) : Measurable (gLoo N k) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [gLoo, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ by fun_prop)
  have hZ_eq_gLoo (N : ℕ) (k : Fin N) :
      (fun ω ↦ Matrix.leaveOneOutSampleCovariance (X N ω) k) =
        fun ω ↦ gLoo N k (fun l : ↑(Finset.univ.erase k) ↦ fun i ↦ X N ω i l.1) := by
    funext ω; ext i j
    simp only [gLoo, Matrix.leaveOneOutSampleCovariance_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort (Finset.univ.erase k) (fun l ↦ X N ω i l * X N ω j l)]
  have hZ_aemeas (N : ℕ) (k : Fin N) :
      AEMeasurable (fun ω ↦ Matrix.leaveOneOutSampleCovariance (X N ω) k) P := by
    rw [hZ_eq_gLoo N k]
    exact (hgLoo_meas N k).comp_aemeasurable (aemeasurable_pi_iff.2 fun l ↦ hX_meas N l.1)
  have hh_eq (N : ℕ) (k : Fin N) (ω : Ω) :
      min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ =
        hfun N (fun i ↦ X N ω i k, Matrix.leaveOneOutSampleCovariance (X N ω) k) := by
    have hsk : sk N k ω = ((p N : ℕ) : ℂ)⁻¹ *
        ((Matrix.leaveOneOutSampleCovariance (X N ω) k).map Complex.ofReal - z • 1)⁻¹.trace := by
      simpa [sk, Fintype.card_fin] using Matrix.resolventTransform_spectralMeasure_real
        (Matrix.isHermitian_leaveOneOutSampleCovariance (X N ω) k) hz.ne'
    simp only [hfun, q, hsk]; congr 2; ring
  have hquad_int_le (N : ℕ) (k : Fin N) :
      ∫ ω, min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ ∂P ≤ Cz * δ N := by
    let Y : Ω → (Fin (p N) → ℝ) := fun ω i ↦ X N ω i k
    let Z : Ω → Matrix (Fin (p N)) (Fin (p N)) ℝ := fun ω ↦
      Matrix.leaveOneOutSampleCovariance (X N ω) k
    have hindep_YZ : IndepFun Y Z P := by
      have hind := (hX_indep N).indepFun_finset₀ ({k} : Finset (Fin N)) (Finset.univ.erase k)
        (by simp) (hX_meas N)
      simpa only [Function.comp_def, Y, Z, hZ_eq_gLoo N k] using
        hind.comp (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) (hgLoo_meas N k)
    have hY_meas : AEMeasurable Y P := hX_meas N k
    have hZ_meas : AEMeasurable Z P := hZ_aemeas N k
    have hmap_prod : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hY_meas hZ_meas).1 hindep_YZ
    have hPY : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas).2 inferInstance
    have hPZ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas).2 inferInstance
    have hh_int : Integrable (hfun N) ((P.map Y).prod (P.map Z)) :=
      Integrable.of_bound (hh_meas N).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
        exact min_le_left _ _)
    have houter_meas : Measurable fun S : Matrix (Fin (p N)) (Fin (p N)) ℝ ↦
        ∫ ω, hfun N (x N ω, S) ∂P := by
      have hcomp : StronglyMeasurable (Function.uncurry fun ω S ↦ hfun N (x N ω, S)) :=
        ((hh_meas N).comp ((hx_meas N).prodMap measurable_id)).stronglyMeasurable
      exact hcomp.integral_prod_left.measurable
    have hfubini : ∫ ω, min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ ∂P =
        ∫ ω', (∫ ω, hfun N (x N ω, Z ω') ∂P) ∂P := by
      have hinner (S : Matrix (Fin (p N)) (Fin (p N)) ℝ) :
          ∫ u, hfun N (u, S) ∂(P.map Y) = ∫ ω, hfun N (x N ω, S) ∂P := by
        rw [(hX_ident N k).map_eq]
        exact integral_map (hx_meas N).aemeasurable
          ((hh_meas N).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      calc ∫ ω, min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ ∂P
          = ∫ ω, hfun N (Y ω, Z ω) ∂P := by congr 1; funext ω; exact hh_eq N k ω
        _ = ∫ uS, hfun N uS ∂((P.map Y).prod (P.map Z)) := by
            rw [← hmap_prod, integral_map (hY_meas.prodMk hZ_meas) (hh_meas N).aestronglyMeasurable]
        _ = ∫ S, (∫ ω, hfun N (x N ω, S) ∂P) ∂(P.map Z) := by
            rw [integral_prod_symm _ hh_int]; simp_rw [hinner]
        _ = ∫ ω', (∫ ω, hfun N (x N ω, Z ω') ∂P) ∂P :=
            integral_map hZ_meas houter_meas.aestronglyMeasurable
    rw [hfubini]
    have hinner_le (ω' : Ω) : ∫ ω, hfun N (x N ω, Z ω') ∂P ≤ Cz * δ N := by
      set S0 := Z ω'
      have hS0 : S0.IsHermitian := Matrix.isHermitian_leaveOneOutSampleCovariance (X N ω') k
      let A₁ := (2 : ℝ)⁻¹ • (1 + z.im • Matrix.realPartResolvent S0 z)
      let A₂ := z.im • Matrix.imagPartResolvent S0 z
      have hpt (ω : Ω) : hfun N (x N ω, S0) ≤
          max 1 (2 / z.im) * min 1 |Φ N A₁ (x N ω)| + max 1 (1 / z.im) * min 1 |Φ N 1 (x N ω)| +
          max 1 (1 / z.im) * min 1 |Φ N A₂ (x N ω)| := by
        have hbd := Matrix.norm_quadForm_resolvent_sub_trace_le S0 (x N ω) hz
        simp only [Fintype.card_fin] at hbd
        exact (min_le_min_left 1 hbd).trans (min_one_add3_le (by positivity) (by positivity)
          (by positivity) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
      have hint_Φ (B : Matrix (Fin (p N)) (Fin (p N)) ℝ) :=
        integrable_min_one_abs (P := P) (measurable_quadForm_centered (hx_meas N) B).aemeasurable
      have hint_h : Integrable (fun ω ↦ hfun N (x N ω, S0)) P := Integrable.of_bound
        ((hh_meas N).comp ((hx_meas N).prodMk measurable_const)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
          exact min_le_left _ _)
      have h1 := (hint_Φ A₁).const_mul (max 1 (2 / z.im))
      have h2 := (hint_Φ 1).const_mul (max 1 (1 / z.im))
      have h3 := (hint_Φ A₂).const_mul (max 1 (1 / z.im))
      have h12 : Integrable (fun ω ↦ max 1 (2 / z.im) * min 1 |Φ N A₁ (x N ω)| +
          max 1 (1 / z.im) * min 1 |Φ N 1 (x N ω)|) P := h1.add h2
      calc ∫ ω, hfun N (x N ω, S0) ∂P
          ≤ ∫ ω, ((max 1 (2 / z.im) * min 1 |Φ N A₁ (x N ω)| +
              max 1 (1 / z.im) * min 1 |Φ N 1 (x N ω)|) +
              max 1 (1 / z.im) * min 1 |Φ N A₂ (x N ω)|) ∂P :=
            integral_mono hint_h (h12.add h3) hpt
        _ = max 1 (2 / z.im) * (∫ ω, min 1 |Φ N A₁ (x N ω)| ∂P) +
            max 1 (1 / z.im) * (∫ ω, min 1 |Φ N 1 (x N ω)| ∂P) +
            max 1 (1 / z.im) * (∫ ω, min 1 |Φ N A₂ (x N ω)| ∂P) := by
            rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
              integral_const_mul]
        _ ≤ Cz * δ N := by
            have hM2 : 0 ≤ max 1 (2 / z.im) := le_trans zero_le_one (le_max_left _ _)
            have hM1 : 0 ≤ max 1 (1 / z.im) := le_trans zero_le_one (le_max_left _ _)
            have l1 := mul_le_mul_of_nonneg_left (hδ_le N A₁
              (IsHermitian.posSemidef_realPartResolvent_shifted hS0 hz)
              (IsHermitian.l2_opNorm_realPartResolvent_shifted_le hS0 hz)) hM2
            have l2 := mul_le_mul_of_nonneg_left
              (hδ_le N 1 Matrix.PosSemidef.one Matrix.l2_opNorm_one_le) hM1
            have l3 := mul_le_mul_of_nonneg_left (hδ_le N A₂
              (IsHermitian.posSemidef_imagPartResolvent_smul hS0 hz)
              (IsHermitian.l2_opNorm_imagPartResolvent_smul_le hS0 hz)) hM1
            dsimp only [Cz]; linarith
    have hint_outer : Integrable (fun ω' ↦ ∫ ω, hfun N (x N ω, Z ω') ∂P) P :=
      Integrable.of_bound (houter_meas.comp_aemeasurable hZ_meas).aestronglyMeasurable (Cz * δ N)
        (Filter.Eventually.of_forall fun ω' ↦ by
          have hnn : 0 ≤ ∫ ω, hfun N (x N ω, Z ω') ∂P :=
            integral_nonneg fun _ ↦ le_min zero_le_one (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hinner_le ω')
    exact (integral_mono hint_outer (integrable_const _) hinner_le).trans (by simp)
  let y (N : ℕ) : ℝ := (p N : ℝ) / (N : ℝ)
  let Q (N : ℕ) (ω : Ω) : ℂ :=
    (y N : ℂ) * z * (s N ω * s N ω) + (z + (y N : ℂ) - 1) * s N ω + 1
  have hs_meas (N : ℕ) : AEMeasurable (s N) P := by
    refine ((measurable_sampleCovariance_resolvent (p N) N hz.ne').comp_aemeasurable
      (aemeasurable_pi_iff.2 (hX_meas N))).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hM : (Matrix.of fun i j ↦ X N ω i j) = X N ω := by ext i j; rfl
    simp [s, hM]
  have hs_norm (N : ℕ) (ω : Ω) : ‖s N ω‖ ≤ z.im⁻¹ := by
    simpa [s, abs_of_pos hz] using MeasureTheory.norm_resolventTransform_le
      (μ := ((Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)) : Measure ℝ)) hz.ne'
  have hQ_int_bound (N : ℕ) (hN : 0 < N) :
      ∫ ω, ‖Q N ω‖ ∂P ≤ (y N)⁻¹ * (1 + y N / z.im) *
          (max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y N) * (Cz * δ N) +
            ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ)) := by
    have hp_pos : 0 < p N := by simpa using Fintype.card_pos_iff.2 (‹∀ N, Nonempty (Fin (p N))› N)
    have hy_pos : 0 < y N := div_pos (Nat.cast_pos.2 hp_pos) (Nat.cast_pos.2 hN)
    let M₁ : ℝ := max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y N)
    let M₂ : ℝ := (‖z‖ / z.im) ^ 2 / z.im
    have hpt (ω : Ω) : ‖Q N ω‖ ≤ (y N)⁻¹ * (1 + y N / z.im) *
        ((N : ℝ)⁻¹ * ∑ k : Fin N, (M₁ * min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ +
          M₂ / (N : ℝ))) := by
      have hres := Matrix.sampleCovariance_quadratic_residual_eq hN (X N ω) hz
      change Q N ω = -((y N : ℂ))⁻¹ * (1 + (y N : ℂ) * s N ω) *
        (((N : ℂ)⁻¹) * ∑ k : Fin N,
          ((1 + ((N : ℂ)⁻¹) * q N k ω)⁻¹ - (1 + (y N : ℂ) * s N ω)⁻¹)) at hres
      rw [hres, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hy_pos, norm_mul, norm_inv, Complex.norm_natCast]
      have h1ys : ‖1 + (y N : ℂ) * s N ω‖ ≤ 1 + y N / z.im := by
        calc ‖1 + (y N : ℂ) * s N ω‖ ≤ ‖(1 : ℂ)‖ + ‖(y N : ℂ) * s N ω‖ := norm_add_le _ _
          _ = 1 + y N * ‖s N ω‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
          _ ≤ 1 + y N / z.im := by
              rw [div_eq_mul_inv]; linarith [mul_le_mul_of_nonneg_left (hs_norm N ω) hy_pos.le]
      have hsum_le : ‖∑ k : Fin N, ((1 + ((N : ℂ)⁻¹) * q N k ω)⁻¹ - (1 + (y N : ℂ) * s N ω)⁻¹)‖ ≤
          ∑ k : Fin N, (M₁ * min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ + M₂ / (N : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          norm_inv_one_add_sub_le hN (X N ω) k hz)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1ys (by positivity))
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity) (by positivity)
    have hmin_int (k : Fin N) : Integrable (fun ω ↦ min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖) P := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
        exact min_le_left _ _)
      exact ((hh_meas N).comp_aemeasurable
        ((hX_meas N k).prodMk (hZ_aemeas N k))).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun ω ↦ (hh_eq N k ω).symm)
    have hterm_int (k : Fin N) : Integrable
        (fun ω ↦ M₁ * min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ + M₂ / (N : ℝ)) P :=
      ((hmin_int k).const_mul M₁).add (integrable_const (M₂ / (N : ℝ)))
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin N,
        (M₁ * min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ + M₂ / (N : ℝ))) P :=
      Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) fun k t hk ih ↦ by
        simp_rw [Finset.sum_insert hk]; exact (hterm_int k).add ih
    have hQ_int := integrable_norm_mp_quadratic (y := y N) (hs_meas N) hz (hs_norm N)
    calc ∫ ω, ‖Q N ω‖ ∂P
        ≤ ∫ ω, (y N)⁻¹ * (1 + y N / z.im) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N,
              (M₁ * min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ + M₂ / (N : ℝ))) ∂P :=
          integral_mono hQ_int ((hsum_int.const_mul _).const_mul _) hpt
      _ = (y N)⁻¹ * (1 + y N / z.im) * ((N : ℝ)⁻¹ * ∑ k : Fin N,
            (M₁ * (∫ ω, min 1 ‖q N k ω / (p N : ℂ) - sk N k ω‖ ∂P) + M₂ / (N : ℝ))) := by
          rw [integral_const_mul, integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun k _ ↦ hterm_int k]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_add ((hmin_int k).const_mul M₁) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (y N)⁻¹ * (1 + y N / z.im) *
            ((N : ℝ)⁻¹ * ∑ _k : Fin N, (M₁ * (Cz * δ N) + M₂ / (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)) (by positivity)
          have hM₁ : 0 ≤ M₁ := le_trans (by positivity) (le_max_left _ _)
          linarith [mul_le_mul_of_nonneg_left (hquad_int_le N k) hM₁]
      _ = (y N)⁻¹ * (1 + y N / z.im) * (M₁ * (Cz * δ N) + M₂ / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'; field_simp [hN_ne]
  have hQ_lim : Tendsto (fun N ↦ ∫ ω, ‖Q N ω‖ ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ (y N)⁻¹ * (1 + y N / z.im)) atTop (𝓝 (ρ⁻¹ * (1 + ρ / z.im))) :=
      (hlim.inv₀ hρ.ne').mul (tendsto_const_nhds.add (hlim.div_const z.im))
    have h2 : Tendsto (fun N ↦ max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * y N)) atTop
        (𝓝 (max (2 * (‖z‖ / z.im)) ((‖z‖ / z.im) ^ 2 * ρ))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.mul hlim)
    have h3 : Tendsto (fun N ↦ Cz * δ N) atTop (𝓝 0) := by simpa using hδ_tendsto.const_mul Cz
    have h4 : Tendsto (fun N : ℕ ↦ ((‖z‖ / z.im) ^ 2 / z.im) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (eventually_gt_atTop 0 |>.mono hQ_int_bound) (by simpa using h1.mul ((h2.mul h3).add h4))
  let yρ : ℝ≥0 := ⟨ρ, hρ.le⟩
  let sMP : ℂ := resolventTransform (TauCeti.Probability.marchenkoPastur yρ) z
  let D : ℝ := ‖z‖ * -((z * sMP)⁻¹).im
  have hD_pos : 0 < D := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hz
    have him_pos : 0 < (z * sMP).im :=
      TauCeti.Probability.im_mul_resolventTransform_marchenkoPastur_pos hz
    have hns_pos : 0 < Complex.normSq (z * sMP) := Complex.normSq_pos.2 fun h0 ↦ by
      rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos
    dsimp only [D]; rw [show -((z * sMP)⁻¹).im = (z * sMP).im / Complex.normSq (z * sMP) by
      rw [Complex.inv_im]; ring]
    exact mul_pos hz_pos (div_pos him_pos hns_pos)
  let Cdiff : ℝ := ‖z‖ * z.im⁻¹ ^ 2 + z.im⁻¹
  have hdist_le (N : ℕ) :
      ‖(∫ ω, s N ω ∂P) - sMP‖ ≤ (∫ ω, ‖Q N ω‖ ∂P + |ρ - y N| * Cdiff) / D := by
    have hs_int : Integrable (s N) P := Integrable.of_bound (hs_meas N).aestronglyMeasurable
      z.im⁻¹ (Filter.Eventually.of_forall (hs_norm N))
    have hsub_eq : (∫ ω, s N ω ∂P) - sMP = ∫ ω, (s N ω - sMP) ∂P := by
      rw [integral_sub hs_int (integrable_const sMP), integral_const, probReal_univ, one_smul]
    have hstab (ω : Ω) : ‖s N ω - sMP‖ ≤ (‖Q N ω‖ + |ρ - y N| * Cdiff) / D := by
      have him_nn : 0 ≤ (s N ω).im :=
        (MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
      refine (TauCeti.Probability.norm_sub_resolventTransform_marchenkoPastur_le
        (y := yρ) hz him_nn).trans (div_le_div_of_nonneg_right ?_ hD_pos.le)
      have hdiff_eq : ((yρ : ℂ) * z * (s N ω * s N ω) + (z + (yρ : ℂ) - 1) * s N ω + 1) =
          Q N ω + ((ρ - y N : ℝ) : ℂ) * (z * (s N ω * s N ω) + s N ω) := by
        have hyρ : ((yρ : ℝ) : ℂ) = (ρ : ℂ) := rfl
        dsimp only [Q]; rw [hyρ, Complex.ofReal_sub]; ring
      rw [hdiff_eq]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖z * (s N ω * s N ω) + s N ω‖ ≤ ‖z‖ * (‖s N ω‖ * ‖s N ω‖) + ‖s N ω‖ := by
            simpa [norm_mul] using norm_add_le (z * (s N ω * s N ω)) (s N ω)
        _ ≤ Cdiff := by
            dsimp only [Cdiff]; rw [sq]
            have hsq := mul_le_mul (hs_norm N ω) (hs_norm N ω) (norm_nonneg _) (by positivity)
            linarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg z), hs_norm N ω]
    have hQ_int := integrable_norm_mp_quadratic (y := y N) (hs_meas N) hz (hs_norm N)
    calc ‖(∫ ω, s N ω ∂P) - sMP‖ = ‖∫ ω, (s N ω - sMP) ∂P‖ := by rw [hsub_eq]
      _ ≤ ∫ ω, ‖s N ω - sMP‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (‖Q N ω‖ + |ρ - y N| * Cdiff) / D ∂P := integral_mono
          (hs_int.sub (integrable_const sMP)).norm ((hQ_int.add (integrable_const _)).div_const D)
          hstab
      _ = (∫ ω, ‖Q N ω‖ ∂P + |ρ - y N| * Cdiff) / D := by
          rw [integral_div, integral_add hQ_int (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdist_le ?_
  have hdiff_lim : Tendsto (fun N ↦ |ρ - y N| * Cdiff) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := ρ)).sub hlim).abs).mul_const Cdiff
  simpa using (hQ_lim.add hdiff_lim).div_const D

end SampleCovarianceConcentration

end PaperLib.ProbabilityTheory

end
