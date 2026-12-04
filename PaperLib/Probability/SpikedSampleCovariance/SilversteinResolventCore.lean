module

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur

import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.Analysis.Matrix.Trace.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Core Deterministic Resolvent Estimates for the Silverstein Equation

This module develops the deterministic linear-algebra, Silverstein fixed-point stability,
Riemann–Stieltjes discretization, and fixed-population resolvent concentration estimates
for `ProbabilityTheory.independentPSDProduct_hasLimitingSpectralDistributionInProb`.

## Main declarations

- Real-to-complex lifting of Hermitian/PSD matrices and spectral-measure invariance.
- Positivity of `Im(z * uᴴ R(z) u)` for PSD resolvents and deterministic denominator bounds.
- Global quantitative stability of the Silverstein fixed-point equation on `ℂ⁺`.
- Finite-grid Lipschitz integral comparison in terms of CDF differences at `H`-continuity points.
- Fixed-population `L²` concentration and `O(n⁻¹/²)` Silverstein residual bounds for standardized
  fourth-moment anisotropic sample covariance matrices.
-/

public section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped Matrix MatrixOrder ComplexOrder ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Real-to-complex lifting, PSD resolvents, and companion transforms -/

section MatrixResolventHelpers

variable {p n : ℕ}

/-- Real-to-complex entrywise lift of a real matrix preserves `IsHermitian`. -/
theorem isHermitian_map_ofReal {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hA i) j)

/-- Real-to-complex lift of a real positive-semidefinite matrix is positive semidefinite. -/
theorem posSemidef_map_ofReal {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    (A.map Complex.ofReal).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_map_ofReal hA.isHermitian, fun x ↦ ?_⟩
  let xr : Fin p → ℝ := fun i ↦ (x i).re
  let xi : Fin p → ℝ := fun i ↦ (x i).im
  have hre : (star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x)).re =
      (xr ⬝ᵥ (A *ᵥ xr)) + (xi ⬝ᵥ (A *ᵥ xi)) := by
    simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul, sub_zero, zero_mul, xr, xi]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have him : (star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x)).im = 0 := by
    have hself := isHermitian_map_ofReal hA.isHermitian
    have hconj : star (star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x)) =
        star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star ((A.map Complex.ofReal) j i) = (A.map Complex.ofReal) i j := by
        simpa [conjTranspose_apply] using congrFun (congrFun hself.eq i) j
      rw [hij]; ring
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hreal_nn : ∀ v : Fin p → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  rw [Complex.le_def]
  exact ⟨by rw [Complex.zero_re, hre]; exact add_nonneg (hreal_nn xr) (hreal_nn xi),
    by rw [Complex.zero_im, him]⟩

private theorem eigenvalues_multiset_map_ofReal {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    Multiset.map (isHermitian_map_ofReal hA).eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues Finset.univ.val := by
  have hAc := isHermitian_map_ofReal hA
  apply Multiset.map_injective Complex.ofReal_injective
  have h1 : Multiset.map Complex.ofReal (Multiset.map hAc.eigenvalues Finset.univ.val) =
      (A.map Complex.ofReal).charpoly.roots := by
    have hr := hAc.roots_charpoly_eq_eigenvalues
    simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hr.symm
  have h2 : Multiset.map Complex.ofReal (Multiset.map hA.eigenvalues Finset.univ.val) =
      (A.charpoly.map Complex.ofRealHom).roots := by
    rw [hA.charpoly_eq]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change Multiset.map Complex.ofReal (Multiset.map hA.eigenvalues Finset.univ.val) =
      (∏ x : Fin p, (Polynomial.X - Polynomial.C (Complex.ofReal (hA.eigenvalues x)))).roots
    rw [Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
        Function.comp_def]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [h1, h2]
  have hchar : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
    change (A.map ⇑Complex.ofRealHom).charpoly = A.charpoly.map Complex.ofRealHom
    exact Matrix.charpoly_map A Complex.ofRealHom
  rw [hchar]

/-- Lifting a real Hermitian matrix to `ℂ` via `Complex.ofReal` preserves its spectral measure. -/
theorem spectralMeasure_map_ofReal_psd [Nonempty (Fin p)] {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    (A.map Complex.ofReal).spectralMeasure (isHermitian_map_ofReal hA) = A.spectralMeasure hA := by
  rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
  exact TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
    (eigenvalues_multiset_map_ofReal hA)

/-- Real-to-complex lifting preserves the Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_map_ofReal {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    open scoped Matrix.Norms.L2Operator in
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hAc := isHermitian_map_ofReal hA
  rw [hAc.l2_opNorm_eq_norm_eigenvalues, hA.l2_opNorm_eq_norm_eigenvalues]
  have heig := eigenvalues_multiset_map_ofReal hA
  have hrange : Set.range hAc.eigenvalues = Set.range hA.eigenvalues := by
    ext x
    simp only [Set.mem_range]
    have hmem : x ∈ Multiset.map hAc.eigenvalues Finset.univ.val ↔
        x ∈ Multiset.map hA.eigenvalues Finset.univ.val := by rw [heig]
    simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] using hmem
  rw [Pi.norm_def, Pi.norm_def, NNReal.coe_inj]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun j _ ↦ ?_)
  · obtain ⟨j, hj⟩ : hAc.eigenvalues i ∈ Set.range hA.eigenvalues := hrange ▸ ⟨i, rfl⟩
    rw [← hj]
    exact Finset.le_sup (f := fun k ↦ ‖hA.eigenvalues k‖₊) (Finset.mem_univ j)
  · obtain ⟨i, hi⟩ : hA.eigenvalues j ∈ Set.range hAc.eigenvalues := hrange.symm ▸ ⟨j, rfl⟩
    rw [← hi]
    exact Finset.le_sup (f := fun k ↦ ‖hAc.eigenvalues k‖₊) (Finset.mem_univ i)

open scoped Matrix.Norms.L2Operator in
/-- Entrywise sum-of-squares bound for left multiplication by a complex matrix:
`∑ i, ∑ j, ‖(X * Y) i j‖ ^ 2 ≤ ‖X‖_op ^ 2 * ∑ i, ∑ j, ‖Y i j‖ ^ 2`. -/
theorem sum_norm_sq_mul_le_l2_opNorm_left (X Y : Matrix (Fin p) (Fin p) ℂ) :
    (∑ i : Fin p, ∑ j : Fin p, ‖(X * Y) i j‖ ^ 2) ≤
      ‖X‖ ^ 2 * ∑ i : Fin p, ∑ j : Fin p, ‖Y i j‖ ^ 2 := by
  have hcol (j : Fin p) :
      ∑ i : Fin p, ‖(X * Y) i j‖ ^ 2 ≤ ‖X‖ ^ 2 * ∑ i : Fin p, ‖Y i j‖ ^ 2 := by
    let v : EuclideanSpace ℂ (Fin p) := (EuclideanSpace.equiv (Fin p) ℂ).symm (fun i ↦ Y i j)
    let w : EuclideanSpace ℂ (Fin p) := (EuclideanSpace.equiv (Fin p) ℂ).symm (X *ᵥ v)
    have hnorm : ‖w‖ ≤ ‖X‖ * ‖v‖ := X.l2_opNorm_mulVec v
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    have hw_eq (i : Fin p) : w.ofLp i = (X * Y) i j := by
      simp [w, v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hv_eq (i : Fin p) : v.ofLp i = Y i j := rfl
    simpa only [hw_eq, hv_eq] using hsq
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ ‖Y i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcol j

open scoped Matrix.Norms.L2Operator in
/-- Entrywise sum-of-squares bound for right multiplication by a complex matrix:
`∑ i, ∑ j, ‖(Y * X) i j‖ ^ 2 ≤ (∑ i, ∑ j, ‖Y i j‖ ^ 2) * ‖X‖_op ^ 2`. -/
theorem sum_norm_sq_mul_le_l2_opNorm_right (Y X : Matrix (Fin p) (Fin p) ℂ) :
    (∑ i : Fin p, ∑ j : Fin p, ‖(Y * X) i j‖ ^ 2) ≤
      (∑ i : Fin p, ∑ j : Fin p, ‖Y i j‖ ^ 2) * ‖X‖ ^ 2 := by
  have hconj (M : Matrix (Fin p) (Fin p) ℂ) :
      (∑ i : Fin p, ∑ j : Fin p, ‖Mᴴ i j‖ ^ 2) = ∑ i : Fin p, ∑ j : Fin p, ‖M i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [conjTranspose_apply]
  have h1 := sum_norm_sq_mul_le_l2_opNorm_left Xᴴ Yᴴ
  rw [← conjTranspose_mul, hconj (Y * X), hconj Y, ← Matrix.star_eq_conjTranspose, norm_star,
    mul_comm] at h1
  exact h1

/-- Frobenius norm squared of a complex matrix equals the sum of squared entry norms. -/
theorem frobenius_norm_sq_eq_sum_norm_sq (M : Matrix (Fin p) (Fin p) ℂ) :
    open scoped Matrix.Norms.Frobenius in
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, ‖M i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_norm_sq _

/-- Weighted low-rank resolvent trace bound: for Hermitian `A, B` and any matrix `D`,
`‖tr(D * ((A - z • 1)⁻¹ - (B - z • 1)⁻¹))‖ ≤ (A - B).rank * ‖D‖_op / |z.im|`. -/
theorem norm_trace_mul_inv_sub_smul_one_sub_le_psd {A B D : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    open scoped Matrix.Norms.L2Operator in
    ‖(D * ((A - z • 1)⁻¹ - (B - z • 1)⁻¹)).trace‖ ≤
      ((A - B).rank : ℝ) * ‖D‖ / |z.im| := by
  open scoped Matrix.Norms.L2Operator in
  set Δ := (A - z • 1)⁻¹ - (B - z • 1)⁻¹
  have htr := Matrix.norm_trace_le_rank_mul_l2_opNorm (D * Δ)
  have hrank : ((D * Δ).rank : ℝ) ≤ ((A - B).rank : ℝ) := by
    exact_mod_cast (Matrix.rank_mul_le_right D Δ).trans_eq (hA.rank_inv_sub_smul_one_sub hB hz)
  have hnorm : ‖D * Δ‖ ≤ ‖D‖ * |z.im|⁻¹ :=
    (norm_mul_le D Δ).trans
      (mul_le_mul_of_nonneg_left (hA.l2_opNorm_inv_sub_smul_one_sub_le hB hz) (norm_nonneg _))
  calc
    ‖(D * Δ).trace‖ ≤ ((D * Δ).rank : ℝ) * ‖D * Δ‖ := htr
    _ ≤ ((A - B).rank : ℝ) * (‖D‖ * |z.im|⁻¹) :=
      mul_le_mul hrank hnorm (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((A - B).rank : ℝ) * ‖D‖ / |z.im| := by ring

/-- For any positive-semidefinite complex matrix `B`, `0 < z.im`, and vector `u`, the imaginary
part of `z * (uᴴ (B - z • 1)⁻¹ u)` is nonnegative. -/
theorem im_mul_dotProduct_inv_sub_smul_one_nonneg {B : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.PosSemidef) {z : ℂ} (hz : 0 < z.im) (u : Fin p → ℂ) :
    0 ≤ (z * (star u ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ u))).im := by
  have hBh := hB.isHermitian
  have hspec :=
    hBh.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hBh.notMem_spectrum_of_im_ne_zero hz.ne')
  set U : Matrix (Fin p) (Fin p) ℂ := ↑hBh.eigenvectorUnitary
  set d : Fin p → ℂ := fun i ↦ ((hBh.eigenvalues i : ℂ) - z)⁻¹
  set w : Fin p → ℂ := star U *ᵥ u
  have hquad : star u ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ u) =
      ∑ i : Fin p, ((Complex.normSq (w i) : ℝ) : ℂ) * d i := by
    rw [hspec, Unitary.conjStarAlgAut_apply]
    have h1 : star u ⬝ᵥ ((U * diagonal d * star U) *ᵥ u) =
        star (star U *ᵥ u) ⬝ᵥ (diagonal d *ᵥ (star U *ᵥ u)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      congr 1
      ext i
      simp [vecMul, dotProduct, mulVec, star_apply, mul_comm]
    change star u ⬝ᵥ ((U * diagonal d * star U) *ᵥ u) = _
    rw [h1]
    simp only [dotProduct, mulVec_diagonal, w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, ← mul_assoc, mul_right_comm, Complex.conj_mul',
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hquad, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlam : 0 ≤ hBh.eigenvalues i := hB.eigenvalues_nonneg i
  have hne : (hBh.eigenvalues i : ℂ) - z ≠ 0 := fun h ↦
    hz.ne' (by simpa using (congrArg Complex.im h).symm)
  have hid : z * d i = -1 + (hBh.eigenvalues i : ℂ) * d i := by
    dsimp only [d]; field_simp [hne]; ring
  rw [← mul_assoc, mul_comm z, mul_assoc, hid, Complex.im_ofReal_mul]
  refine mul_nonneg (Complex.normSq_nonneg _) ?_
  simp only [Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
    Complex.im_ofReal_mul]
  refine mul_nonneg hlam ?_
  simp only [d, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

/-- For a PSD complex matrix `B`, `0 < z.im`, `0 ≤ a`, and vector `u`, the Sherman–Morrison
denominator `1 + a * uᴴ (B - z • 1)⁻¹ u` is nonzero and has inverse norm `≤ ‖z‖ / z.im`. -/
theorem norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_le {B : Matrix (Fin p) (Fin p) ℂ}
    (hB : B.PosSemidef) {z : ℂ} (hz : 0 < z.im) {a : ℝ} (ha : 0 ≤ a) (u : Fin p → ℂ) :
    ‖(1 + (a : ℂ) * (star u ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ u)))⁻¹‖ ≤ ‖z‖ / z.im := by
  set q : ℂ := (a : ℂ) * (star u ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ u))
  have him : z.im ≤ (z * (1 + q)).im := by
    rw [mul_add, mul_one, Complex.add_im, ← mul_assoc, mul_comm z (a : ℂ), mul_assoc,
      Complex.im_ofReal_mul]
    linarith [mul_nonneg ha (im_mul_dotProduct_inv_sub_smul_one_nonneg hB hz u)]
  have hnorm_ge : z.im ≤ ‖z * (1 + q)‖ :=
    him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [norm_mul] at hnorm_ge
  have h1q_pos : 0 < ‖1 + q‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖1 + q‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hnorm_ge
    linarith
  rw [norm_inv, le_div_iff₀ hz, inv_mul_le_iff₀ h1q_pos]
  linarith

/-- For PSD complex matrices `A, B` and `0 < z.im`, `Im(z * tr(A * (B - z • 1)⁻¹)) ≥ 0`. -/
theorem im_mul_trace_mul_inv_sub_smul_one_nonneg {A B : Matrix (Fin p) (Fin p) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * (A * (B - z • 1)⁻¹).trace).im := by
  have hS : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have htr : (A * (B - z • 1)⁻¹).trace = (CFC.sqrt A * (B - z • 1)⁻¹ * CFC.sqrt A).trace := by
    calc
      (A * (B - z • 1)⁻¹).trace = (CFC.sqrt A * CFC.sqrt A * (B - z • 1)⁻¹).trace := by
        rw [hSS]
      _ = (CFC.sqrt A * (B - z • 1)⁻¹ * CFC.sqrt A).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
  rw [htr, Matrix.trace, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let u : Fin p → ℂ := fun k ↦ (CFC.sqrt A) k i
  have hentry : Matrix.diag (CFC.sqrt A * (B - z • 1)⁻¹ * CFC.sqrt A) i =
      star u ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ u) := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul, u, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hki : star ((CFC.sqrt A) k i) = (CFC.sqrt A) i k := by
      have := congrFun (congrFun hS.eq i) k
      simpa [conjTranspose_apply] using this
    rw [hki]
    ring
  rw [hentry]
  exact im_mul_dotProduct_inv_sub_smul_one_nonneg hB hz u

/-- For any probability measure `μ` supported on `[0, ∞)` and `0 < z.im`,
`0 < (resolventTransform μ z).im`, `0 ≤ (z * resolventTransform μ z).im`, and
`z.im * ‖resolventTransform μ z‖ ^ 2 ≤ (resolventTransform μ z).im`. -/
theorem resolventTransform_properties_of_support_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) {z : ℂ} (hz : 0 < z.im) :
    0 < (resolventTransform μ z).im ∧
      0 ≤ (z * resolventTransform μ z).im ∧
      z.im * ‖resolventTransform μ z‖ ^ 2 ≤ (resolventTransform μ z).im := by
  have hint : Integrable (resolvent (R := ℝ) z) μ := integrable_resolvent_of_im_ne_zero hz.ne'
  have him_eq : (resolventTransform μ z).im =
      ∫ x : ℝ, z.im / Complex.normSq ((x : ℂ) - z) ∂μ := by
    rw [resolventTransform_apply]
    have hswap : (∫ x : ℝ, resolvent (R := ℝ) z x ∂μ).im =
        ∫ x : ℝ, (resolvent (R := ℝ) z x).im ∂μ := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    rw [hswap]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', Complex.inv_im, Complex.normSq_apply]
  have him_pos : 0 < (resolventTransform μ z).im := by
    rw [him_eq]
    have hint_im : Integrable (fun x : ℝ ↦ z.im / Complex.normSq ((x : ℂ) - z)) μ := by
      refine (Complex.imCLM.integrable_comp hint).congr (ae_of_all _ fun x ↦ ?_)
      simp [resolvent, Ring.inverse_eq_inv', Complex.inv_im, Complex.normSq_apply]
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ div_nonneg hz.le
      (Complex.normSq_nonneg _)) hint_im]
    have hsup : Function.support (fun x : ℝ ↦ z.im / Complex.normSq ((x : ℂ) - z)) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      have hne : (x : ℂ) - z ≠ 0 := fun h ↦ hz.ne' (by simpa using (congrArg Complex.im h).symm)
      exact (div_pos hz (Complex.normSq_pos.mpr hne)).ne'
    rw [hsup, measure_univ]
    exact zero_lt_one
  have hzmul_nonneg : 0 ≤ (z * resolventTransform μ z).im := by
    rw [resolventTransform_apply, ← integral_const_mul]
    have hswap : (∫ x : ℝ, z * resolvent (R := ℝ) z x ∂μ).im =
        ∫ x : ℝ, (z * resolvent (R := ℝ) z x).im ∂μ := by
      simpa using (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm
    rw [hswap]
    refine integral_nonneg_of_ae (hsupp.mono fun x hx ↦ ?_)
    dsimp only
    have hne : (x : ℂ) - z ≠ 0 := fun h ↦ hz.ne' (by simpa using (congrArg Complex.im h).symm)
    have hid : z * resolvent (R := ℝ) z x = -1 + (x : ℂ) * ((x : ℂ) - z)⁻¹ := by
      simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
      field_simp [hne]; ring
    rw [hid]
    simp only [Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
      Complex.im_ofReal_mul]
    refine mul_nonneg hx ?_
    simp only [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
    exact div_nonneg hz.le (Complex.normSq_nonneg _)
  have hcs : z.im * ‖resolventTransform μ z‖ ^ 2 ≤ (resolventTransform μ z).im := by
    have h1 : ‖resolventTransform μ z‖ ≤ ∫ x : ℝ, ‖resolvent (R := ℝ) z x‖ ∂μ := by
      rw [resolventTransform_apply]
      exact norm_integral_le_integral_norm _
    have hmem : MemLp (fun x : ℝ ↦ ‖resolvent (R := ℝ) z x‖) 2 μ := by
      refine MemLp.of_bound hint.norm.aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact Complex.norm_resolvent_real_le z x hz.ne'
    have hvar := variance_nonneg (fun x : ℝ ↦ ‖resolvent (R := ℝ) z x‖) μ
    rw [variance_eq_sub hmem] at hvar
    have hsq_le : (∫ x : ℝ, ‖resolvent (R := ℝ) z x‖ ∂μ) ^ 2 ≤
        ∫ x : ℝ, ‖resolvent (R := ℝ) z x‖ ^ 2 ∂μ := by
      simpa only [Pi.pow_apply, sub_nonneg] using hvar
    have hnorm_le := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq_le
    rw [him_eq]
    calc
      z.im * ‖resolventTransform μ z‖ ^ 2 ≤ z.im * ∫ x : ℝ, ‖resolvent (R := ℝ) z x‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hnorm_le hz.le
      _ = ∫ x : ℝ, z.im * ‖resolvent (R := ℝ) z x‖ ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ = ∫ x : ℝ, z.im / Complex.normSq ((x : ℂ) - z) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv, inv_pow,
          ← Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  exact ⟨him_pos, hzmul_nonneg, hcs⟩

private theorem spectralMeasure_congr_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    A.spectralMeasure hA = B.spectralMeasure hB := by
  subst h; rfl

/-- For any real matrix `A` and data matrix `Z` (`p, n > 0`), the companion resolvent transform
`(p/n) m_B(z) + ((p/n) - 1) / z` of `B = anisotropicSampleCovariance A Z` equals the resolvent
transform of the `n × n` PSD Gram matrix `Xᴴ * X` where `X = (√n)⁻¹ • (CFC.sqrt A * Z)`. -/
theorem companionResolventTransform_eq_gram [Nonempty (Fin p)] [Nonempty (Fin n)]
    (A : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin p) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    let B := Matrix.anisotropicSampleCovariance A Z
    let X : Matrix (Fin p) (Fin n) ℝ := ((Real.sqrt (n : ℝ))⁻¹) • (CFC.sqrt A * Z)
    let Btilde : Matrix (Fin n) (Fin n) ℝ := Xᴴ * X
    ((p : ℂ) / (n : ℂ)) *
        resolventTransform (B.spectralMeasure (Matrix.isHermitian_anisotropicSampleCovariance A Z) :
          Measure ℝ) z + (((p : ℂ) / (n : ℂ)) - 1) / z =
      resolventTransform (Btilde.spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self X) :
        Measure ℝ) z := by
  intro B X Btilde
  have hp_pos_nat : 0 < p := by simpa using (Fintype.card_pos (α := Fin p))
  have hn_pos_nat : 0 < n := by simpa using (Fintype.card_pos (α := Fin n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos_nat.ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos_nat.ne'
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hB_eq : B = X * Xᴴ := by
    dsimp only [B, X]
    rw [Matrix.anisotropicSampleCovariance_eq_sampleCovariance_mul, Matrix.sampleCovariance_def,
      conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hn_pos.le, one_div, Fintype.card_fin]
  let Xc : Matrix (Fin p) (Fin n) ℂ := X.map Complex.ofReal
  have hBc_eq : B.map Complex.ofReal = Xc * Xcᴴ := by
    rw [hB_eq]
    ext i j
    simp [Xc, Matrix.mul_apply, conjTranspose_apply]
  have hBtc_eq : Btilde.map Complex.ofReal = Xcᴴ * Xc := by
    dsimp only [Btilde]
    ext i j
    simp [Xc, Matrix.mul_apply, conjTranspose_apply]
  have hspecB :
      resolventTransform (B.spectralMeasure (Matrix.isHermitian_anisotropicSampleCovariance A Z) :
        Measure ℝ) z =
      resolventTransform
        ((Xc * Xcᴴ).spectralMeasure (Matrix.isHermitian_mul_conjTranspose_self Xc) :
          Measure ℝ) z := by
    rw [← spectralMeasure_map_ofReal_psd (Matrix.isHermitian_anisotropicSampleCovariance A Z),
      spectralMeasure_congr_eq _ _ hBc_eq]
  have hspecBt :
      resolventTransform (Btilde.spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self X) :
        Measure ℝ) z =
      resolventTransform
        ((Xcᴴ * Xc).spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self Xc) :
          Measure ℝ) z := by
    rw [← spectralMeasure_map_ofReal_psd (Matrix.isHermitian_conjTranspose_mul_self X),
      spectralMeasure_congr_eq _ _ hBtc_eq]
  rw [hspecB, hspecBt]
  rcases le_or_gt p n with hpn | hnp
  · have hchar := Matrix.charpoly_mul_comm_of_le Xcᴴ Xc (by simpa using hpn)
    have hrel := Matrix.resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul
      (Matrix.isHermitian_conjTranspose_mul_self Xc)
      (Matrix.isHermitian_mul_conjTranspose_self Xc) (by simpa using hchar) z
    simp only [Fintype.card_fin] at hrel
    rw [hrel, Nat.cast_sub hpn]
    field_simp [hn_ne, hz0]
    ring
  · have hchar := Matrix.charpoly_mul_comm_of_le Xc Xcᴴ (by simpa using hnp.le)
    have hrel := Matrix.resolventTransform_spectralMeasure_of_charpoly_eq_X_pow_mul
      (Matrix.isHermitian_mul_conjTranspose_self Xc)
      (Matrix.isHermitian_conjTranspose_mul_self Xc) (by simpa using hchar) z
    simp only [Fintype.card_fin] at hrel
    rw [hrel, Nat.cast_sub hnp.le]
    field_simp [hp_ne, hn_ne, hz0]
    ring

end MatrixResolventHelpers

/-! ### Section 2: Global quantitative stability of the Silverstein equation on `ℂ⁺` -/

section SilversteinStability

private noncomputable def silversteinCoeffA (c : ℝ) (H : Measure ℝ) (s : ℂ) : ℝ :=
  c * ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H

private theorem silversteinCoeffA_nonneg {c : ℝ} (hc : 0 ≤ c) (H : Measure ℝ) (s : ℂ) :
    0 ≤ silversteinCoeffA c H s :=
  mul_nonneg hc (integral_nonneg fun t ↦ div_nonneg (sq_nonneg t) (Complex.normSq_nonneg _))

private theorem sub_ofReal_ne_zero' {s : ℂ} (hs : s.im ≠ 0) (t : ℝ) : s - (t : ℂ) ≠ 0 :=
  fun h ↦ hs (by simpa using congrArg Complex.im h)

private theorem integrable_silversteinKern {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun t : ℝ ↦ (t : ℂ) * s / (s - (t : ℂ))) H := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * s * (s - (t : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.mul continuous_const).mul
      (Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) (sub_ofReal_ne_zero' hs))
  simpa only [div_eq_mul_inv] using hH.integrable_of_continuousOn hcont.continuousOn

private theorem integral_mul_sq_le_mul_integral_sq' {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (upperSupportEdge H)))
    (hg : ContinuousOn g (Icc 0 (upperSupportEdge H))) :
    (∫ t, f t * g t ∂H) ^ 2 ≤ (∫ t, f t ^ 2 ∂H) * (∫ t, g t ^ 2 ∂H) := by
  have hif2 : Integrable (fun t ↦ f t ^ 2) H := hH.integrable_of_continuousOn (hf.pow 2)
  have hig2 : Integrable (fun t ↦ g t ^ 2) H := hH.integrable_of_continuousOn (hg.pow 2)
  have hifg : Integrable (fun t ↦ f t * g t) H := hH.integrable_of_continuousOn (hf.mul hg)
  set P := ∫ t, f t ^ 2 ∂H; set Q := ∫ t, f t * g t ∂H; set R := ∫ t, g t ^ 2 ∂H
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * P - 2 * a * b * Q + b ^ 2 * R := fun a b ↦ by
    have hnn : 0 ≤ ∫ t, (a * f t - b * g t) ^ 2 ∂H := integral_nonneg fun _ ↦ sq_nonneg _
    have hsub : Integrable (fun t ↦ a ^ 2 * f t ^ 2 - 2 * a * b * (f t * g t)) H :=
      (hif2.const_mul _).sub (hifg.const_mul _)
    rw [integral_congr_ae (ae_of_all _ fun t ↦ (by ring :
        (a * f t - b * g t) ^ 2 =
          (a ^ 2 * f t ^ 2 - 2 * a * b * (f t * g t)) + b ^ 2 * g t ^ 2)),
      integral_add hsub (hig2.const_mul (b ^ 2)),
      integral_sub (hif2.const_mul (a ^ 2)) (hifg.const_mul (2 * a * b)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hP : 0 ≤ P := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hP.eq_or_lt with hP0 | hPpos
  · have hQ0 : Q = 0 := by_contra fun hQne ↦ by
      have h1 := hquad ((R + 1) / (2 * Q)) 1; rw [← hP0] at h1
      have : 2 * ((R + 1) / (2 * Q)) * 1 * Q = R + 1 := by field_simp
      linarith
    rw [hQ0, ← hP0]; norm_num
  · have := hquad Q P; nlinarith

private theorem integral_div_one_add_mul_eq_silversteinKern {H : Measure ℝ} {m : ℂ}
    (hm : 0 < m.im) :
    (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H) =
      ∫ t : ℝ, (t : ℂ) * (-m⁻¹) / ((-m⁻¹) - (t : ℂ)) ∂H := by
  have hm0 : m ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hm; exact lt_irrefl _ hm
  have hsim : 0 < (-m⁻¹).im := by
    simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hm (Complex.normSq_pos.mpr hm0)
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hst := sub_ofReal_ne_zero' hsim.ne' t
  have h1tm : 1 + (t : ℂ) * m ≠ 0 := by
    rw [show 1 + (t : ℂ) * m = ((-m⁻¹) - (t : ℂ)) * (-m) by field_simp [hm0]; ring]
    exact mul_ne_zero hst (neg_ne_zero.mpr hm0)
  rw [div_eq_div_iff h1tm hst]
  have hsm : (-m⁻¹) * m = -1 := by field_simp [hm0]
  linear_combination -(t : ℂ) ^ 2 * hsm

private theorem im_sub_mul_silversteinKern (c : ℝ) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) (z : ℂ) {s : ℂ} (hs : s.im ≠ 0) :
    (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
      z.im + s.im * silversteinCoeffA c H s := by
  have hswap : (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im =
      ∫ t : ℝ, ((t : ℂ) * s / (s - (t : ℂ))).im ∂H := by
    simpa using (Complex.imCLM.integral_comp_comm (integrable_silversteinKern hH hs)).symm
  have hpt : (fun t : ℝ ↦ ((t : ℂ) * s / (s - (t : ℂ))).im) =
      fun t : ℝ ↦ -(s.im * (t ^ 2 / Complex.normSq (s - (t : ℂ)))) := by
    ext t
    simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
    ring
  rw [Complex.sub_im, Complex.im_ofReal_mul, hswap, hpt, integral_neg, integral_const_mul,
    silversteinCoeffA]
  ring

private theorem norm_mul_integral_sub_silversteinKern_le {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {s₁ s₂ : ℂ} (hs₁ : s₁.im ≠ 0) (hs₂ : s₂.im ≠ 0) :
    ‖(c : ℂ) * (∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H) -
        (c : ℂ) * (∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H)‖ ≤
      Real.sqrt (silversteinCoeffA c H s₁ * silversteinCoeffA c H s₂) * ‖s₁ - s₂‖ := by
  have hdiff : (c : ℂ) * (∫ t : ℝ, (t : ℂ) * s₁ / (s₁ - (t : ℂ)) ∂H) -
      (c : ℂ) * (∫ t : ℝ, (t : ℂ) * s₂ / (s₂ - (t : ℂ)) ∂H) =
      -(c : ℂ) * (s₁ - s₂) *
        ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
    rw [← mul_sub, ← integral_sub (integrable_silversteinKern hH hs₁)
      (integrable_silversteinKern hH hs₂)]
    have hpt : ∫ t : ℝ, ((t : ℂ) * s₁ / (s₁ - (t : ℂ)) - (t : ℂ) * s₂ / (s₂ - (t : ℂ))) ∂H =
        -(s₁ - s₂) * ∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      field_simp [sub_ofReal_ne_zero' hs₁ t, sub_ofReal_ne_zero' hs₂ t]
      ring
    rw [hpt]; ring
  rw [hdiff, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  let f : ℝ → ℝ := fun t ↦ |t| / ‖s₁ - (t : ℂ)‖
  let g : ℝ → ℝ := fun t ↦ |t| / ‖s₂ - (t : ℂ)‖
  have hcont (s : ℂ) (hs : s.im ≠ 0) : Continuous (fun t : ℝ ↦ |t| / ‖s - (t : ℂ)‖) :=
    continuous_abs.div (continuous_norm.comp (continuous_const.sub Complex.continuous_ofReal))
      fun t ↦ norm_ne_zero_iff.mpr (sub_ofReal_ne_zero' hs t)
  have hnorm_le :
      ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ ≤ ∫ t : ℝ, f t * g t ∂H :=
    (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <| ae_of_all _ fun t ↦ by
      simp only [f, g, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  have hcs := integral_mul_sq_le_mul_integral_sq' hH (hcont s₁ hs₁).continuousOn
    (hcont s₂ hs₂).continuousOn
  have hsq_eq (s : ℂ) : (∫ t : ℝ, (|t| / ‖s - (t : ℂ)‖) ^ 2 ∂H) =
      ∫ t : ℝ, t ^ 2 / Complex.normSq (s - (t : ℂ)) ∂H :=
    integral_congr_ae (ae_of_all _ fun t ↦ by simp [div_pow, sq_abs, Complex.normSq_eq_norm_sq])
  rw [hsq_eq s₁, hsq_eq s₂] at hcs
  have hbound : c * ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖ ≤
      Real.sqrt (silversteinCoeffA c H s₁ * silversteinCoeffA c H s₂) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, silversteinCoeffA, silversteinCoeffA]
    exact (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs) (sq_nonneg c)).trans_eq (by ring)
  calc
    c * ‖s₁ - s₂‖ * ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖
      = (c * ‖∫ t : ℝ, (t : ℂ) ^ 2 / ((s₁ - (t : ℂ)) * (s₂ - (t : ℂ))) ∂H‖) * ‖s₁ - s₂‖ := by ring
    _ ≤ Real.sqrt (silversteinCoeffA c H s₁ * silversteinCoeffA c H s₂) * ‖s₁ - s₂‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- **Global quantitative Silverstein stability on `ℂ⁺`**: for every `0 ≤ c`, compactly supported
nonnegative probability measure `H`, and `z ∈ ℂ⁺`, there exists a constant `κ > 0` such that any
`m ∈ ℂ⁺` with `z.im ≤ (-m⁻¹).im` and Silverstein residual `‖ε‖ < z.im` satisfies
`‖m - generalizedCompanionMPStieltjes c H z‖ ≤ κ * ‖ε‖`. -/
theorem exists_silverstein_stability_const {c : ℝ} (hc : 0 ≤ c) {H : Measure ℝ}
    (hH : IsCompactNonnegProbMeasure H) {z : ℂ} (hz : 0 < z.im) :
    ∃ κ > 0, ∀ m : ℂ, 0 < m.im → z.im ≤ (-m⁻¹).im →
      let ε := (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H) - (-m⁻¹)
      ‖ε‖ < z.im →
      ‖m - generalizedCompanionMPStieltjes c H z‖ ≤ κ * ‖ε‖ := by
  set mStar := generalizedCompanionMPStieltjes c H z
  have hmStar : 0 < mStar.im := im_generalizedCompanionMPStieltjes_pos hc hH hz
  have hmStar0 : mStar ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hmStar; exact lt_irrefl _ hmStar
  set sStar := -mStar⁻¹
  have hsStar : 0 < sStar.im := by
    simp only [sStar, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hmStar (Complex.normSq_pos.mpr hmStar0)
  have hfixStar : z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * sStar / (sStar - (t : ℂ)) ∂H = sStar := by
    rw [← integral_div_one_add_mul_eq_silversteinKern hmStar]
    exact (neg_inv_generalizedCompanionMPStieltjes_eq hc hH hz).symm
  have hAStar_lt : silversteinCoeffA c H sStar < 1 := by
    have him := congrArg Complex.im hfixStar
    rw [im_sub_mul_silversteinKern c hH z hsStar.ne'] at him
    nlinarith
  have hsStar_ge : z.im ≤ sStar.im := by
    have him := congrArg Complex.im hfixStar
    rw [im_sub_mul_silversteinKern c hH z hsStar.ne'] at him
    linarith [mul_nonneg hsStar.le (silversteinCoeffA_nonneg hc H sStar)]
  have hsqrt_lt : Real.sqrt (silversteinCoeffA c H sStar) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hAStar_lt)
  let κ : ℝ := ((1 - Real.sqrt (silversteinCoeffA c H sStar)) * z.im ^ 2)⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (mul_pos (sub_pos.mpr hsqrt_lt) (sq_pos_of_pos hz))
  refine ⟨κ, hκ_pos, fun m hm hs_ge hε ↦ ?_⟩
  set ε := (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂H) - (-m⁻¹)
  have hm0 : m ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hm; exact lt_irrefl _ hm
  set s := -m⁻¹
  have hs : 0 < s.im := hz.trans_le hs_ge
  have hε_eq : ε = (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H) - s := by
    dsimp only [ε, s]
    rw [integral_div_one_add_mul_eq_silversteinKern hm]
  have hAs_lt : silversteinCoeffA c H s < 1 := by
    have him : ε.im = (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H).im - s.im := by
      rw [hε_eq, Complex.sub_im]
    rw [im_sub_mul_silversteinKern c hH z hs.ne'] at him
    have hεim : ε.im < z.im := ((le_abs_self _).trans (Complex.abs_im_le_norm ε)).trans_lt hε
    nlinarith
  have hs_diff : s - sStar =
      ((z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H) -
        (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * sStar / (sStar - (t : ℂ)) ∂H)) - ε := by
    rw [hfixStar, hε_eq]; ring
  have hcontract : ‖s - sStar‖ ≤ Real.sqrt (silversteinCoeffA c H sStar) * ‖s - sStar‖ + ‖ε‖ := by
    calc
      ‖s - sStar‖ ≤
          ‖(c : ℂ) * (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H) -
            (c : ℂ) * (∫ t : ℝ, (t : ℂ) * sStar / (sStar - (t : ℂ)) ∂H)‖ + ‖ε‖ := by
        rw [hs_diff]
        refine (norm_sub_le _ _).trans ?_
        have : (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H) -
            (z - (c : ℂ) * ∫ t : ℝ, (t : ℂ) * sStar / (sStar - (t : ℂ)) ∂H) =
            -((c : ℂ) * (∫ t : ℝ, (t : ℂ) * s / (s - (t : ℂ)) ∂H) -
              (c : ℂ) * (∫ t : ℝ, (t : ℂ) * sStar / (sStar - (t : ℂ)) ∂H)) := by ring
        rw [this, norm_neg]
      _ ≤ Real.sqrt (silversteinCoeffA c H s * silversteinCoeffA c H sStar) * ‖s - sStar‖ + ‖ε‖ :=
        add_le_add (norm_mul_integral_sub_silversteinKern_le hc hH hs.ne' hsStar.ne') le_rfl
      _ ≤ Real.sqrt (silversteinCoeffA c H sStar) * ‖s - sStar‖ + ‖ε‖ := by
        gcongr
        have hnn := silversteinCoeffA_nonneg hc H sStar
        nlinarith
  have hs_bound : ‖s - sStar‖ ≤ ‖ε‖ / (1 - Real.sqrt (silversteinCoeffA c H sStar)) := by
    rw [le_div_iff₀ (sub_pos.mpr hsqrt_lt)]
    linarith
  have hm_eq : m - mStar = (s - sStar) / (s * sStar) := by
    dsimp only [s, sStar]
    field_simp [hm0, hmStar0]
    ring
  have hs_norm : z.im ≤ ‖s‖ := hs_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm s))
  have hsStar_norm : z.im ≤ ‖sStar‖ :=
    hsStar_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm sStar))
  have hprod_ge : z.im ^ 2 ≤ ‖s * sStar‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul hs_norm hsStar_norm hz.le (norm_nonneg _)
  rw [hm_eq, norm_div]
  calc
    ‖s - sStar‖ / ‖s * sStar‖ ≤ ‖s - sStar‖ / z.im ^ 2 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hz) hprod_ge
    _ ≤ (‖ε‖ / (1 - Real.sqrt (silversteinCoeffA c H sStar))) / z.im ^ 2 :=
      div_le_div_of_nonneg_right hs_bound (sq_nonneg _)
    _ = κ * ‖ε‖ := by
      dsimp only [κ]
      field_simp [(sub_pos.mpr hsqrt_lt).ne', hz.ne']

end SilversteinStability

/-! ### Section 3: Finite-grid Riemann–Stieltjes Lipschitz integral comparison -/

section ContinuityGrid

/-- For any finite Borel measure `H` on `ℝ`, `0 ≤ M`, and mesh `0 < δ`, there exists a finite
strictly increasing grid of `H`-continuity points `t : Fin (N + 1) → ℝ` covering `[0, M]` with
`t 0 < 0`, `M ≤ t (Fin.last N)`, and mesh `t i.succ - t i.castSucc ≤ δ`. -/
theorem exists_continuity_grid {H : Measure ℝ} [IsProbabilityMeasure H] {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
      t 0 < 0 ∧ M ≤ t (Fin.last N) ∧
      (∀ i : Fin N, t i.castSucc < t i.succ) ∧
      (∀ i : Fin N, t i.succ - t i.castSucc ≤ δ) ∧
      (∀ j : Fin (N + 1), H {t j} = 0) := by
  have hdense : Dense {x : ℝ | H {x} = 0} := by
    have hcnt : Set.Countable {x : ℝ | H {x} ≠ 0} := by
      refine ((cdf H).mono.countable_not_continuousAt).mono fun x hx ↦ ?_
      intro hcont
      exact hx ((Measure.continuousAt_cdf_iff H x).1 hcont)
    simpa [Set.compl_def] using hcnt.dense_compl ℝ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (M + 1) / δ) (M + 1))
  have hN1 : 2 * (M + 1) / δ < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hN2 : M + 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hN_real : (0 : ℝ) < (N : ℝ) := by linarith
  let h : ℝ := (M + 1) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hN_real
  have hh_le_one : h ≤ 1 := (div_le_one hN_real).mpr hN2.le
  have hh_le : h ≤ δ / 2 := by
    dsimp only [h]
    rw [div_le_div_iff₀ hN_real zero_lt_two]
    have h1 := (div_lt_iff₀ hδ).mp hN1
    linarith
  have hex (j : Fin (N + 1)) :
      ∃ x : ℝ, x ∈ Set.Ioo (-h / 2 + (j : ℝ) * h - h / 4) (-h / 2 + (j : ℝ) * h + h / 4) ∧
        H {x} = 0 := by
    have hne : (Set.Ioo (-h / 2 + (j : ℝ) * h - h / 4) (-h / 2 + (j : ℝ) * h + h / 4)).Nonempty :=
      Set.nonempty_Ioo.mpr (by linarith)
    obtain ⟨x, hxI, hxD⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hne
    exact ⟨x, hxI, hxD⟩
  choose t htI ht0 using hex
  refine ⟨N, t, ?_, ?_, ?_, ?_, ht0⟩
  · have h0 := (htI 0).2
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
    linarith
  · have hlast := (htI (Fin.last N)).1
    simp only [Fin.val_last] at hlast
    have hNh : (N : ℝ) * h = M + 1 := mul_div_cancel₀ (M + 1) hN_real.ne'
    linarith
  · intro i
    have h1 := (htI i.castSucc).2
    have h2 := (htI i.succ).1
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    linarith
  · intro i
    have h1 := (htI i.castSucc).1
    have h2 := (htI i.succ).2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    linarith

/-- Finite-grid Lipschitz integral comparison: if `μ, ν` are probability measures on `ℝ` supported
on `[0, M]` and `g : ℝ → ℂ` is `L`-Lipschitz and bounded by `K` on `[0, M]`, then for any grid
`t` covering `[0, M]` with mesh `≤ δ`,
`‖∫ g dμ - ∫ g dν‖ ≤ 2 * L * δ + 2 * K * ∑ j, |cdf μ (t j) - cdf ν (t j)|`. -/
theorem norm_integral_sub_integral_le_of_grid {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {M δ L K : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 M) (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 M)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Icc 0 M))
    (hg_lip : ∀ x ∈ Icc 0 M, ∀ y ∈ Icc 0 M, ‖g x - g y‖ ≤ L * |x - y|)
    (hg_bd : ∀ x ∈ Icc 0 M, ‖g x‖ ≤ K)
    {N : ℕ} (t : Fin (N + 1) → ℝ)
    (ht0 : t 0 < 0) (htN : M ≤ t (Fin.last N))
    (ht_mono : ∀ i : Fin N, t i.castSucc < t i.succ)
    (ht_mesh : ∀ i : Fin N, t i.succ - t i.castSucc ≤ δ) :
    ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖ ≤
      2 * L * δ + 2 * K * ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| := by
  have ht_strict : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ ht_mono i
  let u : Fin N → ℝ := fun i ↦ min (max (t i.succ) 0) M
  have hu_mem (i : Fin N) : u i ∈ Icc 0 M :=
    ⟨le_min (le_max_right _ _) hM, min_le_right _ _⟩
  let h : ℝ → ℂ := fun x ↦
    ∑ i : Fin N, (Ioc (t i.castSucc) (t i.succ)).indicator (fun _ ↦ g (u i)) x
  have hcover (x : ℝ) (hx : x ∈ Icc 0 M) :
      ∃! i : Fin N, x ∈ Ioc (t i.castSucc) (t i.succ) := by
    have hx_gt : t 0 < x := ht0.trans_le hx.1
    have hx_le : x ≤ t (Fin.last N) := hx.2.trans htN
    have hex : ∃ i : Fin N, x ∈ Ioc (t i.castSucc) (t i.succ) := by
      have hS : (Finset.univ.filter fun j : Fin (N + 1) ↦ x ≤ t j).Nonempty :=
        ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_le⟩⟩
      let j₀ := (Finset.univ.filter fun j : Fin (N + 1) ↦ x ≤ t j).min' hS
      have hj₀_le : x ≤ t j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
      have hj₀_ne : j₀ ≠ 0 := by
        intro hj0; rw [hj0] at hj₀_le; linarith
      obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hj₀_ne
      refine ⟨i, ?_, hi ▸ hj₀_le⟩
      by_contra hle
      push Not at hle
      have hmem : i.castSucc ∈ Finset.univ.filter fun j : Fin (N + 1) ↦ x ≤ t j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmin : j₀ ≤ i.castSucc := Finset.min'_le _ _ hmem
      rw [hi] at hmin
      exact (Fin.castSucc_lt_succ (i := i)).not_ge hmin
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j.succ ≤ i.castSucc := by
        change (j : ℕ) + 1 ≤ (i : ℕ); exact Nat.succ_le_of_lt hlt
      have := ht_strict.monotone hle
      linarith [hj.2, hi.1]
    · have hle : i.succ ≤ j.castSucc := by
        change (i : ℕ) + 1 ≤ (j : ℕ); exact Nat.succ_le_of_lt hgt
      have := ht_strict.monotone hle
      linarith [hi.2, hj.1]
  have hpt_err (x : ℝ) (hx : x ∈ Icc 0 M) : ‖g x - h x‖ ≤ L * δ := by
    obtain ⟨i, hi, huniq⟩ := hcover x hx
    have hhx : h x = g (u i) := by
      dsimp only [h]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hnot : x ∉ Ioc (t j.castSucc) (t j.succ) := fun hj ↦ hji (huniq j hj)
        simp [hnot]
      · intro habs; exact (habs (Finset.mem_univ i)).elim
    rw [hhx]
    refine (hg_lip x hx (u i) (hu_mem i)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hL
    have hxu : x ≤ u i := le_min (le_max_of_le_left hi.2) hx.2
    have huy : u i ≤ t i.succ := by
      have : 0 ≤ t i.succ := hx.1.trans hi.2
      exact (min_le_left _ _).trans (max_le le_rfl this)
    rw [abs_of_nonpos (sub_nonpos.mpr hxu), neg_sub]
    linarith [hi.1, ht_mesh i]
  have hg_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc 0 M) :
      Integrable g ρ := by
    have hr := hg_cont.aestronglyMeasurable measurableSet_Icc (μ := ρ)
    rw [Measure.restrict_eq_self_of_ae_mem hρ] at hr
    exact Integrable.of_bound hr K (hρ.mono hg_bd)
  have hh_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable h ρ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const (g (u i))).indicator measurableSet_Ioc
  have hh_eval (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ∫ x, h x ∂ρ = ∑ i : Fin N, (cdf ρ (t i.succ) - cdf ρ (t i.castSucc)) • g (u i) := by
    dsimp only [h]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc,
      ρ.measureReal_Ioc_eq_cdf_sub (ht_mono i).le]
  have herr_ρ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc 0 M) :
      ‖∫ x, g x ∂ρ - ∫ x, h x ∂ρ‖ ≤ L * δ := by
    rw [← integral_sub (hg_int ρ hρ) (hh_int ρ)]
    exact (norm_integral_le_of_norm_le_const (hρ.mono hpt_err)).trans_eq
      (by rw [probReal_univ, mul_one])
  have hstep_diff :
      ‖∫ x, h x ∂μ - ∫ x, h x ∂ν‖ ≤
        2 * K * ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| := by
    rw [hh_eval μ, hh_eval ν, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ i : Fin N, ((cdf μ (t i.succ) - cdf μ (t i.castSucc)) • g (u i) -
        (cdf ν (t i.succ) - cdf ν (t i.castSucc)) • g (u i))‖ ≤
        ∑ i : Fin N, (|cdf μ (t i.succ) - cdf ν (t i.succ)| +
          |cdf μ (t i.castSucc) - cdf ν (t i.castSucc)|) * K := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hre : (cdf μ (t i.succ) - cdf μ (t i.castSucc)) -
          (cdf ν (t i.succ) - cdf ν (t i.castSucc)) =
          (cdf μ (t i.succ) - cdf ν (t i.succ)) -
            (cdf μ (t i.castSucc) - cdf ν (t i.castSucc)) := by
        ring
      rw [hre]
      exact mul_le_mul (abs_sub _ _) (hg_bd (u i) (hu_mem i)) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    refine h1.trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have hsucc : ∑ i : Fin N, |cdf μ (t i.succ) - cdf ν (t i.succ)| ≤
        ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| := by
      rw [Fin.sum_univ_succ]
      linarith [abs_nonneg (cdf μ (t 0) - cdf ν (t 0))]
    have hcast : ∑ i : Fin N, |cdf μ (t i.castSucc) - cdf ν (t i.castSucc)| ≤
        ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| := by
      rw [Fin.sum_univ_castSucc]
      linarith [abs_nonneg (cdf μ (t (Fin.last N)) - cdf ν (t (Fin.last N)))]
    nlinarith
  have hsplit : ∫ x, g x ∂μ - ∫ x, g x ∂ν =
      (∫ x, g x ∂μ - ∫ x, h x ∂μ) + (∫ x, h x ∂μ - ∫ x, h x ∂ν) -
        (∫ x, g x ∂ν - ∫ x, h x ∂ν) := by ring
  rw [hsplit]
  calc
    ‖(∫ x, g x ∂μ - ∫ x, h x ∂μ) + (∫ x, h x ∂μ - ∫ x, h x ∂ν) -
        (∫ x, g x ∂ν - ∫ x, h x ∂ν)‖
      ≤ ‖∫ x, g x ∂μ - ∫ x, h x ∂μ‖ + ‖∫ x, h x ∂μ - ∫ x, h x ∂ν‖ +
        ‖∫ x, g x ∂ν - ∫ x, h x ∂ν‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ L * δ + 2 * K * ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| + L * δ :=
      add_le_add (add_le_add (herr_ρ μ hμ) hstep_diff) (herr_ρ ν hν)
    _ = 2 * L * δ + 2 * K * ∑ j : Fin (N + 1), |cdf μ (t j) - cdf ν (t j)| := by ring

end ContinuityGrid

end ProbabilityTheory
