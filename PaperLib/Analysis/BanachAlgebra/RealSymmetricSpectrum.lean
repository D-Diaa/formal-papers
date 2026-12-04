/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Kaplansky Real-Symmetric Spectrum in Real Banach Algebras

For an element `x` of a unital real algebra `R`, the **Kaplansky real-symmetric spectrum**
`realSymmSpectrum x` consists of those `z : ℂ` for which the real quadratic polynomial
`realQuadPoly x z = x ^ 2 - (2 * z.re) • x + Complex.normSq z • 1` (representing
`(x - z • 1) * (x - star z • 1)` in the complexification) fails to be a unit in `R`.

## Main declarations

* `realQuadPoly`: the real quadratic polynomial
  `x ^ 2 - (2 * z.re) • x + Complex.normSq z • (1 : R)`.
* `realQuadPoly_def`, `realQuadPoly_eq_norm_sq`, `realQuadPoly_conj`, `realQuadPoly_star`,
  `realQuadPoly_ofReal`, `realQuadPoly_zero`: algebraic identities and evaluation lemmas for
  `realQuadPoly`.
* `realSymmSpectrum`: the Kaplansky real-symmetric spectrum `{z : ℂ | ¬ IsUnit (realQuadPoly x z)}`.
* `realSymmSpectrum_def`, `mem_realSymmSpectrum_iff`, `notMem_realSymmSpectrum_iff`,
  `conj_mem_realSymmSpectrum_iff`, `star_mem_realSymmSpectrum_iff`,
  `ofReal_mem_realSymmSpectrum_iff`, `zero_mem_realSymmSpectrum_iff`,
  `realSymmSpectrum_of_subsingleton`: spectral symmetry, real-line identification, and
  trivial-algebra behavior.
* `commute_realQuadPoly_neg`, `realQuadPoly_sq`, `realSymmSpectrum_sq`: the spectral mapping
  theorem `realSymmSpectrum (y ^ 2) = (fun w : ℂ ↦ w ^ 2) '' realSymmSpectrum y` over any unital
  real algebra.
* `Matrix.map_realQuadPoly`, `Matrix.det_realQuadPoly`, `Matrix.realSymmSpectrum_eq_spectrum_map`,
  `Matrix.finite_realSymmSpectrum`: matrix identification
  `realSymmSpectrum M = spectrum ℂ (M.map (algebraMap ℝ ℂ))` and finiteness for real matrices.
* `isClosed_realSymmSpectrum`, `isBounded_realSymmSpectrum`, `isCompact_realSymmSpectrum`,
  `nonempty_realSymmSpectrum`: compactness and nonemptiness of `realSymmSpectrum x` in any
  nontrivial unital real Banach algebra, proven directly via Liouville's theorem and Hahn–Banach.
* `realSymmSpectrum_one_real`, `realSymmSpectrum_punit_zero`: nontrivial non-empty example on `ℝ`
  and sharpness witness on `PUnit`.
-/

@[expose] public section

section Algebraic

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- The real quadratic polynomial `x ^ 2 - (2 * z.re) • x + Complex.normSq z • (1 : R)` in a
unital real algebra `R`, representing `(x - z • 1) * (x - star z • 1)` in the complexification. -/
def realQuadPoly (x : R) (z : ℂ) : R :=
  x ^ 2 - (2 * z.re) • x + Complex.normSq z • (1 : R)

/-- Unfolding identity for `realQuadPoly`. -/
theorem realQuadPoly_def (x : R) (z : ℂ) :
    realQuadPoly x z = x ^ 2 - (2 * z.re) • x + Complex.normSq z • (1 : R) :=
  rfl

/-- Norm-squared form of `realQuadPoly`. -/
theorem realQuadPoly_eq_norm_sq (x : R) (z : ℂ) :
    realQuadPoly x z = x ^ 2 - (2 * z.re) • x + ‖z‖ ^ 2 • (1 : R) := by
  rw [realQuadPoly_def, Complex.normSq_eq_norm_sq]

private noncomputable def realQuadPolyPoly (z : ℂ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (Complex.normSq z)

private lemma aeval_realQuadPolyPoly (x : R) (z : ℂ) :
    Polynomial.aeval x (realQuadPolyPoly z) = realQuadPoly x z := by
  simp [realQuadPolyPoly, realQuadPoly_def, Algebra.smul_def]

private lemma realQuadPoly_eq_sub_sq_add_sq (x : R) (z : ℂ) :
    realQuadPoly x z = (x - z.re • (1 : R)) ^ 2 + z.im ^ 2 • (1 : R) := by
  rw [← aeval_realQuadPolyPoly]
  have hp : realQuadPolyPoly z =
      (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) := by
    simp only [realQuadPolyPoly, Complex.normSq_apply, ← sq, map_pow, map_mul, map_add,
      map_ofNat]
    ring
  rw [hp]
  simp [Algebra.smul_def]

/-- Conjugation symmetry of `realQuadPoly` with respect to `starRingEnd ℂ`. -/
@[simp, grind =]
theorem realQuadPoly_conj (x : R) (z : ℂ) :
    realQuadPoly x (starRingEnd ℂ z) = realQuadPoly x z := by
  simp [realQuadPoly_def]

/-- Conjugation symmetry of `realQuadPoly` with respect to `star`. -/
theorem realQuadPoly_star (x : R) (z : ℂ) : realQuadPoly x (star z) = realQuadPoly x z := by
  simp [realQuadPoly_def]

/-- Evaluation of `realQuadPoly` at a real scalar `(s : ℂ)`. -/
@[simp, grind =]
theorem realQuadPoly_ofReal (x : R) (s : ℝ) :
    realQuadPoly x (s : ℂ) = (x - s • (1 : R)) ^ 2 := by
  rw [realQuadPoly_eq_sub_sq_add_sq]
  simp

/-- Evaluation of `realQuadPoly` at `0`. -/
@[simp, grind =]
theorem realQuadPoly_zero (x : R) : realQuadPoly x 0 = x ^ 2 := by
  simp [realQuadPoly_def]

/-- Any unital `ℝ`-algebra homomorphism preserves `realQuadPoly`. -/
@[simp]
theorem map_realQuadPoly_algHom {S : Type*} [Ring S] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (x : R)
    (z : ℂ) : f (realQuadPoly x z) = realQuadPoly (f x) z := by
  simp [realQuadPoly_def]

/-- The **Kaplansky real-symmetric spectrum** of an element `x` in a unital real algebra `R`:
the set of complex numbers `z` for which `realQuadPoly x z` is not a unit in `R`. -/
def realSymmSpectrum (x : R) : Set ℂ :=
  {z : ℂ | ¬ IsUnit (realQuadPoly x z)}

/-- Unfolding identity for `realSymmSpectrum`. -/
theorem realSymmSpectrum_def (x : R) :
    realSymmSpectrum x = {z : ℂ | ¬ IsUnit (realQuadPoly x z)} :=
  rfl

/-- Membership characterization for `realSymmSpectrum`. -/
theorem mem_realSymmSpectrum_iff {x : R} {z : ℂ} :
    z ∈ realSymmSpectrum x ↔ ¬ IsUnit (realQuadPoly x z) :=
  Iff.rfl

/-- Non-membership characterization for `realSymmSpectrum`. -/
theorem notMem_realSymmSpectrum_iff {x : R} {z : ℂ} :
    z ∉ realSymmSpectrum x ↔ IsUnit (realQuadPoly x z) :=
  not_not

/-- Conjugation invariance of `realSymmSpectrum` with respect to `starRingEnd ℂ`. -/
@[simp, grind =]
theorem conj_mem_realSymmSpectrum_iff (x : R) (z : ℂ) :
    starRingEnd ℂ z ∈ realSymmSpectrum x ↔ z ∈ realSymmSpectrum x := by
  simp [mem_realSymmSpectrum_iff]

/-- Conjugation invariance of `realSymmSpectrum` with respect to `star`. -/
theorem star_mem_realSymmSpectrum_iff (x : R) (z : ℂ) :
    star z ∈ realSymmSpectrum x ↔ z ∈ realSymmSpectrum x := by
  simp [mem_realSymmSpectrum_iff]

/-- Membership of a real scalar `(s : ℂ)` in `realSymmSpectrum x`. -/
@[simp, grind =]
theorem ofReal_mem_realSymmSpectrum_iff (x : R) (s : ℝ) :
    (s : ℂ) ∈ realSymmSpectrum x ↔ ¬ IsUnit (x - s • (1 : R)) := by
  rw [mem_realSymmSpectrum_iff, realQuadPoly_ofReal, isUnit_pow_iff two_ne_zero]

/-- Membership of `0` in `realSymmSpectrum x`. -/
@[simp, grind =]
theorem zero_mem_realSymmSpectrum_iff (x : R) :
    (0 : ℂ) ∈ realSymmSpectrum x ↔ ¬ IsUnit x := by
  rw [mem_realSymmSpectrum_iff, realQuadPoly_zero, isUnit_pow_iff two_ne_zero]

/-- In a subsingleton algebra, `realSymmSpectrum x` is empty. -/
@[simp, grind =]
theorem realSymmSpectrum_of_subsingleton [Subsingleton R] (x : R) :
    realSymmSpectrum x = ∅ := by
  ext z
  simp [mem_realSymmSpectrum_iff, Subsingleton.elim (realQuadPoly x z) 1]

/-- For any `y : R` and `w : ℂ`, `realQuadPoly y w` and `realQuadPoly y (-w)` commute. -/
theorem commute_realQuadPoly_neg (y : R) (w : ℂ) :
    Commute (realQuadPoly y w) (realQuadPoly y (-w)) := by
  rw [← aeval_realQuadPolyPoly, ← aeval_realQuadPolyPoly]
  exact (Commute.all _ _).map (Polynomial.aeval y)

/-- Factorization `realQuadPoly (y ^ 2) (w ^ 2) = realQuadPoly y w * realQuadPoly y (-w)` in any
unital real algebra. -/
theorem realQuadPoly_sq (y : R) (w : ℂ) :
    realQuadPoly (y ^ 2) (w ^ 2) = realQuadPoly y w * realQuadPoly y (-w) := by
  have h1 : realQuadPoly (y ^ 2) (w ^ 2) = Polynomial.aeval y
      ((Polynomial.X ^ 2) ^ 2 - Polynomial.C (2 * (w ^ 2).re) * Polynomial.X ^ 2 +
        Polynomial.C (Complex.normSq (w ^ 2))) := by
    simp [realQuadPoly_def, Algebra.smul_def]
  rw [h1, ← aeval_realQuadPolyPoly, ← aeval_realQuadPolyPoly, ← map_mul]
  congr 1
  simp only [realQuadPolyPoly, sq, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.normSq_apply, map_sub, map_add, map_mul, map_neg, map_ofNat]
  ring

/-- Spectral mapping theorem for squaring: `realSymmSpectrum (y ^ 2)` is the image of
`realSymmSpectrum y` under `w ↦ w ^ 2`. -/
theorem realSymmSpectrum_sq (y : R) :
    realSymmSpectrum (y ^ 2) = (fun w : ℂ ↦ w ^ 2) '' realSymmSpectrum y := by
  ext z
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  rw [mem_realSymmSpectrum_iff, realQuadPoly_sq, (commute_realQuadPoly_neg y w).isUnit_mul_iff,
    not_and_or]
  constructor
  · rintro (hw | hw)
    · exact ⟨w, hw, rfl⟩
    · exact ⟨-w, hw, neg_sq w⟩
  · rintro ⟨u, hu, hu_eq⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_eq with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu

end Algebraic

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mapping `realQuadPoly M z` from `ℝ` to `ℂ` factors as
`(M_ℂ - z • 1) * (M_ℂ - star z • 1)`. -/
theorem map_realQuadPoly (M : Matrix n n ℝ) (z : ℂ) :
    (realQuadPoly M z).map (algebraMap ℝ ℂ) =
      (M.map (algebraMap ℝ ℂ) - z • (1 : Matrix n n ℂ)) *
        (M.map (algebraMap ℝ ℂ) - star z • (1 : Matrix n n ℂ)) := by
  have hsmul (r : ℝ) (A : Matrix n n ℝ) :
      (r • A).map (algebraMap ℝ ℂ) = (r : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have h1 : (realQuadPoly M z).map (algebraMap ℝ ℂ) =
      (M.map (algebraMap ℝ ℂ)) ^ 2 - ((2 * z.re : ℝ) : ℂ) • M.map (algebraMap ℝ ℂ) +
        ((Complex.normSq z : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [realQuadPoly_def, ← RingHom.mapMatrix_apply, map_add, map_sub, map_pow,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hsmul, hsmul,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  rw [h1]
  set Mc : Matrix n n ℂ := M.map (algebraMap ℝ ℂ)
  have hadd : ((2 * z.re : ℝ) : ℂ) = z + star z := by
    simpa [Complex.star_def] using (Complex.add_conj z).symm
  have hmul : ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
    simpa [Complex.star_def] using (Complex.mul_conj z).symm
  rw [hadd, hmul]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub, smul_smul]
  rw [← sq Mc, add_smul, mul_comm (star z) z]
  abel

/-- Determinant of `realQuadPoly M z`: `(realQuadPoly M z).det = |det (M_ℂ - z • 1)|^2`. -/
theorem det_realQuadPoly (M : Matrix n n ℝ) (z : ℂ) :
    (realQuadPoly M z).det = Complex.normSq (M.map (algebraMap ℝ ℂ) - z • 1).det := by
  apply Complex.ofReal_injective
  change (algebraMap ℝ ℂ) (realQuadPoly M z).det =
    (Complex.normSq (M.map (algebraMap ℝ ℂ) - z • 1).det : ℂ)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_realQuadPoly, det_mul]
  have hconj_mat : M.map (algebraMap ℝ ℂ) - star z • (1 : Matrix n n ℂ) =
      (M.map (algebraMap ℝ ℂ) - z • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  rw [hconj_mat, ← RingHom.mapMatrix_apply (starRingEnd ℂ), ← RingHom.map_det (starRingEnd ℂ),
    Complex.mul_conj]

/-- For a real square matrix `M`, `realSymmSpectrum M` coincides with the complex spectrum of `M`
viewed over `ℂ`. -/
@[simp, grind =]
theorem realSymmSpectrum_eq_spectrum_map (M : Matrix n n ℝ) :
    realSymmSpectrum M = spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  ext z
  rw [mem_realSymmSpectrum_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  conv_rhs => rw [← IsUnit.neg_iff, neg_sub]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, not_not, not_not, det_realQuadPoly,
    Complex.normSq_eq_zero]

/-- The Kaplansky real-symmetric spectrum of a finite real square matrix is finite. -/
theorem finite_realSymmSpectrum (M : Matrix n n ℝ) : (realSymmSpectrum M).Finite := by
  rw [realSymmSpectrum_eq_spectrum_map]
  exact (M.map (algebraMap ℝ ℂ)).finite_spectrum

end Matrix

section NormedHelpers

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

private lemma one_sub_inv_normSq_smul_realQuadPoly (x : R) {z : ℂ} (hz : Complex.normSq z ≠ 0) :
    1 - (Complex.normSq z)⁻¹ • realQuadPoly x z =
      ((2 * z.re) / Complex.normSq z) • x - (Complex.normSq z)⁻¹ • x ^ 2 := by
  rw [realQuadPoly_def, smul_add, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul]
  simp only [div_eq_inv_mul]
  abel

private lemma norm_one_sub_inv_normSq_smul_realQuadPoly_lt (x : R) {z : ℂ}
    (hz : max (3 * ‖x‖) 1 < ‖z‖) :
    ‖1 - (Complex.normSq z)⁻¹ • realQuadPoly x z‖ < 7 / 9 := by
  have hr1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hr0 : 0 < ‖z‖ := zero_lt_one.trans hr1
  have hrx : 3 * ‖x‖ < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hnsq : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  rw [one_sub_inv_normSq_smul_realQuadPoly x hnsq, Complex.normSq_eq_norm_sq]
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : ‖((2 * z.re) / ‖z‖ ^ 2) • x‖ ≤ 2 * (‖x‖ / ‖z‖) := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos (sq_pos_of_pos hr0)]
    calc
      2 * |z.re| / ‖z‖ ^ 2 * ‖x‖ ≤ 2 * ‖z‖ / ‖z‖ ^ 2 * ‖x‖ := by gcongr
      _ = 2 * (‖x‖ / ‖z‖) := by field_simp
  have h2 : ‖(‖z‖ ^ 2)⁻¹ • x ^ 2‖ ≤ (‖x‖ / ‖z‖) ^ 2 := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hr0)]
    calc
      (‖z‖ ^ 2)⁻¹ * ‖x ^ 2‖ ≤ (‖z‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
        gcongr
        exact norm_pow_le' x two_pos
      _ = (‖x‖ / ‖z‖) ^ 2 := by ring
  have hu : ‖x‖ / ‖z‖ < 1 / 3 := by
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    linarith
  have hu0 : 0 ≤ ‖x‖ / ‖z‖ := div_nonneg (norm_nonneg x) hr0.le
  calc
    ‖((2 * z.re) / ‖z‖ ^ 2) • x - (‖z‖ ^ 2)⁻¹ • x ^ 2‖
        ≤ ‖((2 * z.re) / ‖z‖ ^ 2) • x‖ + ‖(‖z‖ ^ 2)⁻¹ • x ^ 2‖ := norm_sub_le _ _
    _ ≤ 2 * (‖x‖ / ‖z‖) + (‖x‖ / ‖z‖) ^ 2 := add_le_add h1 h2
    _ < 2 * (1 / 3) + (1 / 3) ^ 2 := by nlinarith
    _ = 7 / 9 := by norm_num

/-- The map `z ↦ realQuadPoly x z` is continuous from `ℂ` into any real Banach algebra `R`. -/
theorem continuous_realQuadPoly (x : R) : Continuous (realQuadPoly x) := by
  change Continuous fun z : ℂ ↦ realQuadPoly x z
  simp only [realQuadPoly_def]
  fun_prop

private lemma commute_x_realQuadPoly (x : R) (z : ℂ) : Commute x (realQuadPoly x z) := by
  rw [← aeval_realQuadPolyPoly]
  simpa using (Commute.all Polynomial.X (realQuadPolyPoly z)).map (Polynomial.aeval x)

private lemma realQuadPoly_mul_u (x : R) (hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z)) (z : ℂ) :
    realQuadPoly x z * ((x - z.re • (1 : R)) * Ring.inverse (realQuadPoly x z)) =
      x - z.re • (1 : R) := by
  have hcomm : Commute (realQuadPoly x z) (x - z.re • (1 : R)) :=
    ((commute_x_realQuadPoly x z).symm).sub_right ((Commute.one_right _).smul_right _)
  rw [← mul_assoc, hcomm.eq, mul_assoc, Ring.mul_inverse_cancel _ (hunit z), mul_one]

private lemma u_mul_realQuadPoly (x : R) (hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z)) (z : ℂ) :
    (x - z.re • (1 : R)) * Ring.inverse (realQuadPoly x z) * realQuadPoly x z =
      x - z.re • (1 : R) := by
  rw [mul_assoc, Ring.inverse_mul_cancel _ (hunit z), mul_one]

private lemma realQuadPoly_mul_v (x : R) (hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z)) (z : ℂ) :
    realQuadPoly x z * (z.im • Ring.inverse (realQuadPoly x z)) = z.im • (1 : R) := by
  rw [mul_smul_comm, Ring.mul_inverse_cancel _ (hunit z)]

private lemma v_mul_realQuadPoly (x : R) (hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z)) (z : ℂ) :
    z.im • Ring.inverse (realQuadPoly x z) * realQuadPoly x z = z.im • (1 : R) := by
  rw [smul_mul_assoc, Ring.inverse_mul_cancel _ (hunit z)]

private lemma realQuadPoly_resolvent_eq (x : R) (hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z))
    (w z : ℂ) :
    let u := fun t : ℂ ↦ (x - t.re • (1 : R)) * Ring.inverse (realQuadPoly x t)
    let v := fun t : ℂ ↦ t.im • Ring.inverse (realQuadPoly x t)
    u w - u z = (w.re - z.re) • (u w * u z - v w * v z) -
        (w.im - z.im) • (u w * v z + v w * u z) ∧
      v w - v z = (w.re - z.re) • (u w * v z + v w * u z) +
        (w.im - z.im) • (u w * u z - v w * v z) := by
  intro u v
  set px : ℂ → Polynomial ℝ := fun t ↦ Polynomial.X - Polynomial.C t.re
  set qx : ℂ → Polynomial ℝ := fun t ↦ px t ^ 2 + Polynomial.C (t.im ^ 2)
  have hpx (t : ℂ) : Polynomial.aeval x (px t) = x - t.re • (1 : R) := by
    simp [px, Algebra.smul_def]
  have hqx (t : ℂ) : Polynomial.aeval x (qx t) = realQuadPoly x t := by
    rw [realQuadPoly_eq_sub_sq_add_sq]
    simp [qx, px, Algebra.smul_def]
  set Xw := x - w.re • (1 : R)
  set Xz := x - z.re • (1 : R)
  have hmul_uv :
      realQuadPoly x w * (u w * u z - v w * v z) * realQuadPoly x z =
        Xw * Xz - (w.im * z.im) • (1 : R) ∧
      realQuadPoly x w * (u w * v z + v w * u z) * realQuadPoly x z =
        z.im • Xw + w.im • Xz := by
    constructor <;> dsimp only [u, v]
    · rw [mul_sub, sub_mul, ← mul_assoc _ _ (_ * _), realQuadPoly_mul_u x hunit w,
        mul_assoc _ (_ * _), u_mul_realQuadPoly x hunit z, ← mul_assoc _ (_ • _) (_ • _),
        realQuadPoly_mul_v x hunit w, mul_assoc _ (_ • _), v_mul_realQuadPoly x hunit z,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
    · rw [mul_add, add_mul, ← mul_assoc _ (_ * _) (_ • _), realQuadPoly_mul_u x hunit w,
        mul_assoc _ (_ • _), v_mul_realQuadPoly x hunit z, ← mul_assoc _ (_ • _) (_ * _),
        realQuadPoly_mul_v x hunit w, mul_assoc _ (_ * _), u_mul_realQuadPoly x hunit z,
        mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  have hcancel : ∀ a b : R, realQuadPoly x w * a * realQuadPoly x z =
      realQuadPoly x w * b * realQuadPoly x z → a = b := by
    intro a b hab
    have hconj := congrArg (fun t ↦ Ring.inverse (realQuadPoly x w) * t *
      Ring.inverse (realQuadPoly x z)) hab
    simpa only [mul_assoc, Ring.mul_inverse_cancel _ (hunit z), mul_one,
      ← mul_assoc _ (realQuadPoly x w), Ring.inverse_mul_cancel _ (hunit w), one_mul] using hconj
  have hsm (c : ℝ) (a : R) :
      realQuadPoly x w * (c • a) * realQuadPoly x z =
        c • (realQuadPoly x w * a * realQuadPoly x z) := by
    rw [mul_smul_comm, smul_mul_assoc]
  have h1r (c : ℝ) : c • (1 : R) = Polynomial.aeval x (Polynomial.C c) := by
    simp [Algebra.smul_def]
  have hsmul (c : ℝ) (p : Polynomial ℝ) :
      c • Polynomial.aeval x p = Polynomial.aeval x (Polynomial.C c * p) := by
    simp [Algebra.smul_def]
  constructor
  · apply hcancel
    rw [mul_sub, sub_mul, mul_sub, sub_mul, hsm, hsm, hmul_uv.1, hmul_uv.2]
    dsimp only [u]
    rw [realQuadPoly_mul_u x hunit w, mul_assoc (realQuadPoly x w), u_mul_realQuadPoly x hunit z]
    dsimp only [Xw, Xz]
    rw [← hpx w, ← hpx z, ← hqx w, ← hqx z, h1r]
    simp only [hsmul, ← map_mul, ← map_sub, ← map_add]
    congr 1
    simp only [px, qx, map_sub, map_mul, map_pow]
    ring
  · apply hcancel
    have hL : realQuadPoly x w * (v w - v z) * realQuadPoly x z =
        w.im • realQuadPoly x z - z.im • realQuadPoly x w := by
      dsimp only [v]
      rw [mul_sub, sub_mul, realQuadPoly_mul_v x hunit w, mul_assoc (realQuadPoly x w),
        v_mul_realQuadPoly x hunit z, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [hL, mul_add, add_mul, hsm, hsm, hmul_uv.1, hmul_uv.2]
    dsimp only [Xw, Xz]
    rw [← hpx w, ← hpx z, ← hqx w, ← hqx z, h1r]
    simp only [hsmul, ← map_mul, ← map_sub, ← map_add]
    congr 1
    simp only [px, qx, map_sub, map_mul, map_pow]
    ring

end NormedHelpers

section BanachAlgebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- In a real Banach algebra, `realSymmSpectrum x` is closed. -/
theorem isClosed_realSymmSpectrum (x : R) : IsClosed (realSymmSpectrum x) :=
  Units.isOpen.isClosed_compl.preimage (continuous_realQuadPoly x)

/-- In a real Banach algebra, `realSymmSpectrum x` is bounded. -/
theorem isBounded_realSymmSpectrum (x : R) : Bornology.IsBounded (realSymmSpectrum x) := by
  have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) (max (3 * ‖x‖) 1)) :=
    Metric.isBounded_closedBall
  refine hb.subset fun z hz ↦ ?_
  by_contra hball
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
  have hlt : ‖1 - (Complex.normSq z)⁻¹ • realQuadPoly x z‖ < 1 :=
    lt_trans (norm_one_sub_inv_normSq_smul_realQuadPoly_lt x hball) (by norm_num)
  have hu : IsUnit ((Complex.normSq z)⁻¹ • realQuadPoly x z) := by
    simpa [sub_sub_cancel] using (Units.oneSub _ hlt).isUnit
  have hnsq : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    have hpos : 0 < ‖z‖ := (le_trans zero_le_one (le_max_right _ _)).trans_lt hball
    positivity
  have hquad : IsUnit (realQuadPoly x z) := by
    simpa [smul_smul, mul_inv_cancel₀ hnsq] using hu.smul (Units.mk0 (Complex.normSq z) hnsq)
  exact hz hquad

/-- In a real Banach algebra, `realSymmSpectrum x` is compact. -/
theorem isCompact_realSymmSpectrum (x : R) : IsCompact (realSymmSpectrum x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_realSymmSpectrum x)
    (isBounded_realSymmSpectrum x)

private lemma norm_ringInverse_realQuadPoly_le (x : R) {z : ℂ} (hz : max (3 * ‖x‖) 1 < ‖z‖) :
    ‖Ring.inverse (realQuadPoly x z)‖ ≤ (‖(1 : R)‖ + 7 / 2) / ‖z‖ ^ 2 := by
  have hr1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hr0 : 0 < ‖z‖ := zero_lt_one.trans hr1
  have hnsq : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  set t : R := 1 - (Complex.normSq z)⁻¹ • realQuadPoly x z
  have ht79 : ‖t‖ < 7 / 9 := norm_one_sub_inv_normSq_smul_realQuadPoly_lt x hz
  have ht1 : ‖t‖ < 1 := ht79.trans (by norm_num)
  let y : Rˣ := Units.oneSub t ht1
  have hy_eq : Complex.normSq z • (y : R) = realQuadPoly x z := by
    simp only [y, Units.val_oneSub, t, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hnsq, one_smul]
  have hmul : realQuadPoly x z * ((Complex.normSq z)⁻¹ • (↑y⁻¹ : R)) = 1 := by
    rw [← hy_eq, smul_mul_smul_comm, mul_inv_cancel₀ hnsq, Units.mul_inv, one_smul]
  have hmul' : ((Complex.normSq z)⁻¹ • (↑y⁻¹ : R)) * realQuadPoly x z = 1 := by
    rw [← hy_eq, smul_mul_smul_comm, inv_mul_cancel₀ hnsq, Units.inv_mul, one_smul]
  have hinv_eq : Ring.inverse (realQuadPoly x z) = (Complex.normSq z)⁻¹ • (↑y⁻¹ : R) :=
    Ring.inverse_unit ⟨realQuadPoly x z, (Complex.normSq z)⁻¹ • (↑y⁻¹ : R), hmul, hmul'⟩
  have hyinv_norm : ‖(↑y⁻¹ : R)‖ ≤ ‖(1 : R)‖ + 7 / 2 := by
    change ‖∑' n : ℕ, t ^ n‖ ≤ _
    have hgeom := tsum_geometric_le_of_norm_lt_one t ht1
    have hinv_le : (1 - ‖t‖)⁻¹ ≤ 9 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  rw [hinv_eq]
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hr0),
    inv_mul_eq_div]
  gcongr

/-- In a nontrivial real Banach algebra, every element has nonempty Kaplansky real-symmetric
spectrum. -/
theorem nonempty_realSymmSpectrum [Nontrivial R] (x : R) : (realSymmSpectrum x).Nonempty := by
  by_contra! h_empty
  have hunit : ∀ z : ℂ, IsUnit (realQuadPoly x z) := fun z ↦
    notMem_realSymmSpectrum_iff.mp (h_empty.symm ▸ Set.notMem_empty z)
  let u : ℂ → R := fun z ↦ (x - z.re • (1 : R)) * Ring.inverse (realQuadPoly x z)
  let v : ℂ → R := fun z ↦ z.im • Ring.inverse (realQuadPoly x z)
  have hinv_cont : Continuous (fun z : ℂ ↦ Ring.inverse (realQuadPoly x z)) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((hunit z).unit_spec ▸ NormedRing.inverse_continuousAt (hunit z).unit).comp
        (continuous_realQuadPoly x).continuousAt
  have hu_cont : Continuous u :=
    (continuous_const.sub (Complex.continuous_re.smul continuous_const)).mul hinv_cont
  have hv_cont : Continuous v := Complex.continuous_im.smul hinv_cont
  have hx0 : IsUnit x :=
    not_not.mp ((zero_mem_realSymmSpectrum_iff x).not.mp (h_empty.symm ▸ Set.notMem_empty 0))
  suffices hzero : Ring.inverse x = 0 from
    not_isUnit_zero (hzero ▸ isUnit_ringInverse.mpr hx0)
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  let F : ℂ → ℂ := fun z ↦ (φ (u z) : ℂ) + (φ (v z) : ℂ) * Complex.I
  have hF_diff : Differentiable ℂ F := fun z ↦ by
    let G : ℂ → ℂ := fun w ↦
      (φ (u w * u z - v w * v z) : ℂ) + (φ (u w * v z + v w * u z) : ℂ) * Complex.I
    have hG_cont : Continuous G := by
      have hc1 : Continuous fun w ↦ φ (u w * u z - v w * v z) :=
        φ.continuous.comp ((hu_cont.mul continuous_const).sub (hv_cont.mul continuous_const))
      have hc2 : Continuous fun w ↦ φ (u w * v z + v w * u z) :=
        φ.continuous.comp ((hu_cont.mul continuous_const).add (hv_cont.mul continuous_const))
      exact (Complex.continuous_ofReal.comp hc1).add
        ((Complex.continuous_ofReal.comp hc2).mul continuous_const)
    have hslope : ∀ w : ℂ, w ≠ z → slope F z w = G w := fun w hw ↦ by
      rw [slope_def_field, div_eq_inv_mul]
      have hres := realQuadPoly_resolvent_eq x hunit w z
      have hsub : F w - F z = (w - z) * G w := by
        apply Complex.ext
        · simp only [F, G, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_im,
            Complex.add_im, Complex.mul_im, Complex.sub_im, sub_self]
          dsimp only [u, v] at hres ⊢
          rw [← map_sub φ, hres.1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · simp only [F, G, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_re,
            Complex.add_re, Complex.mul_re, Complex.sub_re, sub_zero]
          dsimp only [u, v] at hres ⊢
          rw [← map_sub φ, hres.2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hsub, inv_mul_cancel_left₀ (sub_ne_zero.mpr hw)]
    refine (hasDerivAt_iff_tendsto_slope (f' := G z)).mpr ?_ |>.differentiableAt
    exact hG_cont.continuousAt.continuousWithinAt.tendsto.congr'
      (Filter.eventually_iff_exists_mem.mpr
        ⟨{z}ᶜ, self_mem_nhdsWithin, fun w hw ↦ (hslope w hw).symm⟩)
  have hF_tendsto : Filter.Tendsto F (Bornology.cobounded ℂ) (nhds 0) := by
    let C : ℝ := ‖φ‖ * (2 + ‖(1 : R)‖) * (‖(1 : R)‖ + 7 / 2)
    have hbound : ∀ᶠ z in Bornology.cobounded ℂ, ‖F z‖ ≤ C * ‖z‖⁻¹ := by
      refine (tendsto_norm_cobounded_atTop.eventually_gt_atTop (max (3 * ‖x‖) 1)).mono fun z hz ↦ ?_
      have hr1 : 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
      have hr0 : 0 < ‖z‖ := zero_lt_one.trans hr1
      have hrx : 3 * ‖x‖ < ‖z‖ := (le_max_left _ _).trans_lt hz
      have hinv := norm_ringInverse_realQuadPoly_le x hz
      have hu_norm : ‖u z‖ ≤ (1 + ‖(1 : R)‖) * (‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹ := by
        have hX : ‖x - z.re • (1 : R)‖ ≤ (1 + ‖(1 : R)‖) * ‖z‖ := by
          refine (norm_sub_le _ _).trans ?_
          have hsm : ‖z.re • (1 : R)‖ ≤ ‖z‖ * ‖(1 : R)‖ :=
            (norm_smul_le _ _).trans
              (by rw [Real.norm_eq_abs]; gcongr; exact Complex.abs_re_le_norm z)
          linarith
        refine (norm_mul_le _ _).trans ?_
        calc
          ‖x - z.re • (1 : R)‖ * ‖Ring.inverse (realQuadPoly x z)‖
              ≤ ((1 + ‖(1 : R)‖) * ‖z‖) * ((‖(1 : R)‖ + 7 / 2) / ‖z‖ ^ 2) := by gcongr
          _ = (1 + ‖(1 : R)‖) * (‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹ := by field_simp
      have hv_norm : ‖v z‖ ≤ (‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹ := by
        refine (norm_smul_le _ _).trans ?_
        have him : ‖z.im‖ ≤ ‖z‖ := by
          rw [Real.norm_eq_abs]
          exact Complex.abs_im_le_norm z
        calc
          ‖z.im‖ * ‖Ring.inverse (realQuadPoly x z)‖
              ≤ ‖z‖ * ((‖(1 : R)‖ + 7 / 2) / ‖z‖ ^ 2) := by gcongr
          _ = (‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹ := by field_simp
      calc
        ‖F z‖ ≤ ‖(φ (u z) : ℂ)‖ + ‖(φ (v z) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖φ (u z)‖ + ‖φ (v z)‖ := by simp [Complex.norm_real]
        _ ≤ ‖φ‖ * ‖u z‖ + ‖φ‖ * ‖v z‖ := add_le_add (φ.le_opNorm _) (φ.le_opNorm _)
        _ ≤ ‖φ‖ * ((1 + ‖(1 : R)‖) * (‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹) +
            ‖φ‖ * ((‖(1 : R)‖ + 7 / 2) * ‖z‖⁻¹) := by gcongr
        _ = C * ‖z‖⁻¹ := by simp only [C]; ring
    refine squeeze_zero_norm' hbound ?_
    simpa [mul_zero] using Filter.Tendsto.const_mul C
      (tendsto_norm_cobounded_atTop.inv_tendsto_atTop)
  have hF0 : F 0 = 0 := hF_diff.apply_eq_of_tendsto_cocompact 0 <| by
    simpa [Metric.cobounded_eq_cocompact] using hF_tendsto
  have hu0 : u 0 = Ring.inverse x := by
    have hq0 : realQuadPoly x 0 = ((hx0.unit ^ 2 : Rˣ) : R) := by
      rw [realQuadPoly_zero, Units.val_pow_eq_pow_val, hx0.unit_spec]
    dsimp only [u]
    rw [Complex.zero_re, zero_smul, sub_zero, hq0, Ring.inverse_unit, ← inv_pow,
      Units.val_pow_eq_pow_val, sq]
    conv_lhs => arg 1; rw [← hx0.unit_spec]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      ← Ring.inverse_unit, hx0.unit_spec]
  have hv0 : v 0 = 0 := by simp [v]
  have hφ0 : (φ (Ring.inverse x) : ℂ) = 0 := by
    simpa [F, hu0, hv0] using hF0
  exact Complex.ofReal_eq_zero.mp hφ0

end BanachAlgebra

section Witnesses

/-- Nontrivial witness for `nonempty_realSymmSpectrum`: in `ℝ`, `realSymmSpectrum 1 = {1}`. -/
theorem realSymmSpectrum_one_real : realSymmSpectrum (1 : ℝ) = {1} := by
  ext z
  rw [mem_realSymmSpectrum_iff, realQuadPoly_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    one_pow, Complex.normSq_apply, isUnit_iff_ne_zero, not_not]
  have hsq : 1 - 2 * z.re + (z.re * z.re + z.im * z.im) = (1 - z.re) ^ 2 + z.im ^ 2 := by ring
  rw [hsq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, eq_comm (a := (1 : ℝ))]
  simp [Complex.ext_iff]

/-- Sharpness witness for `nonempty_realSymmSpectrum`: dropping `[Nontrivial R]` fails on
`PUnit`. -/
theorem realSymmSpectrum_punit_zero : realSymmSpectrum (0 : PUnit) = ∅ :=
  realSymmSpectrum_of_subsingleton 0

end Witnesses
