module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Proper Complex Gaussian Relative Entropy, Differential Entropy, and Channel Mutual Information

This module develops the Hermitian matrix realification bridges, log-determinant concavity and
negative-power convexity inequalities, closed-form Kullback–Leibler divergence, maximum
differential entropy theory, and additive proper complex Gaussian channel mutual information bounds
and linear-Gaussian achievability for circularly symmetric (proper) complex Gaussian probability
measures `TauCeti.Probability.properComplexGaussianMeasure` on `ι → ℂ` under standard Lean axioms.

1. **Hermitian positive-definite realification, determinant, trace, and quadratic bridges**:
   positivity and reality of `C.det` for Hermitian positive-definite `C : Matrix ι ι ℂ`, exact
   determinant and inverse formulas for `C.realify` and
   `TauCeti.Probability.complexGaussianRealCovariance C`, and factor-of-two realification bridges
   for trace products and Euclidean precision quadratic forms.
2. **Hermitian log-determinant concavity, Loewner monotonicity, power convexity, and trace AM–GM**:
   Loewner monotonicity of `C.det.re`, strict concavity and concavity of `C ↦ Real.log C.det.re`
   on `{C : Matrix ι ι ℂ | C.PosDef}`, positive definiteness and concavity of
   `Q ↦ Real.log (1 + H * Q * Hᴴ).det.re` on `{Q : Matrix κ κ ℂ | Q.PosSemidef}`, convexity of
   `B ↦ B.det.re ^ p` (`p ≤ 0`) and `B ↦ B.det.re ^ (-(1 : ℝ) / Fintype.card ι)`, and the
   Hermitian trace–determinant AM–GM inequality
   `(Fintype.card ι : ℝ) / B.trace.re ≤ B.det.re ^ (-(1 : ℝ) / Fintype.card ι)`.
3. **Closed-form Kullback–Leibler divergence of proper complex Gaussians**:
   invariance of `klDiv` under measurable equivalences and exact `ℝ`- and `ℝ≥0∞`-valued relative
   entropy formulas for `properComplexGaussianMeasure` (where all realification factors of `2` and
   `2⁻¹` cancel), together with equal-covariance and equal-mean specializations.
4. **Differential entropy, maximum-entropy optimality, and additive Gaussian channels**:
   exact log-density moment identity and closed-form differential entropy
   `n * log (π * e) + log C.det.re`, maximum-entropy optimality and rigidity under second-moment
   and Loewner covariance constraints, the Markov kernel `properComplexGaussianChannel`, the
   Gaussian upper bound `log ((C_Z + cov_f).det.re / C_Z.det.re)` on `channelMutualInfo`, affine
   pushforward and convolution closure of `properComplexGaussianMeasure`, and exact linear-Gaussian
   mutual information achievability `log ((C_Z + A * Q * Aᴴ).det.re / C_Z.det.re)`.
5. **Concrete `Fin 1` and `Fin 2` witnesses**:
   exact evaluation `klDiv(CN(0, 1), CN(1, 1)).toReal = 1` on `Fin 1 → ℂ` (demonstrating absence
   of the real `1 / 2` factor) and a genuinely non-real Hermitian strict log-determinant concavity
   witness on `Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

* `Matrix.PosDef.re_det_pos_complex`, `Matrix.PosDef.im_det_eq_zero`, `Matrix.PosDef.det_eq_coe_re`,
  `Matrix.PosDef.det_realify_eq_sq_re_det`, `Matrix.PosDef.det_complexGaussianRealCovariance`,
  `Matrix.PosDef.inv_complexGaussianRealCovariance`, `Matrix.PosDef.re_trace_pos`,
  `Matrix.trace_inv_complexGaussianRealCovariance_mul`,
  `Matrix.inner_complexToRealEuclidean_inv_complexGaussianRealCovariance`:
  Hermitian positive-definite realification bridges.
* `Matrix.PosDef.posDef_of_sub_posSemidef`, `Matrix.PosDef.re_det_le_re_det_of_sub_posSemidef`,
  `Matrix.strictConcaveOn_log_re_det_posDef_complex`,
  `Matrix.concaveOn_log_re_det_posDef_complex`,
  `Matrix.PosSemidef.posDef_one_add_mul_conjTranspose`,
  `Matrix.concaveOn_log_re_det_one_add_mul_conjTranspose`,
  `Matrix.convexOn_rpow_re_det_posDef_of_nonpos`,
  `Matrix.convexOn_rpow_neg_inv_card_re_det_posDef`,
  `Matrix.PosDef.card_div_re_trace_le_rpow_neg_inv_card_re_det`:
  Loewner monotonicity, complex log-determinant concavity, PSD affine congruence, negative-power
  convexity, and trace AM–GM inequality.
* `InformationTheory.klDiv_properComplexGaussianMeasure_eq_multivariateGaussian`,
  `InformationTheory.klDiv_properComplexGaussianMeasure_ne_top`,
  `InformationTheory.toReal_klDiv_properComplexGaussianMeasure`,
  `InformationTheory.klDiv_properComplexGaussianMeasure`,
  `InformationTheory.toReal_klDiv_properComplexGaussianMeasure_same_cov`,
  `InformationTheory.toReal_klDiv_properComplexGaussianMeasure_same_mean`:
  closed-form relative entropy of proper complex Gaussian laws.
* `InformationTheory.integral_log_properComplexGaussianPDFReal_of_memLp_two`,
  `InformationTheory.integral_log_properComplexGaussianPDFReal`,
  `InformationTheory.relDiffEntropy_properComplexGaussianMeasure`,
  `InformationTheory.relDiffEntropy_eq_properComplexGaussianMeasure_sub_klDiv`,
  `InformationTheory.relDiffEntropy_le_properComplexGaussianMeasure`,
  `InformationTheory.relDiffEntropy_eq_properComplexGaussianMeasure_iff`,
  `InformationTheory.relDiffEntropy_le_of_posSemidef_sub_cov`:
  differential entropy and maximum-entropy optimality of proper complex Gaussians.
* `InformationTheory.posSemidef_integral_sub_mul_conj`,
  `InformationTheory.properComplexGaussianChannel`,
  `InformationTheory.integral_toReal_klDiv_properComplexGaussianMeasure`,
  `InformationTheory.channelMutualInfo_properComplexGaussianChannel_le_of_cov`,
  `InformationTheory.channelMutualInfo_properComplexGaussianChannel_le`,
  `InformationTheory.map_mulVec_add_properComplexGaussianMeasure`,
  `InformationTheory.properComplexGaussianMeasure_conv_properComplexGaussianMeasure`,
  `InformationTheory.comp_properComplexGaussianChannel_mulVec`,
  `InformationTheory.channelMutualInfo_properComplexGaussianChannel_mulVec`:
  additive proper complex Gaussian channel kernel, mutual information upper bound, affine and
  convolution closure, and linear-Gaussian achievability.
* `InformationTheory.toReal_klDiv_properComplexGaussianMeasure_fin_one_unit_shift`,
  `Matrix.strictConcave_log_re_det_complex_witness_finTwo`:
  concrete `Fin 1` and `Fin 2` non-vacuity and factor-of-two sanity checks.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

/-! ### 1. Hermitian Positive-Definite Realification, Determinant, Trace, and Quadratic Bridges -/

section RealifyBridges

private lemma trace_realify_eq_two_mul_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    A.realify.trace = 2 * A.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.realify_apply_inl_inl,
    Matrix.realify_apply_inr_inr, RCLike.re_to_complex, Complex.re_sum, two_mul]

/-- The determinant of a Hermitian positive-definite complex matrix has strictly positive real
part. -/
theorem PosDef.re_det_pos_complex {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) : 0 < C.det.re :=
  (Complex.pos_iff.mp hC.det_pos).1

/-- The determinant of a Hermitian positive-definite complex matrix has zero imaginary part. -/
theorem PosDef.im_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) : C.det.im = 0 :=
  (Complex.pos_iff.mp hC.det_pos).2.symm

/-- The determinant of a Hermitian positive-definite complex matrix coincides with its real part
coerced to `ℂ`. -/
theorem PosDef.det_eq_coe_re {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) : C.det = (C.det.re : ℂ) :=
  Complex.ext rfl hC.im_det_eq_zero

/-- For a Hermitian positive-definite complex matrix `C`, the determinant of its realification
`C.realify` equals `(C.det.re) ^ 2`. -/
theorem PosDef.det_realify_eq_sq_re_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    C.realify.det = C.det.re ^ 2 := by
  rw [Matrix.det_realify, RCLike.normSq_to_complex, Complex.normSq_apply, hC.im_det_eq_zero,
    mul_zero, add_zero, sq]

/-- Determinant of the split-coordinate real covariance matrix
`complexGaussianRealCovariance C = (2⁻¹ : ℝ) • C.realify` for positive-definite `C`. -/
theorem PosDef.det_complexGaussianRealCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (complexGaussianRealCovariance C).det =
      (2⁻¹ : ℝ) ^ (2 * Fintype.card ι) * C.det.re ^ 2 := by
  rw [complexGaussianRealCovariance_def, Matrix.det_smul, hC.det_realify_eq_sq_re_det,
    Fintype.card_sum, two_mul]

/-- Inverse of the split-coordinate real covariance matrix `complexGaussianRealCovariance C` for
positive-definite `C`. -/
theorem PosDef.inv_complexGaussianRealCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (complexGaussianRealCovariance C)⁻¹ = (2 : ℝ) • (C⁻¹).realify := by
  apply Matrix.inv_eq_left_inv
  rw [complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Matrix.realify_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),
    Matrix.realify_one]
  norm_num

/-- On a nonempty finite index type `ι`, every Hermitian positive-definite complex matrix `B` has
strictly positive real trace `0 < B.trace.re`. -/
theorem PosDef.re_trace_pos' {ι : Type*} [Fintype ι] [Nonempty ι] {B : Matrix ι ι ℂ}
    (hB : B.PosDef) : 0 < B.trace.re := by
  classical
  have hdiag : ∀ i : ι, 0 < (B i i).re := fun i ↦ by
    let e : ι → ℂ := Pi.single i (1 : ℂ)
    have hne : e ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by simpa [e] using congrFun h i)
    have hpos := hB.dotProduct_mulVec_pos hne
    have heval : star e ⬝ᵥ (B *ᵥ e) = B i i := by simp [e]
    rw [heval] at hpos
    exact (Complex.pos_iff.mp hpos).1
  rw [show B.trace.re = ∑ i : ι, (B i i).re by simp [Matrix.trace, Complex.re_sum]]
  exact Finset.sum_pos (fun i _ ↦ hdiag i) Finset.univ_nonempty

/-- Realified trace-product bridge: for positive-definite `C₂ : Matrix ι ι ℂ` and any
`C₁ : Matrix ι ι ℂ`, the trace of `(complexGaussianRealCovariance C₂)⁻¹ *`
`complexGaussianRealCovariance C₁` equals `2 * (C₂⁻¹ * C₁).trace.re`. -/
theorem trace_inv_complexGaussianRealCovariance_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C₁ : Matrix ι ι ℂ) {C₂ : Matrix ι ι ℂ} (hC₂ : C₂.PosDef) :
    ((complexGaussianRealCovariance C₂)⁻¹ * complexGaussianRealCovariance C₁).trace =
      2 * (C₂⁻¹ * C₁).trace.re := by
  rw [hC₂.inv_complexGaussianRealCovariance, complexGaussianRealCovariance_def,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num
  rw [← Matrix.realify_mul, trace_realify_eq_two_mul_re]

/-- Realified precision quadratic-form bridge: for positive-definite `C : Matrix ι ι ℂ` and any
vector `w : ι → ℂ`, the split-coordinate Euclidean quadratic form with
`(complexGaussianRealCovariance C)⁻¹` equals `2 * (star w ⬝ᵥ C⁻¹ *ᵥ w).re`. -/
theorem inner_complexToRealEuclidean_inv_complexGaussianRealCovariance {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι ℂ} (hC : C.PosDef) (w : ι → ℂ) :
    ⟪complexToRealEuclidean ι w,
      (complexGaussianRealCovariance C)⁻¹.toEuclideanLin (complexToRealEuclidean ι w)⟫ =
      2 * (star w ⬝ᵥ C⁻¹ *ᵥ w).re := by
  have hw : (complexToRealEuclidean ι w).ofLp =
      Sum.elim (fun i ↦ (w i).re) (fun i ↦ (w i).im) := by
    ext k
    simp [complexToRealEuclidean_apply]
  rw [hC.inv_complexGaussianRealCovariance, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial, hw]
  rw [dotProduct_comm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact congrArg (fun x : ℝ ↦ 2 * x) (Matrix.dotProduct_realify_mulVec C⁻¹ w)

end RealifyBridges

/-! ### 2. Concavity of `log C.det.re`, PSD Affine Congruence, Power Convexity, and Trace AM–GM -/

section LogDetAndAmGm

private lemma convex_posDef_complex {ι : Type*} :
    Convex ℝ {C : Matrix ι ι ℂ | C.PosDef} := by
  intro C₁ hC₁ C₂ hC₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · simp_all
  rcases hb.eq_or_lt with rfl | hb'
  · simp_all
  exact (hC₁.smul ha').add (hC₂.smul hb')

private lemma convex_posSemidef_complex {κ : Type*} :
    Convex ℝ {Q : Matrix κ κ ℂ | Q.PosSemidef} := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb _
  exact (hQ₁.smul ha).add (hQ₂.smul hb)

/-- If `A : Matrix ι ι ℂ` is positive definite and `B - A` is positive semidefinite, then `B` is
positive definite. -/
theorem PosDef.posDef_of_sub_posSemidef {ι : Type*} {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef hBA

/-- **Loewner monotonicity of the Hermitian determinant**: if `A : Matrix ι ι ℂ` is positive
definite and `B - A` is positive semidefinite, then `A.det.re ≤ B.det.re`. -/
theorem PosDef.re_det_le_re_det_of_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  have hle : A.det ≤ B.det := by
    simpa only [add_sub_cancel] using hA.posSemidef.det_le_det_add hBA
  exact (Complex.le_def.mp hle).1

/-- `C ↦ Real.log C.det.re` is strictly concave on the complex Hermitian positive-definite cone
`{C : Matrix ι ι ℂ | C.PosDef}`. -/
theorem strictConcaveOn_log_re_det_posDef_complex {ι : Type*} [Fintype ι] [DecidableEq ι] :
    StrictConcaveOn ℝ {C : Matrix ι ι ℂ | C.PosDef} (fun C ↦ Real.log C.det.re) := by
  refine ⟨convex_posDef_complex, fun C₁ hC₁ C₂ hC₂ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  have hR₁ : C₁.realify.PosDef := Matrix.posDef_realify_iff.mpr hC₁
  have hR₂ : C₂.realify.PosDef := Matrix.posDef_realify_iff.mpr hC₂
  have hRne : C₁.realify ≠ C₂.realify := fun h ↦ hne (Matrix.realify_injective h)
  have hC_comb : (a • C₁ + b • C₂).PosDef := convex_posDef_complex hC₁ hC₂ ha.le hb.le hab
  have hstrict := Matrix.strictConcaveOn_log_det_posDef.2 hR₁ hR₂ hRne ha hb hab
  dsimp only at hstrict
  have hlog : ∀ {C : Matrix ι ι ℂ} (hC : C.PosDef),
      Real.log C.realify.det = 2 * Real.log C.det.re := fun {C} hC ↦ by
    rw [hC.det_realify_eq_sq_re_det, Real.log_pow, Nat.cast_ofNat]
  rw [← Matrix.realify_smul, ← Matrix.realify_smul, ← Matrix.realify_add,
    hlog hC₁, hlog hC₂, hlog hC_comb] at hstrict
  simp only [smul_eq_mul] at hstrict ⊢
  linarith

/-- `C ↦ Real.log C.det.re` is concave on the complex Hermitian positive-definite cone
`{C : Matrix ι ι ℂ | C.PosDef}`. -/
theorem concaveOn_log_re_det_posDef_complex {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConcaveOn ℝ {C : Matrix ι ι ℂ | C.PosDef} (fun C ↦ Real.log C.det.re) :=
  strictConcaveOn_log_re_det_posDef_complex.concaveOn

/-- For any complex channel/gain matrix `H : Matrix ι κ ℂ` and Hermitian positive-semidefinite
covariance `Q : Matrix κ κ ℂ`, `1 + H * Q * Hᴴ` is Hermitian positive definite. -/
theorem PosSemidef.posDef_one_add_mul_conjTranspose {ι κ : Type*} [DecidableEq ι]
    [Fintype κ] (H : Matrix ι κ ℂ) {Q : Matrix κ κ ℂ} (hQ : Q.PosSemidef) :
    (1 + H * Q * Hᴴ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hQ.mul_mul_conjTranspose_same H)

/-- Concavity of the log-determinant information functional
`Q ↦ Real.log (1 + H * Q * Hᴴ).det.re` on the Hermitian positive-semidefinite cone
`{Q : Matrix κ κ ℂ | Q.PosSemidef}`. -/
theorem concaveOn_log_re_det_one_add_mul_conjTranspose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (H : Matrix ι κ ℂ) :
    ConcaveOn ℝ {Q : Matrix κ κ ℂ | Q.PosSemidef}
      (fun Q ↦ Real.log (1 + H * Q * Hᴴ).det.re) := by
  refine ⟨convex_posSemidef_complex, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hC₁ : (1 + H * Q₁ * Hᴴ).PosDef := hQ₁.posDef_one_add_mul_conjTranspose H
  have hC₂ : (1 + H * Q₂ * Hᴴ).PosDef := hQ₂.posDef_one_add_mul_conjTranspose H
  have haff : 1 + H * (a • Q₁ + b • Q₂) * Hᴴ =
      a • (1 + H * Q₁ * Hᴴ) + b • (1 + H * Q₂ * Hᴴ) := by
    have h1 : (1 : Matrix ι ι ℂ) = a • (1 : Matrix ι ι ℂ) + b • (1 : Matrix ι ι ℂ) := by
      rw [← add_smul, hab, one_smul]
    have hH : H * (a • Q₁ + b • Q₂) * Hᴴ =
        a • (H * Q₁ * Hᴴ) + b • (H * Q₂ * Hᴴ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
    calc 1 + H * (a • Q₁ + b • Q₂) * Hᴴ
        = (a • (1 : Matrix ι ι ℂ) + b • (1 : Matrix ι ι ℂ)) +
            (a • (H * Q₁ * Hᴴ) + b • (H * Q₂ * Hᴴ)) := by rw [← h1, hH]
      _ = a • (1 + H * Q₁ * Hᴴ) + b • (1 + H * Q₂ * Hᴴ) := by
          rw [smul_add, smul_add]
          abel
  rw [haff]
  exact concaveOn_log_re_det_posDef_complex.2 hC₁ hC₂ ha hb hab

/-- For every nonpositive exponent `p ≤ 0`, `B ↦ B.det.re ^ p` is convex on the complex Hermitian
positive-definite cone `{B : Matrix ι ι ℂ | B.PosDef}`. -/
theorem convexOn_rpow_re_det_posDef_of_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp : p ≤ 0) :
    ConvexOn ℝ {B : Matrix ι ι ℂ | B.PosDef} (fun B ↦ B.det.re ^ p) := by
  refine ⟨convex_posDef_complex, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hB : (a • B₁ + b • B₂).PosDef := convex_posDef_complex hB₁ hB₂ ha hb hab
  have hconc := concaveOn_log_re_det_posDef_complex.2 hB₁ hB₂ ha hb hab
  dsimp only at hconc
  simp only [smul_eq_mul] at hconc ⊢
  have hlin : p * Real.log (a • B₁ + b • B₂).det.re ≤
      a * (p * Real.log B₁.det.re) + b * (p * Real.log B₂.det.re) := by
    have hmul := mul_le_mul_of_nonpos_left hconc hp
    linarith
  have hexp₁ : Real.exp (p * Real.log (a • B₁ + b • B₂).det.re) ≤
      Real.exp (a * (p * Real.log B₁.det.re) + b * (p * Real.log B₂.det.re)) :=
    Real.exp_le_exp.mpr hlin
  have hexp₂ := convexOn_exp.2 (mem_univ (p * Real.log B₁.det.re))
    (mem_univ (p * Real.log B₂.det.re)) ha hb hab
  simp only [smul_eq_mul] at hexp₂
  rw [Real.rpow_def_of_pos hB.re_det_pos_complex, Real.rpow_def_of_pos hB₁.re_det_pos_complex,
    Real.rpow_def_of_pos hB₂.re_det_pos_complex]
  simpa only [mul_comm p] using hexp₁.trans hexp₂

/-- On any finite index type `ι`, `B ↦ B.det.re ^ (-(1 : ℝ) / Fintype.card ι)` is convex
on the complex Hermitian positive-definite cone `{B : Matrix ι ι ℂ | B.PosDef}`. -/
theorem convexOn_rpow_neg_inv_card_re_det_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ {B : Matrix ι ι ℂ | B.PosDef}
      (fun B ↦ B.det.re ^ (-(1 : ℝ) / (Fintype.card ι : ℝ))) :=
  convexOn_rpow_re_det_posDef_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- **Hermitian trace–determinant AM–GM inequality**: for any positive-definite complex matrix
`B : Matrix ι ι ℂ` on a nonempty finite index type `ι`,
`(Fintype.card ι : ℝ) / B.trace.re ≤ B.det.re ^ (-(1 : ℝ) / Fintype.card ι)`. -/
theorem PosDef.card_div_re_trace_le_rpow_neg_inv_card_re_det {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    (Fintype.card ι : ℝ) / B.trace.re ≤ B.det.re ^ (-(1 : ℝ) / (Fintype.card ι : ℝ)) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have htr : 0 < B.trace.re := hB.re_trace_pos'
  have hdet : 0 < B.det.re := hB.re_det_pos_complex
  set c : ℝ := n / B.trace.re
  have hc : 0 < c := div_pos hn htr
  set M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := c • B.realify
  have hM : M.PosDef := (Matrix.posDef_realify_iff.mpr hB).smul hc
  have hM_tr : M.trace - (Fintype.card (ι ⊕ ι) : ℝ) = 0 := by
    rw [Matrix.trace_smul, trace_realify_eq_two_mul_re, smul_eq_mul, Fintype.card_sum,
      Nat.cast_add]
    dsimp only [c, n]
    field_simp [htr.ne']
    ring
  have hbound : Real.log M.det ≤ 0 := by
    have h := Matrix.log_det_le_trace_sub_card hM
    rwa [hM_tr] at h
  have hM_log : Real.log M.det = 2 * n * Real.log c + 2 * Real.log B.det.re := by
    rw [show M.det = c ^ Fintype.card (ι ⊕ ι) * B.det.re ^ 2 by
      rw [Matrix.det_smul, hB.det_realify_eq_sq_re_det],
      Real.log_mul (pow_pos hc _).ne' (sq_pos_of_pos hdet).ne',
      Real.log_pow, Real.log_pow, Fintype.card_sum, Nat.cast_add, Nat.cast_ofNat]
    dsimp only [n]
    ring
  rw [hM_log] at hbound
  have hlog_le : Real.log c ≤ Real.log B.det.re * (-(1 : ℝ) / n) := by
    rw [show Real.log B.det.re * (-(1 : ℝ) / n) = -Real.log B.det.re / n by ring,
      le_div_iff₀ hn]
    linarith
  rw [← Real.exp_log hc, Real.rpow_def_of_pos hdet]
  exact Real.exp_le_exp.mpr hlog_le

end LogDetAndAmGm

end Matrix

namespace InformationTheory

/-! ### 3. Closed-Form Kullback–Leibler Divergence of Proper Complex Gaussians -/

section ProperComplexKL

private lemma klDiv_map_measurableEquiv_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h2 := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
    Measure.map_id, Measure.map_id] at h2

/-- Split-coordinate bridge for proper complex Gaussian relative entropy: `klDiv` between two
proper complex Gaussian laws on `ι → ℂ` equals `klDiv` between their realified
`multivariateGaussian` laws on `EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem klDiv_properComplexGaussianMeasure_eq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) :
    klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂) =
      klDiv
        (multivariateGaussian (complexToRealEuclidean ι m₁)
          (complexGaussianRealCovariance C₁))
        (multivariateGaussian (complexToRealEuclidean ι m₂)
          (complexGaussianRealCovariance C₂)) := by
  let e : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) :=
    (complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv
  have he : (e : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) = complexToRealEuclidean ι := rfl
  rw [← klDiv_map_measurableEquiv_aux _ _ e, he,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_complexToRealEuclidean_properComplexGaussianMeasure]

/-- Relative entropy between two nondegenerate proper complex Gaussian laws (`C₁.PosDef`,
`C₂.PosDef`) is finite. -/
theorem klDiv_properComplexGaussianMeasure_ne_top' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : ι → ℂ} {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂) ≠ ∞ := by
  rw [klDiv_properComplexGaussianMeasure_eq_multivariateGaussian]
  exact klDiv_multivariateGaussian_ne_top
    ((posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁)
    ((posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂)

/-- **Closed-form real-valued Kullback–Leibler divergence of proper complex Gaussians**:
for `m₁ m₂ : ι → ℂ` and Hermitian positive-definite `C₁ C₂ : Matrix ι ι ℂ`,
`(klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂)).toReal` equals
`(C₂⁻¹ * C₁).trace.re + (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re - card ι +`
`log (C₂.det.re / C₁.det.re)`. -/
theorem toReal_klDiv_properComplexGaussianMeasure' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    (klDiv (properComplexGaussianMeasure m₁ C₁)
        (properComplexGaussianMeasure m₂ C₂)).toReal =
      (C₂⁻¹ * C₁).trace.re + (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re -
        (Fintype.card ι : ℝ) + Real.log (C₂.det.re / C₁.det.re) := by
  have hR₁ : (complexGaussianRealCovariance C₁).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₁).mpr hC₁
  have hR₂ : (complexGaussianRealCovariance C₂).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₂).mpr hC₂
  have hpow : ((2⁻¹ : ℝ) ^ (2 * Fintype.card ι)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdet_div : (complexGaussianRealCovariance C₂).det /
      (complexGaussianRealCovariance C₁).det = (C₂.det.re / C₁.det.re) ^ 2 := by
    rw [hC₂.det_complexGaussianRealCovariance, hC₁.det_complexGaussianRealCovariance,
      mul_div_mul_left _ _ hpow, div_pow]
  have hsub : complexToRealEuclidean ι m₂ - complexToRealEuclidean ι m₁ =
      complexToRealEuclidean ι (m₂ - m₁) := (map_sub (complexToRealEuclidean ι) m₂ m₁).symm
  rw [klDiv_properComplexGaussianMeasure_eq_multivariateGaussian,
    toReal_klDiv_multivariateGaussian _ _ hR₁ hR₂, hdet_div, Real.log_pow, Nat.cast_ofNat,
    Fintype.card_sum, Nat.cast_add, Matrix.trace_inv_complexGaussianRealCovariance_mul C₁ hC₂,
    hsub, Matrix.inner_complexToRealEuclidean_inv_complexGaussianRealCovariance hC₂ (m₂ - m₁)]
  ring

/-- **Extended-nonnegative closed-form Kullback–Leibler divergence of proper complex Gaussians**. -/
private theorem klDiv_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    klDiv (properComplexGaussianMeasure m₁ C₁) (properComplexGaussianMeasure m₂ C₂) =
      ENNReal.ofReal ((C₂⁻¹ * C₁).trace.re +
        (star (m₂ - m₁) ⬝ᵥ C₂⁻¹ *ᵥ (m₂ - m₁)).re - (Fintype.card ι : ℝ) +
        Real.log (C₂.det.re / C₁.det.re)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_properComplexGaussianMeasure_ne_top' hC₁ hC₂),
    toReal_klDiv_properComplexGaussianMeasure' m₁ m₂ hC₁ hC₂]

/-- Equal-covariance specialization of proper complex Gaussian relative entropy: all factors of
`2⁻¹` cancel, leaving the Hermitian Mahalanobis form `(star (m₂ - m₁) ⬝ᵥ C⁻¹ *ᵥ (m₂ - m₁)).re`. -/
theorem toReal_klDiv_properComplexGaussianMeasure_same_cov {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (klDiv (properComplexGaussianMeasure m₁ C)
        (properComplexGaussianMeasure m₂ C)).toReal =
      (star (m₂ - m₁) ⬝ᵥ C⁻¹ *ᵥ (m₂ - m₁)).re := by
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  rw [toReal_klDiv_properComplexGaussianMeasure' m₁ m₂ hC hC, hinv, Matrix.trace_one,
    Complex.natCast_re, div_self hC.re_det_pos_complex.ne', Real.log_one]
  ring

/-- Equal-mean specialization of proper complex Gaussian relative entropy. -/
private theorem toReal_klDiv_properComplexGaussianMeasure_same_mean {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    (klDiv (properComplexGaussianMeasure m C₁)
        (properComplexGaussianMeasure m C₂)).toReal =
      (C₂⁻¹ * C₁).trace.re - (Fintype.card ι : ℝ) + Real.log (C₂.det.re / C₁.det.re) := by
  rw [toReal_klDiv_properComplexGaussianMeasure' m m hC₁ hC₂, sub_self, star_zero, zero_dotProduct,
    Complex.zero_re, add_zero]

end ProperComplexKL

/-! ### 4. Differential Entropy, Maximum Entropy, and Additive Complex Gaussian Channels -/

section MomentsAndEntropy

private lemma integrable_sum_finset {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset β) {g : β → α → E}
    (hg : ∀ b ∈ s, Integrable (g b) μ) :
    Integrable (fun a ↦ ∑ b ∈ s, g b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    exact (hg b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset β) {g : β → α → E}
    (hg : ∀ b ∈ s, Integrable (g b) μ) :
    ∫ a, (∑ b ∈ s, g b a) ∂μ = ∑ b ∈ s, ∫ a, g b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    rw [integral_add (f := g b₀) (hg b₀ (Finset.mem_insert_self b₀ s))
      (integrable_sum_finset s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma memLp_sum_finset {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} (s : Finset β) {g : β → α → E}
    (hg : ∀ b ∈ s, MemLp (g b) p μ) :
    MemLp (fun a ↦ ∑ b ∈ s, g b a) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    exact (hg b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma star_integral_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : Integrable g μ) :
    star (∫ a, g a ∂μ) = ∫ a, star (g a) ∂μ := by
  have hg_star : Integrable (fun a ↦ (starRingEnd ℂ) (g a)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, ← RCLike.re_eq_complex_re, ← integral_re hg,
      ← integral_re hg_star]
    simp [RCLike.re_to_complex]
  · rw [Complex.star_def, Complex.conj_im, ← RCLike.im_eq_complex_im, ← integral_im hg,
      ← integral_neg, ← integral_im hg_star]
    simp [RCLike.im_to_complex]

private lemma integrable_sub_mul_conj_of_memLp_two {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ι → ℂ}
    (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) (c : ι → ℂ) (i j : ι) :
    Integrable (fun a ↦ (f a i - c i) * star (f a j - c j)) μ := by
  have hi : MemLp (fun a ↦ f a i - c i) 2 μ := (hf i).sub (memLp_const (c i))
  have hj : MemLp (fun a ↦ star (f a j - c j)) 2 μ :=
    ((hf j).sub (memLp_const (c j))).star
  exact hj.integrable_mul hi |>.congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma integrable_dotProduct_mulVec_sub_of_memLp_two {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ι → ℂ}
    (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) (B : Matrix ι ι ℂ) (c : ι → ℂ) :
    Integrable (fun a ↦ star (c - f a) ⬝ᵥ B *ᵥ (c - f a)) μ := by
  have heq : (fun a ↦ star (c - f a) ⬝ᵥ B *ᵥ (c - f a)) =
      fun a ↦ ∑ i : ι, ∑ j : ι, B i j * ((f a j - c j) * star (f a i - c i)) := by
    ext a
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum, Pi.star_apply,
      Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : c i - f a i = -(f a i - c i) := by ring
    have h2 : c j - f a j = -(f a j - c j) := by ring
    rw [h1, h2, star_neg]
    ring
  rw [heq]
  exact integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
    (integrable_sub_mul_conj_of_memLp_two hf c j i).const_mul (B i j)

private lemma integrable_re_dotProduct_mulVec_sub_of_memLp_two {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ι → ℂ}
    (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) (B : Matrix ι ι ℂ) (c : ι → ℂ) :
    Integrable (fun a ↦ (star (c - f a) ⬝ᵥ B *ᵥ (c - f a)).re) μ :=
  Complex.reCLM.integrable_comp (integrable_dotProduct_mulVec_sub_of_memLp_two hf B c)

private lemma integral_re_dotProduct_mulVec_sub_eq {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ι → ℂ}
    (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) {m_f : ι → ℂ} {cov_f : Matrix ι ι ℂ}
    (hm : ∫ a, f a ∂μ = m_f)
    (hcov : ∀ i j, ∫ a, (f a i - m_f i) * star (f a j - m_f j) ∂μ = cov_f i j)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (c : ι → ℂ) :
    ∫ a, (star (c - f a) ⬝ᵥ B *ᵥ (c - f a)).re ∂μ =
      (B * cov_f).trace.re + (star (c - m_f) ⬝ᵥ B *ᵥ (c - m_f)).re := by
  have hint_coord : ∀ i, Integrable (fun a ↦ f a i) μ := fun i ↦ (hf i).integrable one_le_two
  have hmean_i : ∀ i, ∫ a, f a i ∂μ = m_f i := fun i ↦ by
    rw [← hm, MeasureTheory.eval_integral hint_coord i]
  have hsub0 : ∀ i, ∫ a, (f a i - m_f i) ∂μ = 0 := fun i ↦ by
    rw [integral_sub (f := fun a ↦ f a i) (hint_coord i) (integrable_const _), hmean_i i,
      integral_const, probReal_univ, one_smul, sub_self]
  have hcent : ∫ a, (star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)).re ∂μ = (B * cov_f).trace.re := by
    have hint_c := integrable_dotProduct_mulVec_sub_of_memLp_two hf B m_f
    have hre : ∫ a, (star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)).re ∂μ =
        (∫ a, star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a) ∂μ).re := by
      simpa only [RCLike.re_to_complex] using integral_re hint_c
    rw [hre]
    congr 1
    have heq : (fun a ↦ star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)) =
        fun a ↦ ∑ i : ι, ∑ j : ι, B i j * ((f a j - m_f j) * star (f a i - m_f i)) := by
      ext a
      simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum, Pi.star_apply,
        Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : m_f i - f a i = -(f a i - m_f i) := by ring
      have h2 : m_f j - f a j = -(f a j - m_f j) := by ring
      rw [h1, h2, star_neg]
      ring
    rw [heq, integral_sum_finset Finset.univ
      (g := fun i a ↦ ∑ j : ι, B i j * ((f a j - m_f j) * star (f a i - m_f i)))
      (fun i _ ↦ integrable_sum_finset Finset.univ
        (g := fun j a ↦ B i j * ((f a j - m_f j) * star (f a i - m_f i)))
        fun j _ ↦ (integrable_sub_mul_conj_of_memLp_two hf m_f j i).const_mul (B i j)),
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset Finset.univ
      (g := fun j a ↦ B i j * ((f a j - m_f j) * star (f a i - m_f i)))
      (fun j _ ↦ (integrable_sub_mul_conj_of_memLp_two hf m_f j i).const_mul (B i j)),
      Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hcov j i]
  set d : ι → ℂ := c - m_f
  have hlin_term : ∀ i j : ι,
      Integrable (fun a ↦ (star (d i) * B i j) * -(f a j - m_f j)) μ :=
    fun i j ↦ (((hint_coord j).sub (integrable_const _)).neg).const_mul _
  have hlin_eq : (fun a ↦ star d ⬝ᵥ B *ᵥ (m_f - f a)) =
      fun a ↦ ∑ i : ι, ∑ j : ι, (star (d i) * B i j) * -(f a j - m_f j) := by
    ext a
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum, Pi.star_apply,
      Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlin_int : Integrable (fun a ↦ star d ⬝ᵥ B *ᵥ (m_f - f a)) μ := by
    rw [hlin_eq]
    exact integrable_sum_finset Finset.univ
      (g := fun i a ↦ ∑ j : ι, (star (d i) * B i j) * -(f a j - m_f j))
      fun i _ ↦ integrable_sum_finset Finset.univ
        (g := fun j a ↦ (star (d i) * B i j) * -(f a j - m_f j)) fun j _ ↦ hlin_term i j
  have hcross_int : Integrable (fun a ↦ 2 * (star d ⬝ᵥ B *ᵥ (m_f - f a)).re) μ :=
    (Complex.reCLM.integrable_comp hlin_int).const_mul 2
  have hcross0 : ∫ a, 2 * (star d ⬝ᵥ B *ᵥ (m_f - f a)).re ∂μ = 0 := by
    have h0 : ∫ a, star d ⬝ᵥ B *ᵥ (m_f - f a) ∂μ = 0 := by
      rw [hlin_eq, integral_sum_finset Finset.univ
        (g := fun i a ↦ ∑ j : ι, (star (d i) * B i j) * -(f a j - m_f j))
        (fun i _ ↦ integrable_sum_finset Finset.univ
          (g := fun j a ↦ (star (d i) * B i j) * -(f a j - m_f j)) fun j _ ↦ hlin_term i j)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_sum_finset Finset.univ
        (g := fun j a ↦ (star (d i) * B i j) * -(f a j - m_f j))
        (fun j _ ↦ hlin_term i j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, integral_neg, hsub0 j, neg_zero, mul_zero]
    have hre0 : ∫ a, (star d ⬝ᵥ B *ᵥ (m_f - f a)).re ∂μ =
        (∫ a, star d ⬝ᵥ B *ᵥ (m_f - f a) ∂μ).re := by
      simpa only [RCLike.re_to_complex] using integral_re hlin_int
    rw [integral_const_mul, hre0, h0, Complex.zero_re, mul_zero]
  have hpt : ∀ a : α, (star (c - f a) ⬝ᵥ B *ᵥ (c - f a)).re =
      ((star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)).re + 2 * (star d ⬝ᵥ B *ᵥ (m_f - f a)).re) +
        (star d ⬝ᵥ B *ᵥ d).re := fun a ↦ by
    set u : ι → ℂ := m_f - f a
    have hsplit : c - f a = u + d := by
      ext i
      simp [u, d]
    have hconj : star u ⬝ᵥ B *ᵥ d = star (star d ⬝ᵥ B *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hBij : star (B i j) = B j i := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB j) i
      rw [hBij]
      ring
    rw [hsplit, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hconj]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hquad_int := integrable_re_dotProduct_mulVec_sub_of_memLp_two hf B m_f
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun a ↦ (star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)).re +
      2 * (star d ⬝ᵥ B *ᵥ (m_f - f a)).re) (hquad_int.add hcross_int) (integrable_const _),
    integral_add (f := fun a ↦ (star (m_f - f a) ⬝ᵥ B *ᵥ (m_f - f a)).re) hquad_int hcross_int,
    hcent, hcross0, add_zero, integral_const, probReal_univ, one_smul]

private lemma tilted_volume_eq_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₀ : ι → ℂ) {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosDef) :
    let f : (ι → ℂ) → ℝ := fun z ↦ -(star (z - m₀) ⬝ᵥ C₀⁻¹ *ᵥ (z - m₀)).re
    Integrable (fun z ↦ Real.exp (f z)) (volume : Measure (ι → ℂ)) ∧
      (∫ z, Real.exp (f z) ∂(volume : Measure (ι → ℂ))) =
        π ^ Fintype.card ι * C₀.det.re ∧
      (volume : Measure (ι → ℂ)).tilted f = properComplexGaussianMeasure m₀ C₀ := by
  intro f
  set Z : ℝ := π ^ Fintype.card ι * C₀.det.re
  have hZ_pos : 0 < Z := mul_pos (pow_pos Real.pi_pos _) hC₀.re_det_pos_complex
  have hexp_eq : (fun z : ι → ℂ ↦ Real.exp (f z)) =
      fun z ↦ Z * properComplexGaussianPDFReal m₀ C₀ z := by
    ext z
    rw [properComplexGaussianPDFReal_of_posDef m₀ z hC₀, mul_div_cancel₀ _ hZ_pos.ne']
  have hint_exp : Integrable (fun z ↦ Real.exp (f z)) volume := by
    rw [hexp_eq]
    exact (integrable_properComplexGaussianPDFReal m₀ C₀).const_mul Z
  have hZ_int : ∫ z, Real.exp (f z) ∂(volume : Measure (ι → ℂ)) = Z := by
    rw [hexp_eq, integral_const_mul, integral_properComplexGaussianPDFReal_eq_one m₀ hC₀, mul_one]
  refine ⟨hint_exp, hZ_int, ?_⟩
  rw [Measure.tilted, hZ_int, properComplexGaussianMeasure_eq_withDensity m₀ hC₀,
    properComplexGaussianPDF_eq_ofReal]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [properComplexGaussianPDFReal_of_posDef m₀ z hC₀, div_eq_inv_mul]

private lemma klDiv_properComplexGaussianMeasure_eq_neg_relDiffEntropy_add {ι : Type*}
    [Fintype ι] [DecidableEq ι] {P : Measure (ι → ℂ)} [IsProbabilityMeasure P]
    (hP : ∀ i, MemLp (fun z ↦ z i) 2 P) {μ : ι → ℂ} {S : Matrix ι ι ℂ}
    (hμ : ∫ z, z ∂P = μ)
    (hS : ∀ i j, ∫ z, (z i - μ i) * star (z j - μ j) ∂P = S i j)
    (m₀ : ι → ℂ) {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosDef) :
    (klDiv P (properComplexGaussianMeasure m₀ C₀) : EReal) =
      -relDiffEntropy (volume : Measure (ι → ℂ)) P +
        ((((C₀⁻¹ * S).trace.re + (star (m₀ - μ) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - μ)).re +
          (Fintype.card ι : ℝ) * Real.log π + Real.log C₀.det.re) : ℝ) : EReal) := by
  set f : (ι → ℂ) → ℝ := fun z ↦ -(star (z - m₀) ⬝ᵥ C₀⁻¹ *ᵥ (z - m₀)).re
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_eq_properComplexGaussianMeasure m₀ hC₀
  have hf_eq : f = fun z ↦ -(star (m₀ - z) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - z)).re := by
    ext z
    have hsub : z - m₀ = -(m₀ - z) := by abel
    rw [show f z = -(star (z - m₀) ⬝ᵥ C₀⁻¹ *ᵥ (z - m₀)).re from rfl, hsub, star_neg,
      Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hfP : Integrable f P := by
    rw [hf_eq]
    exact (integrable_re_dotProduct_mulVec_sub_of_memLp_two hP C₀⁻¹ m₀).neg
  have hint_f : ∫ z, f z ∂P =
      -((C₀⁻¹ * S).trace.re + (star (m₀ - μ) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - μ)).re) := by
    rw [hf_eq, integral_neg, integral_re_dotProduct_mulVec_sub_eq hP hμ hS hC₀.inv.isHermitian m₀]
  have hlogZ : Real.log (π ^ Fintype.card ι * C₀.det.re) =
      (Fintype.card ι : ℝ) * Real.log π + Real.log C₀.det.re := by
    rw [Real.log_mul (pow_pos Real.pi_pos _).ne' hC₀.re_det_pos_complex.ne', Real.log_pow]
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (ι → ℂ))) (μ := P) hf_exp hfP
  rw [htilt, hZ, hlogZ, hint_f, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [relDiffEntropy_def, neg_neg, hbridge]
  congr 2
  ring

private lemma log_pi_mul_exp_one (n : ℝ) :
    n + n * Real.log π = n * Real.log (π * Real.exp 1) := by
  rw [Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma re_trace_inv_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C₀ D : Matrix ι ι ℂ} (hC₀ : C₀.PosDef) (hD : D.PosSemidef) :
    0 ≤ (C₀⁻¹ * D).trace.re := by
  classical
  have hroot : (CFC.sqrt D).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have hM : (CFC.sqrt D * C₀⁻¹ * CFC.sqrt D).PosSemidef := by
    simpa only [hroot.eq] using hC₀.posSemidef.inv.mul_mul_conjTranspose_same (CFC.sqrt D)
  rw [← hD.trace_sqrt_mul_mul_sqrt C₀⁻¹]
  rw [show (CFC.sqrt D * C₀⁻¹ * CFC.sqrt D).trace.re =
      ∑ i : ι, ((CFC.sqrt D * C₀⁻¹ * CFC.sqrt D) i i).re by
    simp [Matrix.trace, Complex.re_sum]]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let e : ι → ℂ := Pi.single i (1 : ℂ)
  have hnn := hM.dotProduct_mulVec_nonneg e
  have heval : star e ⬝ᵥ ((CFC.sqrt D * C₀⁻¹ * CFC.sqrt D) *ᵥ e) =
      (CFC.sqrt D * C₀⁻¹ * CFC.sqrt D) i i := by simp [e]
  rw [heval] at hnn
  exact (Complex.le_def.mp hnn).1

/-- **Second-moment expectation of the log proper complex Gaussian density**: for any Borel
probability measure `P` on `ι → ℂ` with finite coordinatewise second moments, mean `μ`, and
complex covariance matrix `S` (`S i j = ∫ z, (z i - μ i) * star (z j - μ j) ∂P`), and any
positive-definite `C₀ : Matrix ι ι ℂ`, the expectation of
`log (properComplexGaussianPDFReal m₀ C₀ z)` under `P` equals
`-((C₀⁻¹ * S).trace.re + (star (m₀ - μ) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - μ)).re + card ι * log π +`
`log C₀.det.re)`. -/
theorem integral_log_properComplexGaussianPDFReal_of_memLp_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (ι → ℂ)} [IsProbabilityMeasure P]
    (hP : ∀ i, MemLp (fun z ↦ z i) 2 P) {μ : ι → ℂ} {S : Matrix ι ι ℂ}
    (hμ : ∫ z, z ∂P = μ)
    (hS : ∀ i j, ∫ z, (z i - μ i) * star (z j - μ j) ∂P = S i j)
    (m₀ : ι → ℂ) {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosDef) :
    ∫ z, Real.log (properComplexGaussianPDFReal m₀ C₀ z) ∂P =
      -((C₀⁻¹ * S).trace.re + (star (m₀ - μ) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - μ)).re +
        (Fintype.card ι : ℝ) * Real.log π + Real.log C₀.det.re) := by
  have hZ_pos : 0 < π ^ Fintype.card ι * C₀.det.re :=
    mul_pos (pow_pos Real.pi_pos _) hC₀.re_det_pos_complex
  have hlogZ : Real.log (π ^ Fintype.card ι * C₀.det.re) =
      (Fintype.card ι : ℝ) * Real.log π + Real.log C₀.det.re := by
    rw [Real.log_mul (pow_pos Real.pi_pos _).ne' hC₀.re_det_pos_complex.ne', Real.log_pow]
  have hpt : ∀ z : ι → ℂ, Real.log (properComplexGaussianPDFReal m₀ C₀ z) =
      -(star (m₀ - z) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - z)).re -
        ((Fintype.card ι : ℝ) * Real.log π + Real.log C₀.det.re) := fun z ↦ by
    have hsub : z - m₀ = -(m₀ - z) := by abel
    rw [properComplexGaussianPDFReal_of_posDef m₀ z hC₀,
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, hlogZ, hsub, star_neg,
      Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hquad_int := integrable_re_dotProduct_mulVec_sub_of_memLp_two hP C₀⁻¹ m₀
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (f := fun z ↦ -(star (m₀ - z) ⬝ᵥ C₀⁻¹ *ᵥ (m₀ - z)).re) hquad_int.neg
      (integrable_const _),
    integral_neg, integral_re_dotProduct_mulVec_sub_eq hP hμ hS hC₀.inv.isHermitian m₀,
    integral_const, probReal_univ, one_smul]
  ring

/-- **Expected log-density of a proper complex Gaussian**: for `C.PosDef`,
`∫ z, log (properComplexGaussianPDFReal m C z) ∂(properComplexGaussianMeasure m C) =`
`-(card ι * log (π * exp 1) + log C.det.re)`. -/
theorem integral_log_properComplexGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    ∫ z, Real.log (properComplexGaussianPDFReal m C z) ∂properComplexGaussianMeasure m C =
      -((Fintype.card ι : ℝ) * Real.log (π * Real.exp 1) + Real.log C.det.re) := by
  have hmem : ∀ i, MemLp (fun z ↦ z i) 2 (properComplexGaussianMeasure m C) := fun i ↦
    memLp_apply_properComplexGaussianMeasure m C i 2 (by norm_num)
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  rw [integral_log_properComplexGaussianPDFReal_of_memLp_two hmem
    (integral_id_properComplexGaussianMeasure m C)
    (integral_mul_conj_sub_properComplexGaussianMeasure m hC.posSemidef) m hC,
    hinv, Matrix.trace_one, Complex.natCast_re, sub_self, star_zero, zero_dotProduct,
    Complex.zero_re, add_zero, log_pi_mul_exp_one]

/-- **Closed-form differential entropy of a proper complex Gaussian**: for `C.PosDef`,
`relDiffEntropy volume (properComplexGaussianMeasure m C) =`
`card ι * log (π * exp 1) + log C.det.re`. -/
theorem relDiffEntropy_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m C) =
      (((Fintype.card ι : ℝ) * Real.log (π * Real.exp 1) + Real.log C.det.re : ℝ) : EReal) := by
  have hmem : ∀ i, MemLp (fun z ↦ z i) 2 (properComplexGaussianMeasure m C) := fun i ↦
    memLp_apply_properComplexGaussianMeasure m C i 2 (by norm_num)
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have hbridge := klDiv_properComplexGaussianMeasure_eq_neg_relDiffEntropy_add hmem
    (integral_id_properComplexGaussianMeasure m C)
    (integral_mul_conj_sub_properComplexGaussianMeasure m hC.posSemidef) m hC
  rw [klDiv_self, EReal.coe_ennreal_zero, hinv, Matrix.trace_one, Complex.natCast_re, sub_self,
    star_zero, zero_dotProduct, Complex.zero_re, add_zero, log_pi_mul_exp_one] at hbridge
  simpa [EReal.neg_sub_coe] using
    (congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)).symm

/-- **Proper complex Gaussian Pythagorean differential-entropy identity**: for any Borel
probability measure `P` on `ι → ℂ` with finite coordinatewise second moments, mean `m`, and
positive-definite complex covariance matrix `S`,
`relDiffEntropy volume P = relDiffEntropy volume (properComplexGaussianMeasure m S) -`
`klDiv P (properComplexGaussianMeasure m S)`. -/
theorem relDiffEntropy_eq_properComplexGaussianMeasure_sub_klDiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (ι → ℂ)} [IsProbabilityMeasure P]
    (hP : ∀ i, MemLp (fun z ↦ z i) 2 P) {m : ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef)
    (hm : ∫ z, z ∂P = m)
    (hcov : ∀ i j, ∫ z, (z i - m i) * star (z j - m j) ∂P = S i j) :
    relDiffEntropy (volume : Measure (ι → ℂ)) P =
      relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m S) -
        (klDiv P (properComplexGaussianMeasure m S) : EReal) := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hbridge := klDiv_properComplexGaussianMeasure_eq_neg_relDiffEntropy_add hP hm hcov m hS
  rw [hinv, Matrix.trace_one, Complex.natCast_re, sub_self, star_zero, zero_dotProduct,
    Complex.zero_re, add_zero, log_pi_mul_exp_one] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rw [EReal.neg_sub_coe, neg_neg, eq_comm] at hneg
  rwa [relDiffEntropy_properComplexGaussianMeasure m hS]

/-- **Maximum-differential-entropy optimality of proper complex Gaussians** among laws with
matching mean `m` and positive-definite covariance `S`. -/
theorem relDiffEntropy_le_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → ℂ)} [IsProbabilityMeasure P] (hP : ∀ i, MemLp (fun z ↦ z i) 2 P)
    {m : ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef) (hm : ∫ z, z ∂P = m)
    (hcov : ∀ i j, ∫ z, (z i - m i) * star (z j - m j) ∂P = S i j) :
    relDiffEntropy (volume : Measure (ι → ℂ)) P ≤
      relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m S) := by
  rw [relDiffEntropy_eq_properComplexGaussianMeasure_sub_klDiv hP hS hm hcov]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- **Rigidity in proper complex Gaussian maximum-entropy optimality**: among Borel probability
measures `P` on `ι → ℂ` with finite coordinatewise second moments, mean `m`, and
positive-definite covariance `S`, differential entropy achieves the Gaussian upper bound if and
only if `P = properComplexGaussianMeasure m S`. -/
theorem relDiffEntropy_eq_properComplexGaussianMeasure_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (ι → ℂ)} [IsProbabilityMeasure P]
    (hP : ∀ i, MemLp (fun z ↦ z i) 2 P) {m : ι → ℂ} {S : Matrix ι ι ℂ} (hS : S.PosDef)
    (hm : ∫ z, z ∂P = m)
    (hcov : ∀ i j, ∫ z, (z i - m i) * star (z j - m j) ∂P = S i j) :
    relDiffEntropy (volume : Measure (ι → ℂ)) P =
        relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m S) ↔
      P = properComplexGaussianMeasure m S := by
  refine ⟨fun heq ↦ ?_, fun hP_eq ↦ by rw [hP_eq]⟩
  rw [relDiffEntropy_eq_properComplexGaussianMeasure_sub_klDiv hP hS hm hcov,
    relDiffEntropy_properComplexGaussianMeasure m hS] at heq
  set c : ℝ := (Fintype.card ι : ℝ) * Real.log (π * Real.exp 1) + Real.log S.det.re
  set D : ℝ≥0∞ := klDiv P (properComplexGaussianMeasure m S)
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, EReal.coe_ennreal_top, EReal.sub_top] at heq
    exact absurd heq (EReal.bot_lt_coe c).ne
  · rw [← EReal.coe_ennreal_toReal hD, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    have h0 : D = 0 := by
      rw [← ENNReal.ofReal_toReal hD, show D.toReal = 0 by linarith, ENNReal.ofReal_zero]
    exact klDiv_eq_zero_iff.mp h0

/-- **Maximum-differential-entropy bound under a Loewner covariance constraint**: for any Borel
probability measure `P` on `ι → ℂ` with finite coordinatewise second moments, mean `m`, and
complex covariance `S` (not necessarily nonsingular), if `C₀.PosDef` and `(C₀ - S).PosSemidef`,
then `relDiffEntropy volume P ≤ relDiffEntropy volume (properComplexGaussianMeasure m₀ C₀)` for
every `m₀ : ι → ℂ`. -/
theorem relDiffEntropy_le_of_posSemidef_sub_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → ℂ)} [IsProbabilityMeasure P] (hP : ∀ i, MemLp (fun z ↦ z i) 2 P)
    {m : ι → ℂ} {S C₀ : Matrix ι ι ℂ} (hm : ∫ z, z ∂P = m)
    (hcov : ∀ i j, ∫ z, (z i - m i) * star (z j - m j) ∂P = S i j)
    (hC₀ : C₀.PosDef) (hSC₀ : (C₀ - S).PosSemidef) (m₀ : ι → ℂ) :
    relDiffEntropy (volume : Measure (ι → ℂ)) P ≤
      relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m₀ C₀) := by
  have hbridge := klDiv_properComplexGaussianMeasure_eq_neg_relDiffEntropy_add hP hm hcov m hC₀
  rw [sub_self, star_zero, zero_dotProduct, Complex.zero_re, add_zero] at hbridge
  have hneg := congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)
  rw [EReal.neg_sub_coe, neg_neg, eq_comm] at hneg
  have htr_le : (C₀⁻¹ * S).trace.re ≤ (Fintype.card ι : ℝ) := by
    have hnn := re_trace_inv_mul_posSemidef_nonneg hC₀ hSC₀
    have hinv : C₀⁻¹ * C₀ = 1 :=
      Matrix.nonsing_inv_mul C₀ (isUnit_iff_ne_zero.mpr hC₀.det_pos.ne')
    have hsub : (C₀⁻¹ * (C₀ - S)).trace.re = (Fintype.card ι : ℝ) - (C₀⁻¹ * S).trace.re := by
      rw [mul_sub, hinv, Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re]
    linarith
  rw [hneg, relDiffEntropy_properComplexGaussianMeasure m₀ hC₀]
  refine (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).trans ?_
  rw [EReal.coe_le_coe_iff, ← log_pi_mul_exp_one (Fintype.card ι : ℝ)]
  linarith

end MomentsAndEntropy

section ProperComplexChannel

/-- Every empirical/Bochner second-moment matrix `cov_f i j = ∫ a, (f a i - c i) *`
`star (f a j - c j) ∂μ` of a coordinatewise `L²(μ)` complex random family `f : α → ι → ℂ` is
Hermitian positive semidefinite. -/
theorem posSemidef_integral_sub_mul_conj {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ι → ℂ}
    (hf : ∀ i, MemLp (fun a ↦ f a i) 2 μ) (c : ι → ℂ) {cov_f : Matrix ι ι ℂ}
    (hcov : ∀ i j, ∫ a, (f a i - c i) * star (f a j - c j) ∂μ = cov_f i j) :
    cov_f.PosSemidef := by
  have hHerm : cov_f.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, ← hcov j i, ← hcov i j,
      star_integral_complex (integrable_sub_mul_conj_of_memLp_two hf c j i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only
    rw [star_mul', star_star, mul_comm]
  refine ⟨hHerm, fun v ↦ ?_⟩
  have hterm : ∀ i j : ι,
      Integrable (fun a ↦ (star (v i) * v j) * ((f a i - c i) * star (f a j - c j))) μ :=
    fun i j ↦ (integrable_sub_mul_conj_of_memLp_two hf c i j).const_mul _
  have hpt :
      (fun a ↦ ((Complex.normSq (∑ i ∈ v.support, star (v i) * (f a i - c i)) : ℝ) : ℂ)) =
        fun a ↦ ∑ i ∈ v.support, ∑ j ∈ v.support,
          (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)) := by
    ext a
    rw [← Complex.mul_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, ← Complex.star_def, star_star]
    ring
  have hint_norm :
      Integrable
        (fun a ↦ ((Complex.normSq (∑ i ∈ v.support, star (v i) * (f a i - c i)) : ℝ) : ℂ)) μ := by
    rw [hpt]
    exact integrable_sum_finset v.support
      (g := fun i a ↦ ∑ j ∈ v.support,
        (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)))
      fun i _ ↦ integrable_sum_finset v.support
        (g := fun j a ↦ (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)))
        fun j _ ↦ hterm i j
  have heq : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * cov_f i j * xj) =
      ∫ a, ((Complex.normSq (∑ i ∈ v.support, star (v i) * (f a i - c i)) : ℝ) : ℂ) ∂μ := by
    rw [hpt, integral_sum_finset v.support
      (g := fun i a ↦ ∑ j ∈ v.support,
        (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)))
      (fun i _ ↦ integrable_sum_finset v.support
        (g := fun j a ↦ (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)))
        fun j _ ↦ hterm i j)]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset v.support
      (g := fun j a ↦ (star (v i) * v j) * ((f a i - c i) * star (f a j - c j)))
      (fun j _ ↦ hterm i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hcov i j]
    ring
  rw [heq, Complex.le_def]
  refine ⟨?_, ?_⟩
  · rw [Complex.zero_re, ← RCLike.re_eq_complex_re, ← integral_re hint_norm]
    exact integral_nonneg fun _ ↦ by simp [RCLike.re_to_complex, Complex.normSq_nonneg]
  · rw [Complex.zero_im, ← RCLike.im_eq_complex_im, ← integral_im hint_norm]
    simp [RCLike.im_to_complex]

/-- The **additive proper complex Gaussian channel** `α ↝ (ι → ℂ)` with measurable mean map
`f : α → ι → ℂ` and noise covariance `C_Z : Matrix ι ι ℂ`, sending each input `a : α` to
`properComplexGaussianMeasure (f a) C_Z`. -/
def properComplexGaussianChannel {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (f : α → ι → ℂ) (hf : Measurable f) (C_Z : Matrix ι ι ℂ) : Kernel α (ι → ℂ) where
  toFun a := properComplexGaussianMeasure (f a) C_Z
  measurable' := by
    have hcomp : (fun a : α ↦ properComplexGaussianMeasure (f a) C_Z) =
        (fun q : (ι → ℂ) × (ι → ι → ℂ) ↦ properComplexGaussianMeasure q.1 (Matrix.of q.2)) ∘
          (fun a : α ↦ (f a, fun i j ↦ C_Z i j)) := rfl
    rw [hcomp]
    exact measurable_properComplexGaussianMeasure.comp (hf.prodMk measurable_const)

/-- Unapplied function unfolding of `properComplexGaussianChannel`. -/
theorem properComplexGaussianChannel_def {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] (f : α → ι → ℂ) (hf : Measurable f) (C_Z : Matrix ι ι ℂ) :
    (properComplexGaussianChannel f hf C_Z : α → Measure (ι → ℂ)) =
      fun a ↦ properComplexGaussianMeasure (f a) C_Z := by
  rfl

@[simp, grind =]
theorem properComplexGaussianChannel_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] (f : α → ι → ℂ) (hf : Measurable f) (C_Z : Matrix ι ι ℂ) (a : α) :
    properComplexGaussianChannel f hf C_Z a = properComplexGaussianMeasure (f a) C_Z := by
  rfl

/-- `properComplexGaussianChannel` is a Markov kernel for every measurable mean map `f` and
matrix `C_Z`. -/
instance instIsMarkovKernelProperComplexGaussianChannel {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] (f : α → ι → ℂ) (hf : Measurable f) (C_Z : Matrix ι ι ℂ) :
    IsMarkovKernel (properComplexGaussianChannel f hf C_Z) :=
  ⟨fun a ↦ by rw [properComplexGaussianChannel_apply]; infer_instance⟩

/-- **Expected relative entropy across an additive proper complex Gaussian channel**: for any
input probability measure `μ` on `α`, coordinatewise `L²(μ)` mean map `f : α → ι → ℂ` with mean
`m_f` and covariance `cov_f`, and positive-definite `C_Z, C_Y : Matrix ι ι ℂ`,
`∫ a, (klDiv (properComplexGaussianMeasure (f a) C_Z) (properComplexGaussianMeasure m_Y C_Y))`
`.toReal ∂μ` equals `(C_Y⁻¹ * (C_Z + cov_f)).trace.re +`
`(star (m_Y - m_f) ⬝ᵥ C_Y⁻¹ *ᵥ (m_Y - m_f)).re - card ι + log (C_Y.det.re / C_Z.det.re)`. -/
theorem integral_toReal_klDiv_properComplexGaussianMeasure {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ι → ℂ}
    (hf_mem : ∀ i, MemLp (fun a ↦ f a i) 2 μ) {m_f : ι → ℂ} {cov_f : Matrix ι ι ℂ}
    (hm : ∫ a, f a ∂μ = m_f)
    (hcov : ∀ i j, ∫ a, (f a i - m_f i) * star (f a j - m_f j) ∂μ = cov_f i j)
    {C_Z C_Y : Matrix ι ι ℂ} (hCZ : C_Z.PosDef) (hCY : C_Y.PosDef) (m_Y : ι → ℂ) :
    ∫ a, (klDiv (properComplexGaussianMeasure (f a) C_Z)
        (properComplexGaussianMeasure m_Y C_Y)).toReal ∂μ =
      (C_Y⁻¹ * (C_Z + cov_f)).trace.re +
        (star (m_Y - m_f) ⬝ᵥ C_Y⁻¹ *ᵥ (m_Y - m_f)).re - (Fintype.card ι : ℝ) +
        Real.log (C_Y.det.re / C_Z.det.re) := by
  set c₀ : ℝ := (C_Y⁻¹ * C_Z).trace.re - (Fintype.card ι : ℝ) +
    Real.log (C_Y.det.re / C_Z.det.re)
  have hpt : ∀ a : α,
      (klDiv (properComplexGaussianMeasure (f a) C_Z)
          (properComplexGaussianMeasure m_Y C_Y)).toReal =
        (star (m_Y - f a) ⬝ᵥ C_Y⁻¹ *ᵥ (m_Y - f a)).re + c₀ := fun a ↦ by
    rw [toReal_klDiv_properComplexGaussianMeasure' (f a) m_Y hCZ hCY]
    dsimp only [c₀]
    ring
  have hquad_int := integrable_re_dotProduct_mulVec_sub_of_memLp_two hf_mem C_Y⁻¹ m_Y
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (f := fun a ↦ (star (m_Y - f a) ⬝ᵥ C_Y⁻¹ *ᵥ (m_Y - f a)).re)
      hquad_int (integrable_const c₀),
    integral_re_dotProduct_mulVec_sub_eq hf_mem hm hcov hCY.inv.isHermitian m_Y,
    integral_const, probReal_univ, one_smul, mul_add, Matrix.trace_add, Complex.add_re]
  dsimp only [c₀]
  ring

private lemma lintegral_klDiv_properComplexGaussianChannel_eq {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ι → ℂ}
    (hf : Measurable f) (hf_mem : ∀ i, MemLp (fun a ↦ f a i) 2 μ)
    {m_f : ι → ℂ} {cov_f : Matrix ι ι ℂ} (hm : ∫ a, f a ∂μ = m_f)
    (hcov : ∀ i j, ∫ a, (f a i - m_f i) * star (f a j - m_f j) ∂μ = cov_f i j)
    {C_Z : Matrix ι ι ℂ} (hCZ : C_Z.PosDef) :
    (∫⁻ a, klDiv (properComplexGaussianChannel f hf C_Z a)
        (properComplexGaussianMeasure m_f (C_Z + cov_f)) ∂μ) =
      ENNReal.ofReal (Real.log ((C_Z + cov_f).det.re / C_Z.det.re)) := by
  have hCY : (C_Z + cov_f).PosDef :=
    hCZ.add_posSemidef (posSemidef_integral_sub_mul_conj hf_mem m_f hcov)
  set ν := properComplexGaussianMeasure m_f (C_Z + cov_f)
  set g : α → ℝ := fun a ↦ (klDiv (properComplexGaussianMeasure (f a) C_Z) ν).toReal
  have hg_int : Integrable g μ := by
    set c₀ : ℝ := ((C_Z + cov_f)⁻¹ * C_Z).trace.re - (Fintype.card ι : ℝ) +
      Real.log ((C_Z + cov_f).det.re / C_Z.det.re)
    have hpt : g = fun a ↦ (star (m_f - f a) ⬝ᵥ (C_Z + cov_f)⁻¹ *ᵥ (m_f - f a)).re + c₀ := by
      ext a
      dsimp only [g, ν, c₀]
      rw [toReal_klDiv_properComplexGaussianMeasure' (f a) m_f hCZ hCY]
      ring
    rw [hpt]
    exact (integrable_re_dotProduct_mulVec_sub_of_memLp_two hf_mem (C_Z + cov_f)⁻¹ m_f).add
      (integrable_const c₀)
  have hg_nn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hofReal : (fun a ↦ klDiv (properComplexGaussianChannel f hf C_Z a) ν) =
      fun a ↦ ENNReal.ofReal (g a) := by
    ext a
    rw [properComplexGaussianChannel_apply,
      ENNReal.ofReal_toReal (klDiv_properComplexGaussianMeasure_ne_top' hCZ hCY)]
  have hinv : (C_Z + cov_f)⁻¹ * (C_Z + cov_f) = 1 :=
    Matrix.nonsing_inv_mul (C_Z + cov_f) (isUnit_iff_ne_zero.mpr hCY.det_pos.ne')
  rw [hofReal, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    integral_toReal_klDiv_properComplexGaussianMeasure hf_mem hm hcov hCZ hCY m_f,
    hinv, Matrix.trace_one, Complex.natCast_re, sub_self, star_zero, zero_dotProduct,
    Complex.zero_re, add_zero, sub_self, zero_add]

/-- **Gaussian upper bound on additive proper complex Gaussian channel mutual information**
(parameterized covariance form): for any input probability measure `μ` on `α`, measurable
coordinatewise `L²(μ)` mean map `f : α → ι → ℂ` with mean `m_f` and covariance `cov_f`, and
positive-definite noise covariance `C_Z : Matrix ι ι ℂ`, `C_Z + cov_f` is positive definite and
`channelMutualInfo μ (properComplexGaussianChannel f hf C_Z) ≤`
`ENNReal.ofReal (log ((C_Z + cov_f).det.re / C_Z.det.re))`. -/
theorem channelMutualInfo_properComplexGaussianChannel_le_of_cov {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] [DecidableEq ι] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ι → ℂ} (hf : Measurable f) (hf_mem : ∀ i, MemLp (fun a ↦ f a i) 2 μ)
    {m_f : ι → ℂ} {cov_f C_Z : Matrix ι ι ℂ} (hm : ∫ a, f a ∂μ = m_f)
    (hcov : ∀ i j, ∫ a, (f a i - m_f i) * star (f a j - m_f j) ∂μ = cov_f i j)
    (hCZ : C_Z.PosDef) :
    (C_Z + cov_f).PosDef ∧
      channelMutualInfo μ (properComplexGaussianChannel f hf C_Z) ≤
        ENNReal.ofReal (Real.log ((C_Z + cov_f).det.re / C_Z.det.re)) := by
  have hCY : (C_Z + cov_f).PosDef :=
    hCZ.add_posSemidef (posSemidef_integral_sub_mul_conj hf_mem m_f hcov)
  refine ⟨hCY, ?_⟩
  calc channelMutualInfo μ (properComplexGaussianChannel f hf C_Z)
      ≤ ∫⁻ a, klDiv (properComplexGaussianChannel f hf C_Z a)
          (properComplexGaussianMeasure m_f (C_Z + cov_f)) ∂μ :=
        channelMutualInfo_le_lintegral_klDiv μ (properComplexGaussianChannel f hf C_Z)
          (properComplexGaussianMeasure m_f (C_Z + cov_f))
    _ = ENNReal.ofReal (Real.log ((C_Z + cov_f).det.re / C_Z.det.re)) :=
        lintegral_klDiv_properComplexGaussianChannel_eq hf hf_mem hm hcov hCZ

/-- **Gaussian upper bound on additive proper complex Gaussian channel mutual information**
(direct Bochner covariance form). -/
theorem channelMutualInfo_properComplexGaussianChannel_le {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ι → ℂ}
    (hf : Measurable f) (hf_mem : ∀ i, MemLp (fun a ↦ f a i) 2 μ) {C_Z : Matrix ι ι ℂ}
    (hCZ : C_Z.PosDef) :
    let m_f : ι → ℂ := ∫ a, f a ∂μ
    let cov_f : Matrix ι ι ℂ :=
      Matrix.of fun i j ↦ ∫ a, (f a i - m_f i) * star (f a j - m_f j) ∂μ
    (C_Z + cov_f).PosDef ∧
      channelMutualInfo μ (properComplexGaussianChannel f hf C_Z) ≤
        ENNReal.ofReal (Real.log ((C_Z + cov_f).det.re / C_Z.det.re)) :=
  channelMutualInfo_properComplexGaussianChannel_le_of_cov hf hf_mem rfl (fun _ _ ↦ rfl) hCZ

/-- **Affine pushforward of a proper complex Gaussian measure**: for `A : Matrix ι κ ℂ`,
`c : ι → ℂ`, `m : κ → ℂ`, and positive-semidefinite `Q : Matrix κ κ ℂ`,
`(properComplexGaussianMeasure m Q).map (fun x ↦ A *ᵥ x + c) =`
`properComplexGaussianMeasure (A *ᵥ m + c) (A * Q * Aᴴ)`. -/
theorem map_mulVec_add_properComplexGaussianMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) (c : ι → ℂ) (m : κ → ℂ)
    {Q : Matrix κ κ ℂ} (hQ : Q.PosSemidef) :
    (properComplexGaussianMeasure m Q).map (fun x ↦ A *ᵥ x + c) =
      properComplexGaussianMeasure (A *ᵥ m + c) (A * Q * Aᴴ) := by
  have hQR : (complexGaussianRealCovariance Q).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff Q).mpr hQ
  have hcov : A.realify * complexGaussianRealCovariance Q * A.realifyᵀ =
      complexGaussianRealCovariance (A * Q * Aᴴ) := by
    rw [complexGaussianRealCovariance_def, complexGaussianRealCovariance_def,
      Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.realify_conjTranspose, ← Matrix.realify_mul, ← Matrix.realify_mul]
  have hmean : A.realify.toEuclideanLin (complexToRealEuclidean κ m) +
      complexToRealEuclidean ι c = complexToRealEuclidean ι (A *ᵥ m + c) := by
    rw [map_add, complexToRealEuclidean_mulVec]
  have hfun : (fun x : κ → ℂ ↦ A *ᵥ x + c) =
      (complexToRealEuclidean ι).symm ∘
        (fun u : EuclideanSpace ℝ (κ ⊕ κ) ↦
          A.realify.toEuclideanLin u + complexToRealEuclidean ι c) ∘
        (complexToRealEuclidean κ) := by
    ext x i
    simp only [Function.comp_apply, ← complexToRealEuclidean_mulVec, ← map_add,
      ContinuousLinearEquiv.symm_apply_apply]
  have hm1 : Measurable (complexToRealEuclidean κ : (κ → ℂ) → EuclideanSpace ℝ (κ ⊕ κ)) :=
    (complexToRealEuclidean κ).continuous.measurable
  have hm2 : Measurable (fun u : EuclideanSpace ℝ (κ ⊕ κ) ↦
      A.realify.toEuclideanLin u + complexToRealEuclidean ι c) :=
    (A.realify.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hm3 : Measurable ((complexToRealEuclidean ι).symm : EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ)) :=
    (complexToRealEuclidean ι).symm.continuous.measurable
  rw [hfun, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_affine_multivariateGaussian _ hQR A.realify (complexToRealEuclidean ι c),
    hmean, hcov, ← properComplexGaussianMeasure_def]

/-- **Convolution of proper complex Gaussian laws**: for positive-semidefinite covariance matrices
`C₁, C₂ : Matrix ι ι ℂ`, `(properComplexGaussianMeasure m₁ C₁) ∗`
`(properComplexGaussianMeasure m₂ C₂) = properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)`. -/
theorem properComplexGaussianMeasure_conv_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    (properComplexGaussianMeasure m₁ C₁) ∗ (properComplexGaussianMeasure m₂ C₂) =
      properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂) := by
  set e := (complexToRealEuclidean ι).symm
  have he_meas : Measurable (e : EuclideanSpace ℝ (ι ⊕ ι) → (ι → ℂ)) := e.continuous.measurable
  have hR₁ : (complexGaussianRealCovariance C₁).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₁).mpr hC₁
  have hR₂ : (complexGaussianRealCovariance C₂).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₂).mpr hC₂
  set μ₁ := multivariateGaussian (complexToRealEuclidean ι m₁) (complexGaussianRealCovariance C₁)
  set μ₂ := multivariateGaussian (complexToRealEuclidean ι m₂) (complexGaussianRealCovariance C₂)
  have hconv_map : (μ₁.map e) ∗ (μ₂.map e) = (μ₁ ∗ μ₂).map e := by
    rw [Measure.conv, Measure.conv, Measure.map_prod_map μ₁ μ₂ he_meas he_meas,
      Measure.map_map (by fun_prop) (he_meas.prodMap he_meas),
      Measure.map_map he_meas (by fun_prop)]
    refine congrArg (fun g ↦ (μ₁.prod μ₂).map g) ?_
    funext p
    exact (map_add e p.1 p.2).symm
  have hcov_add : complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ =
      complexGaussianRealCovariance (C₁ + C₂) := by
    rw [complexGaussianRealCovariance_def, complexGaussianRealCovariance_def,
      complexGaussianRealCovariance_def, ← smul_add, ← Matrix.realify_add]
  rw [properComplexGaussianMeasure_def m₁ C₁, properComplexGaussianMeasure_def m₂ C₂,
    hconv_map, multivariateGaussian_conv_multivariateGaussian _ _ hR₁ hR₂,
    ← map_add (complexToRealEuclidean ι) m₁ m₂, hcov_add, ← properComplexGaussianMeasure_def]

/-- **Linear-Gaussian output marginal of an additive proper complex Gaussian channel**: for
`A : Matrix ι κ ℂ`, positive-semidefinite input covariance `Q : Matrix κ κ ℂ`, and
positive-semidefinite noise covariance `C_Z : Matrix ι ι ℂ`, composing
`properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z` with `properComplexGaussianMeasure 0 Q`
yields `properComplexGaussianMeasure 0 (C_Z + A * Q * Aᴴ)`. -/
theorem comp_properComplexGaussianChannel_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) {Q : Matrix κ κ ℂ} (hQ : Q.PosSemidef)
    {C_Z : Matrix ι ι ℂ} (hCZ : C_Z.PosSemidef) (hf : Measurable fun x : κ → ℂ ↦ A *ᵥ x) :
    (properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z) ∘ₘ (properComplexGaussianMeasure 0 Q) =
      properComplexGaussianMeasure 0 (C_Z + A * Q * Aᴴ) := by
  set μX := properComplexGaussianMeasure 0 Q
  set μZ := properComplexGaussianMeasure 0 C_Z
  have hshift : ∀ y : ι → ℂ, properComplexGaussianMeasure y C_Z = μZ.map (fun z ↦ y + z) :=
      fun y ↦ by
    have h := map_mulVec_add_properComplexGaussianMeasure (1 : Matrix ι ι ℂ) y 0 hCZ
    have hfun : (fun x : ι → ℂ ↦ (1 : Matrix ι ι ℂ) *ᵥ x + y) = fun z ↦ y + z := by
      ext z i
      simp [add_comm]
    rw [hfun, Matrix.mulVec_zero, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one] at h
    exact h.symm
  have hbind : (properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z) ∘ₘ μX =
      (μX.map (fun x ↦ A *ᵥ x)) ∗ μZ := by
    have hconv_eq : (μX.map (fun x ↦ A *ᵥ x)) ∗ μZ =
        (μX.prod μZ).map (fun p : (κ → ℂ) × (ι → ℂ) ↦ A *ᵥ p.1 + p.2) := by
      rw [Measure.conv, ← Measure.map_id (μ := μZ),
        Measure.map_prod_map μX μZ hf measurable_id, Measure.map_id,
        Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
      rfl
    ext s hs
    have hmeas_sum : Measurable fun p : (κ → ℂ) × (ι → ℂ) ↦ A *ᵥ p.1 + p.2 :=
      (hf.comp measurable_fst).add measurable_snd
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), hconv_eq,
      Measure.map_apply hmeas_sum hs, Measure.prod_apply (hmeas_sum hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [properComplexGaussianChannel_apply, hshift (A *ᵥ x),
      Measure.map_apply (by fun_prop) hs]
    rfl
  have hmapA : μX.map (fun x ↦ A *ᵥ x) = properComplexGaussianMeasure 0 (A * Q * Aᴴ) := by
    simpa only [add_zero, Matrix.mulVec_zero] using
      map_mulVec_add_properComplexGaussianMeasure A 0 0 hQ
  rw [hbind, hmapA,
    properComplexGaussianMeasure_conv_properComplexGaussianMeasure 0 0
      (hQ.mul_mul_conjTranspose_same A) hCZ,
    zero_add, add_comm (A * Q * Aᴴ) C_Z]

/-- **Exact mutual information of a linear-Gaussian additive proper complex Gaussian channel**:
for `A : Matrix ι κ ℂ`, positive-semidefinite input covariance `Q : Matrix κ κ ℂ`, and
positive-definite noise covariance `C_Z : Matrix ι ι ℂ`,
`channelMutualInfo (properComplexGaussianMeasure 0 Q)`
`(properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z) =`
`ENNReal.ofReal (log ((C_Z + A * Q * Aᴴ).det.re / C_Z.det.re))`. -/
theorem channelMutualInfo_properComplexGaussianChannel_mulVec {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℂ) {Q : Matrix κ κ ℂ}
    (hQ : Q.PosSemidef) {C_Z : Matrix ι ι ℂ} (hCZ : C_Z.PosDef)
    (hf : Measurable fun x : κ → ℂ ↦ A *ᵥ x) :
    channelMutualInfo (properComplexGaussianMeasure 0 Q)
        (properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z) =
      ENNReal.ofReal (Real.log ((C_Z + A * Q * Aᴴ).det.re / C_Z.det.re)) := by
  have hcg : MeasurableSpace.CountableOrCountablyGenerated (κ → ℂ) (ι → ℂ) := inferInstance
  have hmemX : ∀ j : κ, MemLp (fun x : κ → ℂ ↦ x j) 2 (properComplexGaussianMeasure 0 Q) :=
    fun j ↦ memLp_apply_properComplexGaussianMeasure 0 Q j 2 (by norm_num)
  have hf_mem : ∀ i : ι,
      MemLp (fun x : κ → ℂ ↦ (A *ᵥ x) i) 2 (properComplexGaussianMeasure 0 Q) := fun i ↦ by
    have heq : (fun x : κ → ℂ ↦ (A *ᵥ x) i) = fun x ↦ ∑ j : κ, A i j * x j := by
      ext x
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [heq]
    exact memLp_sum_finset _ fun j _ ↦ (hmemX j).const_mul (A i j)
  have hm : ∫ x, A *ᵥ x ∂properComplexGaussianMeasure 0 Q = 0 := by
    ext i
    have hint : ∀ i' : ι,
        Integrable (fun x : κ → ℂ ↦ (A *ᵥ x) i') (properComplexGaussianMeasure 0 Q) :=
      fun i' ↦ (hf_mem i').integrable one_le_two
    rw [Pi.zero_apply, MeasureTheory.eval_integral hint i]
    have heq : (fun x : κ → ℂ ↦ (A *ᵥ x) i) = fun x ↦ ∑ j : κ, A i j * x j := by
      ext x
      simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [heq, integral_sum_finset Finset.univ (g := fun j (x : κ → ℂ) ↦ A i j * x j)
      (fun j _ ↦ ((hmemX j).integrable one_le_two).const_mul (A i j))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : ∫ x : κ → ℂ, x j ∂properComplexGaussianMeasure 0 Q = 0 := by
      have h0 : ∫ x : κ → ℂ, x ∂properComplexGaussianMeasure 0 Q = 0 :=
        integral_id_properComplexGaussianMeasure 0 Q
      have h0j := MeasureTheory.eval_integral (f := fun x : κ → ℂ ↦ x)
        (fun l ↦ (hmemX l).integrable one_le_two) j
      rw [← h0j, h0, Pi.zero_apply]
    rw [integral_const_mul, hj0, mul_zero]
  have hcov : ∀ i j : ι,
      ∫ x, ((A *ᵥ x) i - (0 : ι → ℂ) i) * star ((A *ᵥ x) j - (0 : ι → ℂ) j)
          ∂properComplexGaussianMeasure 0 Q =
        (A * Q * Aᴴ) i j := fun i j ↦ by
    have hterm : ∀ k l : κ,
        Integrable (fun x : κ → ℂ ↦
          (A i k * star (A j l)) *
            ((x k - (0 : κ → ℂ) k) * star (x l - (0 : κ → ℂ) l)))
          (properComplexGaussianMeasure 0 Q) :=
      fun k l ↦ (integrable_mul_conj_sub_properComplexGaussianMeasure 0 Q k l).const_mul _
    have heq : (fun x : κ → ℂ ↦ ((A *ᵥ x) i - (0 : ι → ℂ) i) *
          star ((A *ᵥ x) j - (0 : ι → ℂ) j)) =
        fun x ↦ ∑ k : κ, ∑ l : κ,
          (A i k * star (A j l)) *
            ((x k - (0 : κ → ℂ) k) * star (x l - (0 : κ → ℂ) l)) := by
      ext x
      simp only [Pi.zero_apply, sub_zero, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul']
      ring
    rw [heq, integral_sum_finset Finset.univ
      (g := fun k (x : κ → ℂ) ↦ ∑ l : κ,
        (A i k * star (A j l)) * ((x k - (0 : κ → ℂ) k) * star (x l - (0 : κ → ℂ) l)))
      (fun k _ ↦ integrable_sum_finset Finset.univ
        (g := fun l (x : κ → ℂ) ↦
          (A i k * star (A j l)) * ((x k - (0 : κ → ℂ) k) * star (x l - (0 : κ → ℂ) l)))
        fun l _ ↦ hterm k l),
      Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_sum_finset Finset.univ
      (g := fun l (x : κ → ℂ) ↦
        (A i k * star (A j l)) * ((x k - (0 : κ → ℂ) k) * star (x l - (0 : κ → ℂ) l)))
      (fun l _ ↦ hterm k l),
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul,
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : κ → ℂ) hQ k l,
      Matrix.conjTranspose_apply]
    ring
  have hgolden := @channelMutualInfo_add_klDiv_comp (κ → ℂ) (ι → ℂ) _ _ hcg
    (properComplexGaussianMeasure 0 Q)
    (properComplexGaussianChannel (fun x ↦ A *ᵥ x) hf C_Z)
    (properComplexGaussianMeasure 0 (C_Z + A * Q * Aᴴ)) inferInstance inferInstance inferInstance
  rw [comp_properComplexGaussianChannel_mulVec A hQ hCZ.posSemidef hf, klDiv_self, add_zero,
    lintegral_klDiv_properComplexGaussianChannel_eq (m_f := 0) (cov_f := A * Q * Aᴴ)
      hf hf_mem hm hcov hCZ] at hgolden
  exact hgolden

end ProperComplexChannel

/-! ### 5. Concrete `Fin 1` and `Fin 2` Witnesses -/

/-- **Scalar complex Gaussian unit-shift witness**: on `Fin 1 → ℂ`,
`klDiv(CN(0, 1), CN(1, 1)).toReal = 1`, contrasting with the real scalar Gaussian value `1 / 2`
and confirming cancellation of all `2⁻¹` prefactors. -/
theorem toReal_klDiv_properComplexGaussianMeasure_fin_one_unit_shift :
    (klDiv (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (properComplexGaussianMeasure (fun _ : Fin 1 ↦ (1 : ℂ))
          (1 : Matrix (Fin 1) (Fin 1) ℂ))).toReal = 1 := by
  rw [toReal_klDiv_properComplexGaussianMeasure_same_cov 0 (fun _ : Fin 1 ↦ (1 : ℂ))
    Matrix.PosDef.one]
  simp [dotProduct]

end InformationTheory

namespace Matrix

/-- **Concrete `Fin 2` non-real Hermitian strict log-determinant concavity witness**: the complex
Hermitian positive-definite matrices `C₁ = 1 + u uᴴ` and `C₂ = 1 + v vᴴ` with `u = (1, i)` and
`v = (1, -i)` have non-real off-diagonal entries `∓ i`, are distinct, and satisfy strict midpoint
concavity `(log C₁.det.re + log C₂.det.re) / 2 < log ((C₁ + C₂) / 2).det.re`. -/
theorem strictConcave_log_re_det_complex_witness_finTwo :
    let H₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else Complex.I
    let H₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else -Complex.I
    let C₁ : Matrix (Fin 2) (Fin 2) ℂ := 1 + H₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * H₁ᴴ
    let C₂ : Matrix (Fin 2) (Fin 2) ℂ := 1 + H₂ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * H₂ᴴ
    C₁.PosDef ∧ C₂.PosDef ∧ (C₁ 0 1).im ≠ 0 ∧ C₁ ≠ C₂ ∧
      (1 / 2 : ℝ) * Real.log C₁.det.re + (1 / 2 : ℝ) * Real.log C₂.det.re <
        Real.log ((1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • C₂).det.re := by
  intro H₁ H₂ C₁ C₂
  have hC₁ : C₁.PosDef := PosSemidef.one.posDef_one_add_mul_conjTranspose H₁
  have hC₂ : C₂.PosDef := PosSemidef.one.posDef_one_add_mul_conjTranspose H₂
  have h01_₁ : (C₁ 0 1).im = -1 := by
    simp [C₁, H₁, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h01_₂ : (C₂ 0 1).im = 1 := by
    simp [C₂, H₂, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have him : (C₁ 0 1).im ≠ 0 := by
    rw [h01_₁]
    norm_num
  have hne : C₁ ≠ C₂ := fun h ↦ by
    have h01 : (C₁ 0 1).im = (C₂ 0 1).im := congrArg Complex.im (congrFun (congrFun h 0) 1)
    rw [h01_₁, h01_₂] at h01
    norm_num at h01
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hstrict :
      (1 / 2 : ℝ) * Real.log C₁.det.re + (1 / 2 : ℝ) * Real.log C₂.det.re <
        Real.log ((1 / 2 : ℝ) • C₁ + (1 / 2 : ℝ) • C₂).det.re := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_re_det_posDef_complex.2 hC₁ hC₂ hne hhalf hhalf (by norm_num)
  exact ⟨hC₁, hC₂, him, hne, hstrict⟩

end Matrix

end
