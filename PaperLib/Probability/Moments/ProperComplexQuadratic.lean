module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Sesquilinear and Fourth-Order Quadratic Moments of Proper Complex Gaussian Laws

For a proper (circularly symmetric when centered) complex Gaussian distribution
`TauCeti.Probability.properComplexGaussianMeasure m C` on `ι → ℂ` with mean vector `m` and
positive-semidefinite covariance matrix `C`, second- and fourth-order expectations of Hermitian
and general sesquilinear forms `z ↦ star z ⬝ᵥ (B *ᵥ z)` admit exact closed-form trace and
quadratic expressions under standard Lean axioms.

Translating a centered vector `u` with law `properComplexGaussianMeasure 0 C` by `m` decomposes
`star (m + u) ⬝ᵥ (B *ᵥ (m + u))` into a deterministic offset `star m ⬝ᵥ (B *ᵥ m)`, a centered
real-linear term `star (Bᴴ *ᵥ m) ⬝ᵥ u + star u ⬝ᵥ (B *ᵥ m)`, and a purely quadratic term
`star u ⬝ᵥ (B *ᵥ u)`. Invariance of `properComplexGaussianMeasure 0 C` under negation `u ↦ -u`
annihilates all odd-degree cross terms when squaring the modulus, reducing every noncentral
fourth-order sesquilinear moment to centered fourth-order cumulant pairings
(`C i j * C k l + C i l * C k j`) and vanishing complex pseudocovariance (`E[uᵢ uⱼ] = 0`).

## Main declarations

- `ProbabilityTheory.map_add_const_properComplexGaussianMeasure`,
  `ProbabilityTheory.map_sub_const_properComplexGaussianMeasure`:
  translation pushforward equivalence between `properComplexGaussianMeasure 0 C` and
  `properComplexGaussianMeasure m C`.
- `ProbabilityTheory.integrable_sesquilinear_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_sesquilinear_properComplexGaussianMeasure_zero`,
  `ProbabilityTheory.integral_sesquilinear_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_sum_norm_sq_properComplexGaussianMeasure`:
  integrability and exact expectation `star m ⬝ᵥ (B *ᵥ m) + (B * C).trace` of general sesquilinear
  forms and squared Euclidean norms.
- `ProbabilityTheory.integrable_norm_sq_sesquilinear_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_sq_sesquilinear_properComplexGaussianMeasure_zero`,
  `ProbabilityTheory.integral_norm_sq_sesquilinear_properComplexGaussianMeasure`,
  `ProbabilityTheory.integrable_sum_norm_sq_pow_two_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_sum_norm_sq_pow_two_properComplexGaussianMeasure`:
  integrability and closed-form fourth-order expectations `E[‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2]` and
  `E[(∑ i, ‖z i‖ ^ 2) ^ 2]`.
- `ProbabilityTheory.integrable_norm_sq_dotProduct_collinear_properComplexGaussianMeasure`,
  `ProbabilityTheory.integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure`:
  fourth-order inner-product expectation `E[‖star (m₁ + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2]` for two shifted
  vectors sharing collinear centered complex Gaussian perturbations.
- `ProbabilityTheory.exists_posDef_finTwo_properComplexGaussian_quadratic_witness`,
  `ProbabilityTheory.exists_not_posSemidef_properComplexGaussian_quadratic_counterexample`:
  non-degenerate `Fin 2` positive-definite witness and `Fin 1` non-PSD sharpness counterexample.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

private lemma complex_norm_sq_eq_re_mul_star (w : ℂ) :
    ‖w‖ ^ 2 = (w * star w).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma complex_norm_sq_add (w₁ w₂ : ℂ) :
    ‖w₁ + w₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + 2 * (star w₁ * w₂).re := by
  simp only [complex_norm_sq_eq_re_mul_star, star_add, add_mul, mul_add, Complex.add_re]
  have hsymm : (w₁ * star w₂).re = (star w₁ * w₂).re := by
    simpa only [← Complex.star_def, star_mul, star_star, mul_comm] using
      Complex.conj_re (star w₁ * w₂)
  rw [mul_comm w₂ (star w₁), hsymm]
  linarith

section AlgebraicHelpers

variable {ι : Type*} [Fintype ι]

private lemma sesquilinear_eq_sum (B : Matrix ι ι ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ (B *ᵥ z) = ∑ i : ι, ∑ j : ι, B i j * (z j * star (z i)) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sesquilinear_add (B : Matrix ι ι ℂ) (u m : ι → ℂ) :
    star (u + m) ⬝ᵥ (B *ᵥ (u + m)) =
      star m ⬝ᵥ (B *ᵥ m) + (star (Bᴴ *ᵥ m) ⬝ᵥ u + star u ⬝ᵥ (B *ᵥ m)) +
        star u ⬝ᵥ (B *ᵥ u) := by
  have hBp : star (Bᴴ *ᵥ m) ⬝ᵥ u = star m ⬝ᵥ (B *ᵥ u) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
  simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hBp]
  ring

private lemma dotProduct_self_eq_ofReal_sum_norm_sq (z : ι → ℂ) :
    star z ⬝ᵥ z = ((∑ i : ι, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_eq_ofReal_re_of_isHermitian {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    C.trace = ((C.trace.re : ℝ) : ℂ) := by
  apply Complex.ext (by simp)
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum, Complex.ofReal_im]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := congrArg Complex.im (hC.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

end AlgebraicHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sq_one_mulVec (z : ι → ℂ) :
    ‖star z ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ z)‖ ^ 2 = (∑ i : ι, ‖z i‖ ^ 2) ^ 2 := by
  rw [Matrix.one_mulVec, dotProduct_self_eq_ofReal_sum_norm_sq, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma dotProduct_collinear_expand (m₁ m₂ u : ι → ℂ) (r : ℝ) :
    star (m₁ + u) ⬝ᵥ (m₂ + r • u) =
      star m₁ ⬝ᵥ m₂ + (star (r • m₁) ⬝ᵥ u + star u ⬝ᵥ m₂) +
        star u ⬝ᵥ (((r : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ u) := by
  have hr : star (r • m₁) = (r : ℂ) • star m₁ := by ext i; simp [Complex.real_smul]
  simp only [star_add, add_dotProduct, dotProduct_add, hr, smul_dotProduct,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul, smul_eq_mul]
  ring

/-! ### Translation pushforwards and centered reflection symmetry -/

/-- Translating a centered proper complex Gaussian law `properComplexGaussianMeasure 0 C` by `m`
yields `properComplexGaussianMeasure m C` whenever `C` is positive semidefinite. -/
theorem map_add_const_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) :
    (properComplexGaussianMeasure 0 C).map (fun u ↦ u + m) =
      properComplexGaussianMeasure m C := by
  simpa only [Matrix.one_mulVec, Matrix.mulVec_zero, zero_add, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one] using
    map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hC (1 : Matrix ι ι ℂ) m

/-- Subtracting the mean vector `m` from `properComplexGaussianMeasure m C` recovers the centered
law `properComplexGaussianMeasure 0 C` whenever `C` is positive semidefinite. -/
theorem map_sub_const_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) :
    (properComplexGaussianMeasure m C).map (fun z ↦ z - m) =
      properComplexGaussianMeasure 0 C := by
  simpa only [Matrix.one_mulVec, ← sub_eq_add_neg, sub_self, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one] using
    map_affine_properComplexGaussianMeasure m hC (1 : Matrix ι ι ℂ) (-m)

private lemma map_neg_properComplexGaussianMeasure (C : Matrix ι ι ℂ) :
    (properComplexGaussianMeasure 0 C).map (fun u : ι → ℂ ↦ -u) =
      properComplexGaussianMeasure 0 C := by
  simpa only [neg_one_smul] using
    properComplexGaussianMeasure_centered_rotation C (u := (-1 : ℂ)) (by simp)

private lemma integral_odd_properComplexGaussianMeasure_zero (C : Matrix ι ι ℂ)
    {f : (ι → ℂ) → ℝ} (hf_int : Integrable f (properComplexGaussianMeasure 0 C))
    (hf_odd : ∀ u, f (-u) = -f u) :
    ∫ u, f u ∂properComplexGaussianMeasure 0 C = 0 := by
  have hmap := map_neg_properComplexGaussianMeasure C
  have hmeas : AEStronglyMeasurable f
      ((properComplexGaussianMeasure 0 C).map (fun u : ι → ℂ ↦ -u)) :=
    hmap.symm ▸ hf_int.aestronglyMeasurable
  have heq : ∫ u, f u ∂properComplexGaussianMeasure 0 C =
      -∫ u, f u ∂properComplexGaussianMeasure 0 C := by
    calc
      ∫ u, f u ∂properComplexGaussianMeasure 0 C
        = ∫ u, f u ∂(properComplexGaussianMeasure 0 C).map (fun u : ι → ℂ ↦ -u) := by rw [hmap]
      _ = ∫ u, f (-u) ∂properComplexGaussianMeasure 0 C := integral_map (by fun_prop) hmeas
      _ = ∫ u, -f u ∂properComplexGaussianMeasure 0 C := by simp_rw [hf_odd]
      _ = -∫ u, f u ∂properComplexGaussianMeasure 0 C := integral_neg f
  linarith

/-! ### Square-integrability helpers for linear and sesquilinear forms -/

private lemma memLp_two_mul_conj_coord (m : ι → ℂ) (C : Matrix ι ι ℂ) (i j : ι) :
    MemLp (fun z : ι → ℂ ↦ z j * star (z i)) 2 (properComplexGaussianMeasure m C) := by
  have hi4 := (memLp_apply_properComplexGaussianMeasure m C i 4 (by simp)).integrable_norm_pow
    (by positivity)
  have hj4 := (memLp_apply_properComplexGaussianMeasure m C j 4 (by simp)).integrable_norm_pow
    (by positivity)
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  refine (hj4.add hi4).mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, norm_mul, norm_star, mul_pow]
  nlinarith [sq_nonneg (‖z j‖ ^ 2 - ‖z i‖ ^ 2), sq_nonneg ‖z j‖, sq_nonneg ‖z i‖]

private lemma memLp_two_sesquilinear (m : ι → ℂ) (C B : Matrix ι ι ℂ) :
    MemLp (fun z : ι → ℂ ↦ star z ⬝ᵥ (B *ᵥ z)) 2 (properComplexGaussianMeasure m C) := by
  simp_rw [sesquilinear_eq_sum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_two_mul_conj_coord m C i j).const_mul (B i j)

private lemma memLp_two_dotProduct_left (m p : ι → ℂ) (C : Matrix ι ι ℂ) :
    MemLp (fun z : ι → ℂ ↦ star p ⬝ᵥ z) 2 (properComplexGaussianMeasure m C) := by
  simp only [dotProduct, Pi.star_apply]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).const_mul (star (p i))

private lemma memLp_two_dotProduct_right (m q : ι → ℂ) (C : Matrix ι ι ℂ) :
    MemLp (fun z : ι → ℂ ↦ star z ⬝ᵥ q) 2 (properComplexGaussianMeasure m C) := by
  simp only [dotProduct, Pi.star_apply]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_apply_properComplexGaussianMeasure m C i 2 (by simp)).star.mul_const (q i)

/-! ### Sesquilinear second moments and mean squared Euclidean norm -/

/-- Any sesquilinear form `z ↦ star z ⬝ᵥ (B *ᵥ z)` is integrable under
`properComplexGaussianMeasure m C` for arbitrary mean and covariance parameters. -/
theorem integrable_sesquilinear_properComplexGaussianMeasure (m : ι → ℂ)
    (C B : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ star z ⬝ᵥ (B *ᵥ z)) (properComplexGaussianMeasure m C) :=
  (memLp_two_sesquilinear m C B).integrable one_le_two

/-- Under a centered proper complex Gaussian law with positive-semidefinite covariance `C`, the
expectation of `u ↦ star u ⬝ᵥ (B *ᵥ u)` equals `(B * C).trace`. -/
theorem integral_sesquilinear_properComplexGaussianMeasure_zero {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (B : Matrix ι ι ℂ) :
    ∫ u, star u ⬝ᵥ (B *ᵥ u) ∂properComplexGaussianMeasure 0 C = (B * C).trace := by
  have hint (i j : ι) : Integrable (fun u : ι → ℂ ↦ B i j * (u j * star (u i)))
      (properComplexGaussianMeasure 0 C) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C j i).const_mul (B i j)
  have heval (i j : ι) : ∫ u, u j * star (u i) ∂properComplexGaussianMeasure 0 C = C j i := by
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC j i
  simp_rw [sesquilinear_eq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul, heval]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma integral_linear_properComplexGaussianMeasure_zero (C : Matrix ι ι ℂ)
    (p q : ι → ℂ) :
    ∫ u, (star p ⬝ᵥ u + star u ⬝ᵥ q) ∂properComplexGaussianMeasure 0 C = 0 := by
  have hlin : Integrable (fun u : ι → ℂ ↦ star p ⬝ᵥ u + star u ⬝ᵥ q)
      (properComplexGaussianMeasure 0 C) :=
    ((memLp_two_dotProduct_left 0 p C).add
      (memLp_two_dotProduct_right 0 q C)).integrable one_le_two
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hlin, RCLike.re_eq_complex_re, Complex.zero_re]
    refine integral_odd_properComplexGaussianMeasure_zero C hlin.re fun u ↦ ?_
    simp only [star_neg, dotProduct_neg, neg_dotProduct, Complex.add_re, Complex.neg_re]; ring
  · rw [← RCLike.im_eq_complex_im, ← integral_im hlin, RCLike.im_eq_complex_im, Complex.zero_im]
    refine integral_odd_properComplexGaussianMeasure_zero C hlin.im fun u ↦ ?_
    simp only [star_neg, dotProduct_neg, neg_dotProduct, Complex.add_im, Complex.neg_im]; ring

/-- Under `properComplexGaussianMeasure m C` with positive-semidefinite covariance `C`, the
expectation of the sesquilinear form `z ↦ star z ⬝ᵥ (B *ᵥ z)` equals
`star m ⬝ᵥ (B *ᵥ m) + (B * C).trace`. -/
theorem integral_sesquilinear_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (B : Matrix ι ι ℂ) :
    ∫ z, star z ⬝ᵥ (B *ᵥ z) ∂properComplexGaussianMeasure m C =
      star m ⬝ᵥ (B *ᵥ m) + (B * C).trace := by
  have hint := integrable_sesquilinear_properComplexGaussianMeasure m C B
  rw [← map_add_const_properComplexGaussianMeasure m hC] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  simp_rw [sesquilinear_add]
  have hL : Integrable (fun u : ι → ℂ ↦ star (Bᴴ *ᵥ m) ⬝ᵥ u + star u ⬝ᵥ (B *ᵥ m))
      (properComplexGaussianMeasure 0 C) :=
    ((memLp_two_dotProduct_left 0 (Bᴴ *ᵥ m) C).add
      (memLp_two_dotProduct_right 0 (B *ᵥ m) C)).integrable one_le_two
  have hcL : Integrable
      (fun u : ι → ℂ ↦ star m ⬝ᵥ (B *ᵥ m) + (star (Bᴴ *ᵥ m) ⬝ᵥ u + star u ⬝ᵥ (B *ᵥ m)))
      (properComplexGaussianMeasure 0 C) := (integrable_const _).add hL
  rw [integral_add hcL (integrable_sesquilinear_properComplexGaussianMeasure 0 C B),
    integral_add (integrable_const _) hL, integral_const, probReal_univ, one_smul,
    integral_linear_properComplexGaussianMeasure_zero, add_zero,
    integral_sesquilinear_properComplexGaussianMeasure_zero hC B]

/-- The squared Euclidean norm `z ↦ ∑ i, ‖z i‖ ^ 2` is integrable under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_sum_norm_sq_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ ∑ i : ι, ‖z i‖ ^ 2) (properComplexGaussianMeasure m C) := by
  simpa only [RCLike.re_eq_complex_re, Matrix.one_mulVec, dotProduct_self_eq_ofReal_sum_norm_sq,
    Complex.ofReal_re] using
    (integrable_sesquilinear_properComplexGaussianMeasure m C (1 : Matrix ι ι ℂ)).re

/-- Under `properComplexGaussianMeasure m C` with positive-semidefinite covariance `C`, the
expected squared Euclidean norm equals `(∑ i, ‖m i‖ ^ 2) + C.trace.re`. -/
theorem integral_sum_norm_sq_properComplexGaussianMeasure (m : ι → ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) :
    ∫ z, (∑ i : ι, ‖z i‖ ^ 2) ∂properComplexGaussianMeasure m C =
      (∑ i : ι, ‖m i‖ ^ 2) + C.trace.re := by
  have hint := integrable_sesquilinear_properComplexGaussianMeasure m C (1 : Matrix ι ι ℂ)
  have hval := congrArg Complex.re
    (integral_sesquilinear_properComplexGaussianMeasure m hC (1 : Matrix ι ι ℂ))
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hval
  simpa only [RCLike.re_eq_complex_re, Matrix.one_mulVec, Matrix.one_mul,
    dotProduct_self_eq_ofReal_sum_norm_sq, Complex.add_re, Complex.ofReal_re] using hval

/-! ### Fourth-order sesquilinear moments -/

/-- The squared modulus `z ↦ ‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2` of any sesquilinear form is integrable
under `properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_norm_sq_sesquilinear_properComplexGaussianMeasure (m : ι → ℂ)
    (C B : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2)
      (properComplexGaussianMeasure m C) :=
  (memLp_two_sesquilinear m C B).integrable_norm_pow (by positivity)

/-- Under a centered proper complex Gaussian law with positive-semidefinite covariance `C`, the
fourth-order sesquilinear expectation `E[‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2]` equals
`‖(C * B).trace‖ ^ 2 + (C * B * (C * Bᴴ)).trace.re`. -/
theorem integral_norm_sq_sesquilinear_properComplexGaussianMeasure_zero {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (B : Matrix ι ι ℂ) :
    ∫ u, ‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      ‖(C * B).trace‖ ^ 2 + (C * B * (C * Bᴴ)).trace.re := by
  let T (i j k l : ι) (u : ι → ℂ) : ℂ :=
    (B i j * star (B k l)) * (u j * star (u i) * u k * star (u l))
  have hT_int (i j k l : ι) : Integrable (T i j k l) (properComplexGaussianMeasure 0 C) :=
    ((integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C
      (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ![j, k] ![i, l] 0 0).congr
      (Filter.Eventually.of_forall fun u ↦ by simp [Fin.prod_univ_two]; ring)).const_mul
      (B i j * star (B k l))
  have hT_eval (i j k l : ι) : ∫ u, T i j k l u ∂properComplexGaussianMeasure 0 C =
      (B i j * star (B k l)) * (C j i * C k l + C j l * C k i) := by
    dsimp only [T]; rw [integral_const_mul]; congr 1
    calc ∫ u : ι → ℂ, u j * star (u i) * u k * star (u l) ∂properComplexGaussianMeasure 0 C
        = ∫ u : ι → ℂ, (∏ a : Fin 2, (u (![j, k] a) - (0 : ι → ℂ) (![j, k] a))) *
            ∏ b : Fin 2, star (u (![i, l] b) - (0 : ι → ℂ) (![i, l] b))
            ∂properComplexGaussianMeasure 0 C :=
          integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
            simp [Fin.prod_univ_two]; ring)
      _ = (C.submatrix ![j, k] ![i, l]).permanent :=
          integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent
            (0 : ι → ℂ) hC ![j, k] ![i, l]
      _ = C j i * C k l + C j l * C k i := by
          rw [Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, Matrix.submatrix_submatrix,
            Matrix.submatrix_submatrix, Matrix.permanent_eq_elem_of_subsingleton _ 0,
            Matrix.permanent_eq_elem_of_subsingleton _ 0, Matrix.submatrix_apply,
            Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
          exact congrArg (C j i * C k l + ·) (mul_comm (C k i) (C j l))
  have hprod_eq (u : ι → ℂ) : (star u ⬝ᵥ (B *ᵥ u)) * star (star u ⬝ᵥ (B *ᵥ u)) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, T i j k l u := by
    rw [sesquilinear_eq_sum]
    simp only [star_sum, star_mul', star_star, T]
    simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hQ := memLp_two_sesquilinear 0 C B
  have hprod_int : Integrable (fun u : ι → ℂ ↦ (star u ⬝ᵥ (B *ᵥ u)) * star (star u ⬝ᵥ (B *ᵥ u)))
      (properComplexGaussianMeasure 0 C) := hQ.integrable_mul hQ.star
  have hcplx : ∫ u, (star u ⬝ᵥ (B *ᵥ u)) * star (star u ⬝ᵥ (B *ᵥ u))
      ∂properComplexGaussianMeasure 0 C =
        ((‖(C * B).trace‖ ^ 2 : ℝ) : ℂ) + (C * B * (C * Bᴴ)).trace := by
    simp_rw [hprod_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hT_int i j k l]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hT_int _ j k l]
    simp_rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hT_int _ _ k l]
    simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hT_int _ _ _ l, hT_eval, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · have htr1 : ∑ i : ι, ∑ j : ι, B i j * C j i = (C * B).trace := by
        rw [Matrix.trace_mul_comm C B]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have htr2 : ∑ k : ι, ∑ l : ι, star (B k l) * C k l = star ((C * B).trace) := by
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hC.isHermitian.apply k l, star_mul', mul_comm]
      calc
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, B i j * star (B k l) * (C j i * C k l)
          = (∑ i : ι, ∑ j : ι, B i j * C j i) * (∑ k : ι, ∑ l : ι, star (B k l) * C k l) := by
            simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ((‖(C * B).trace‖ ^ 2 : ℝ) : ℂ) := by
            rw [htr1, htr2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · calc
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, B i j * star (B k l) * (C j l * C k i)
          = ∑ i : ι, ∑ l : ι,
              (∑ j : ι, B i j * C j l) * (∑ k : ι, star (B k l) * C k i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (B * C * (Bᴴ * C)).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = (C * B * (C * Bᴴ)).trace := by
            rw [← Matrix.mul_assoc (B * C) Bᴴ C, Matrix.trace_mul_comm (B * C * Bᴴ) C]
            simp only [Matrix.mul_assoc]
  have hre := congrArg Complex.re hcplx
  rw [← RCLike.re_eq_complex_re, ← integral_re hprod_int] at hre
  simpa only [RCLike.re_eq_complex_re, ← complex_norm_sq_eq_re_mul_star,
    Complex.add_re, Complex.ofReal_re] using hre

private lemma integral_norm_sq_dotProduct_zero {C : Matrix ι ι ℂ} (hC : C.PosSemidef)
    (v : ι → ℂ) :
    ∫ u, ‖star v ⬝ᵥ u‖ ^ 2 ∂properComplexGaussianMeasure 0 C = (star v ⬝ᵥ (C *ᵥ v)).re := by
  have hmc (i j : ι) : Integrable (fun u : ι → ℂ ↦ (star (v i) * v j) * (u i * star (u j)))
      (properComplexGaussianMeasure 0 C) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (integrable_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) C i j).const_mul _
  have hev (i j : ι) : ∫ u, u i * star (u j) ∂properComplexGaussianMeasure 0 C = C i j := by
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_conj_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC i j
  have hL := memLp_two_dotProduct_left 0 v C
  have hprod_int : Integrable (fun u : ι → ℂ ↦ (star v ⬝ᵥ u) * star (star v ⬝ᵥ u))
      (properComplexGaussianMeasure 0 C) := hL.integrable_mul hL.star
  have hcplx : ∫ u, (star v ⬝ᵥ u) * star (star v ⬝ᵥ u) ∂properComplexGaussianMeasure 0 C =
      star v ⬝ᵥ (C *ᵥ v) := by
    have hexp (u : ι → ℂ) : (star v ⬝ᵥ u) * star (star v ⬝ᵥ u) =
        ∑ i : ι, ∑ j : ι, (star (v i) * v j) * (u i * star (u j)) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hmc i j]
    simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hmc _ j, integral_const_mul, hev]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hre := congrArg Complex.re hcplx
  rw [← RCLike.re_eq_complex_re, ← integral_re hprod_int] at hre
  simpa only [RCLike.re_eq_complex_re, ← complex_norm_sq_eq_re_mul_star] using hre

private lemma integral_norm_sq_linear_properComplexGaussianMeasure_zero {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (p q : ι → ℂ) :
    ∫ u, ‖star p ⬝ᵥ u + star u ⬝ᵥ q‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      (star p ⬝ᵥ (C *ᵥ p)).re + (star q ⬝ᵥ (C *ᵥ q)).re := by
  have hp_sq := (memLp_two_dotProduct_left 0 p C).integrable_norm_pow (by positivity)
  have hq_sq := (memLp_two_dotProduct_right 0 q C).integrable_norm_pow (by positivity)
  have hcross_cplx : Integrable (fun u : ι → ℂ ↦ star (star p ⬝ᵥ u) * (star u ⬝ᵥ q))
      (properComplexGaussianMeasure 0 C) :=
    (memLp_two_dotProduct_left 0 p C).star.integrable_mul
      (memLp_two_dotProduct_right 0 q C)
  have hcross_zero : ∫ u, (star (star p ⬝ᵥ u) * (star u ⬝ᵥ q)).re
      ∂properComplexGaussianMeasure 0 C = 0 := by
    have hmm (i j : ι) : Integrable (fun u : ι → ℂ ↦ (star (p i) * star (q j)) * (u i * u j))
        (properComplexGaussianMeasure 0 C) := by
      simpa only [Pi.zero_apply, sub_zero] using
        (integrable_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ) C i j).const_mul _
    have hev (i j : ι) : ∫ u, u i * u j ∂properComplexGaussianMeasure 0 C = 0 := by
      simpa only [Pi.zero_apply, sub_zero] using
        integral_mul_sub_properComplexGaussianMeasure (0 : ι → ℂ) hC i j
    have hc : ∫ u, (star p ⬝ᵥ u) * star (star u ⬝ᵥ q) ∂properComplexGaussianMeasure 0 C = 0 := by
      have hexp (u : ι → ℂ) : (star p ⬝ᵥ u) * star (star u ⬝ᵥ q) =
          ∑ i : ι, ∑ j : ι, (star (p i) * star (q j)) * (u i * u j) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hmm i j]
      simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hmm _ j, integral_const_mul, hev,
        mul_zero, Finset.sum_const_zero]
    have hconj : ∫ u, star (star p ⬝ᵥ u) * (star u ⬝ᵥ q)
        ∂properComplexGaussianMeasure 0 C = 0 := by
      have h1 : (∫ u, star ((star p ⬝ᵥ u) * star (star u ⬝ᵥ q))
          ∂properComplexGaussianMeasure 0 C) =
            star (∫ u, (star p ⬝ᵥ u) * star (star u ⬝ᵥ q) ∂properComplexGaussianMeasure 0 C) :=
        integral_conj
      simpa only [star_mul', star_star, hc, star_zero] using h1
    simpa only [RCLike.re_eq_complex_re, hconj, Complex.zero_re] using integral_re hcross_cplx
  have hq_eval : ∫ u, ‖star u ⬝ᵥ q‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      (star q ⬝ᵥ (C *ᵥ q)).re := by
    have hnorm (u : ι → ℂ) : ‖star u ⬝ᵥ q‖ = ‖star q ⬝ᵥ u‖ := by
      rw [← norm_star (star q ⬝ᵥ u)]
      congr 1
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
    simp_rw [hnorm, integral_norm_sq_dotProduct_zero hC q]
  simp_rw [complex_norm_sq_add]
  rw [integral_add
      (show Integrable (fun u ↦ ‖star p ⬝ᵥ u‖ ^ 2 + ‖star u ⬝ᵥ q‖ ^ 2) _ from hp_sq.add hq_sq)
      (show Integrable (fun u ↦ 2 * (star (star p ⬝ᵥ u) * (star u ⬝ᵥ q)).re) _ from
        hcross_cplx.re.const_mul 2),
    integral_add hp_sq hq_sq, integral_const_mul, hcross_zero, mul_zero, add_zero,
    integral_norm_sq_dotProduct_zero hC p, hq_eval]

private lemma integral_norm_sq_affine_sesquilinear_zero {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) (a : ℂ) (p q : ι → ℂ) (B : Matrix ι ι ℂ) :
    ∫ u, ‖a + (star p ⬝ᵥ u + star u ⬝ᵥ q) + star u ⬝ᵥ (B *ᵥ u)‖ ^ 2
        ∂properComplexGaussianMeasure 0 C =
      ‖(C * B).trace‖ ^ 2 + (C * B * (C * Bᴴ)).trace.re + ‖a‖ ^ 2 +
        2 * (star a * (C * B).trace).re +
        (star p ⬝ᵥ (C *ᵥ p)).re + (star q ⬝ᵥ (C *ᵥ q)).re := by
  let E (u : ι → ℂ) : ℂ := a + star u ⬝ᵥ (B *ᵥ u)
  let O (u : ι → ℂ) : ℂ := star p ⬝ᵥ u + star u ⬝ᵥ q
  have hE_lp : MemLp E 2 (properComplexGaussianMeasure 0 C) :=
    (memLp_const a).add (memLp_two_sesquilinear 0 C B)
  have hO_lp : MemLp O 2 (properComplexGaussianMeasure 0 C) :=
    (memLp_two_dotProduct_left 0 p C).add (memLp_two_dotProduct_right 0 q C)
  have hE_sq : Integrable (fun u ↦ ‖E u‖ ^ 2) (properComplexGaussianMeasure 0 C) :=
    hE_lp.integrable_norm_pow (by positivity)
  have hO_sq : Integrable (fun u ↦ ‖O u‖ ^ 2) (properComplexGaussianMeasure 0 C) :=
    hO_lp.integrable_norm_pow (by positivity)
  have hEO_int : Integrable (fun u ↦ 2 * (star (E u) * O u).re)
      (properComplexGaussianMeasure 0 C) :=
    (hE_lp.star.integrable_mul hO_lp).re.const_mul 2
  have hsplit (u : ι → ℂ) : ‖a + (star p ⬝ᵥ u + star u ⬝ᵥ q) + star u ⬝ᵥ (B *ᵥ u)‖ ^ 2 =
      (‖E u‖ ^ 2 + ‖O u‖ ^ 2) + 2 * (star (E u) * O u).re := by
    have hcomm : a + (star p ⬝ᵥ u + star u ⬝ᵥ q) + star u ⬝ᵥ (B *ᵥ u) = E u + O u := by
      dsimp only [E, O]; ring
    rw [hcomm, complex_norm_sq_add]
  have hEO_zero : ∫ u, 2 * (star (E u) * O u).re ∂properComplexGaussianMeasure 0 C = 0 := by
    refine integral_odd_properComplexGaussianMeasure_zero C hEO_int fun u ↦ ?_
    have hE_even : E (-u) = E u := by
      simp [E, star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
    have hO_odd : O (-u) = -O u := by
      simp only [O, star_neg, dotProduct_neg, neg_dotProduct]; ring
    rw [hE_even, hO_odd, mul_neg, Complex.neg_re, mul_neg]
  have hQ_int := integrable_sesquilinear_properComplexGaussianMeasure 0 C B
  have hQ_sq := integrable_norm_sq_sesquilinear_properComplexGaussianMeasure 0 C B
  have haQ_sq : Integrable (fun u : ι → ℂ ↦ ‖a‖ ^ 2 + ‖star u ⬝ᵥ (B *ᵥ u)‖ ^ 2)
      (properComplexGaussianMeasure 0 C) := (integrable_const _).add hQ_sq
  have hQa_int : Integrable (fun u : ι → ℂ ↦ 2 * (star a * (star u ⬝ᵥ (B *ᵥ u))).re)
      (properComplexGaussianMeasure 0 C) := (hQ_int.const_mul (star a)).re.const_mul 2
  have hE_eval : ∫ u, ‖E u‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      ‖a‖ ^ 2 + (‖(C * B).trace‖ ^ 2 + (C * B * (C * Bᴴ)).trace.re) +
        2 * (star a * (C * B).trace).re := by
    simp_rw [E, complex_norm_sq_add]
    rw [integral_add haQ_sq hQa_int, integral_add (integrable_const _) hQ_sq,
      integral_const, probReal_univ, one_smul,
      integral_norm_sq_sesquilinear_properComplexGaussianMeasure_zero hC B, integral_const_mul]
    congr 2
    have hre := integral_re (hQ_int.const_mul (star a))
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre, integral_const_mul,
      integral_sesquilinear_properComplexGaussianMeasure_zero hC B, Matrix.trace_mul_comm B C]
  simp_rw [hsplit]
  rw [integral_add (show Integrable (fun u ↦ ‖E u‖ ^ 2 + ‖O u‖ ^ 2) _ from hE_sq.add hO_sq)
      hEO_int, hEO_zero, add_zero, integral_add hE_sq hO_sq, hE_eval,
    integral_norm_sq_linear_properComplexGaussianMeasure_zero hC p q]
  ring

/-- Under `properComplexGaussianMeasure m C` with positive-semidefinite covariance `C`, the
fourth-order sesquilinear moment `E[‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2]` decomposes into its centered
trace pairings, deterministic offset, mean--trace cross term, and quadratic mean--covariance
forms. -/
theorem integral_norm_sq_sesquilinear_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (B : Matrix ι ι ℂ) :
    ∫ z, ‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2 ∂properComplexGaussianMeasure m C =
      ‖(C * B).trace‖ ^ 2 + (C * B * (C * Bᴴ)).trace.re + ‖star m ⬝ᵥ (B *ᵥ m)‖ ^ 2 +
        2 * (star (star m ⬝ᵥ (B *ᵥ m)) * (C * B).trace).re +
        (star m ⬝ᵥ ((B * C * Bᴴ) *ᵥ m)).re + (star m ⬝ᵥ ((Bᴴ * C * B) *ᵥ m)).re := by
  have hint := integrable_norm_sq_sesquilinear_properComplexGaussianMeasure m C B
  rw [← map_add_const_properComplexGaussianMeasure m hC] at hint ⊢
  rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  simp_rw [sesquilinear_add, integral_norm_sq_affine_sesquilinear_zero hC
    (star m ⬝ᵥ (B *ᵥ m)) (Bᴴ *ᵥ m) (B *ᵥ m) B]
  have hquad (A : Matrix ι ι ℂ) :
      star (A *ᵥ m) ⬝ᵥ (C *ᵥ (A *ᵥ m)) = star m ⬝ᵥ ((Aᴴ * C * A) *ᵥ m) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad Bᴴ, Matrix.conjTranspose_conjTranspose, hquad B]

/-- The fourth Euclidean norm moment `z ↦ (∑ i, ‖z i‖ ^ 2) ^ 2` is integrable under
`properComplexGaussianMeasure m C` for arbitrary parameters. -/
theorem integrable_sum_norm_sq_pow_two_properComplexGaussianMeasure (m : ι → ℂ)
    (C : Matrix ι ι ℂ) :
    Integrable (fun z : ι → ℂ ↦ (∑ i : ι, ‖z i‖ ^ 2) ^ 2)
      (properComplexGaussianMeasure m C) := by
  simpa only [norm_sq_one_mulVec] using
    integrable_norm_sq_sesquilinear_properComplexGaussianMeasure m C (1 : Matrix ι ι ℂ)

/-- Under `properComplexGaussianMeasure m C` with positive-semidefinite covariance `C`, the
expected squared squared-norm `E[(∑ i, ‖z i‖ ^ 2) ^ 2]` equals
`C.trace.re ^ 2 + (C * C).trace.re + (∑ i, ‖m i‖ ^ 2) ^ 2 +
2 * (∑ i, ‖m i‖ ^ 2) * C.trace.re + 2 * (star m ⬝ᵥ (C *ᵥ m)).re`. -/
theorem integral_sum_norm_sq_pow_two_properComplexGaussianMeasure (m : ι → ℂ)
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∫ z, (∑ i : ι, ‖z i‖ ^ 2) ^ 2 ∂properComplexGaussianMeasure m C =
      C.trace.re ^ 2 + (C * C).trace.re + (∑ i : ι, ‖m i‖ ^ 2) ^ 2 +
        2 * (∑ i : ι, ‖m i‖ ^ 2) * C.trace.re + 2 * (star m ⬝ᵥ (C *ᵥ m)).re := by
  have h := integral_norm_sq_sesquilinear_properComplexGaussianMeasure m hC (1 : Matrix ι ι ℂ)
  have htr : C.trace = ((C.trace.re : ℝ) : ℂ) :=
    trace_eq_ofReal_re_of_isHermitian hC.isHermitian
  simp_rw [norm_sq_one_mulVec] at h
  rw [h]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mulVec,
    dotProduct_self_eq_ofReal_sum_norm_sq]
  rw [htr]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-! ### Collinear-perturbation cross fourth moment -/

/-- For deterministic vectors `m₁, m₂` and real scalar `r`, the squared inner product
`u ↦ ‖star (m₁ + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2` is integrable under
`properComplexGaussianMeasure 0 C`. -/
theorem integrable_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
    (m₁ m₂ : ι → ℂ) (r : ℝ) (C : Matrix ι ι ℂ) :
    Integrable (fun u : ι → ℂ ↦ ‖star (m₁ + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2)
      (properComplexGaussianMeasure 0 C) := by
  simp_rw [dotProduct_collinear_expand]
  exact (((memLp_const _).add ((memLp_two_dotProduct_left 0 (r • m₁) C).add
    (memLp_two_dotProduct_right 0 m₂ C))).add
      (memLp_two_sesquilinear 0 C ((r : ℂ) • 1))).integrable_norm_pow (by positivity)

/-- Under `properComplexGaussianMeasure 0 C` with positive-semidefinite covariance `C`, the
cross fourth moment `E[‖star (m₁ + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2]` of two vectors perturbed by
collinear centered complex Gaussian noise `u` and `r • u` (`r : ℝ`) equals
`‖star m₁ ⬝ᵥ m₂‖ ^ 2 + 2 * r * (star m₁ ⬝ᵥ m₂).re * C.trace.re +
r ^ 2 * (C.trace.re ^ 2 + (C * C).trace.re) +
r ^ 2 * (star m₁ ⬝ᵥ (C *ᵥ m₁)).re + (star m₂ ⬝ᵥ (C *ᵥ m₂)).re`. -/
theorem integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
    (m₁ m₂ : ι → ℂ) (r : ℝ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    ∫ u, ‖star (m₁ + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2 ∂properComplexGaussianMeasure 0 C =
      ‖star m₁ ⬝ᵥ m₂‖ ^ 2 + 2 * r * (star m₁ ⬝ᵥ m₂).re * C.trace.re +
        r ^ 2 * (C.trace.re ^ 2 + (C * C).trace.re) +
        r ^ 2 * (star m₁ ⬝ᵥ (C *ᵥ m₁)).re + (star m₂ ⬝ᵥ (C *ᵥ m₂)).re := by
  let B : Matrix ι ι ℂ := (r : ℂ) • (1 : Matrix ι ι ℂ)
  simp_rw [dotProduct_collinear_expand]
  rw [integral_norm_sq_affine_sesquilinear_zero hC (star m₁ ⬝ᵥ m₂) (r • m₁) m₂ B]
  have htr : C.trace = ((C.trace.re : ℝ) : ℂ) :=
    trace_eq_ofReal_re_of_isHermitian hC.isHermitian
  have hCB : (C * B).trace = ((r * C.trace.re : ℝ) : ℂ) := by
    dsimp only [B]
    conv_lhs => rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr, smul_eq_mul]
    rw [Complex.ofReal_mul]
  have hCBCB : (C * B * (C * Bᴴ)).trace.re = r ^ 2 * (C * C).trace.re := by
    simp only [B, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hp : (star (r • m₁) ⬝ᵥ (C *ᵥ (r • m₁))).re =
      r ^ 2 * (star m₁ ⬝ᵥ (C *ᵥ m₁)).re := by
    have hr : star (r • m₁) = (r : ℂ) • star m₁ := by ext i; simp [Complex.real_smul]
    have hrm : r • m₁ = (r : ℂ) • m₁ := by ext i; simp [Complex.real_smul]
    rw [hr, hrm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hCB, hCBCB, hp]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

/-! ### Active non-vacuity and sharpness witnesses -/

/-- Non-degenerate `Fin 2` positive-definite witness evaluating the second- and fourth-order
sesquilinear, squared-norm, and collinear cross-moment formulas for `g = (1, i)^T`,
`C = I₂ + g gᴴ` with non-zero off-diagonal coupling `C 0 1 = -I`, and non-Hermitian matrix
`B = !![1, 1; 0, 1]`. -/
theorem exists_posDef_finTwo_properComplexGaussian_quadratic_witness :
    ∃ (m m₂ : Fin 2 → ℂ) (C B : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ),
      m ≠ 0 ∧ C 0 1 ≠ 0 ∧ C.PosDef ∧ B ≠ Bᴴ ∧
      (∫ z, (∑ i : Fin 2, ‖z i‖ ^ 2) ∂properComplexGaussianMeasure m C = 6) ∧
      (∫ z, (∑ i : Fin 2, ‖z i‖ ^ 2) ^ 2 ∂properComplexGaussianMeasure m C = 58) ∧
      (∫ z, star z ⬝ᵥ (B *ᵥ z) ∂properComplexGaussianMeasure m C = 6 + 2 * Complex.I) ∧
      (∫ z, ‖star z ⬝ᵥ (B *ᵥ z)‖ ^ 2 ∂properComplexGaussianMeasure m C = 70) ∧
      (∫ u, ‖star (m + u) ⬝ᵥ (m₂ + r • u)‖ ^ 2 ∂properComplexGaussianMeasure 0 C = 175) := by
  let m : Fin 2 → ℂ := ![1, Complex.I]
  let m₂ : Fin 2 → ℂ := ![2, 1]
  let g : Fin 2 → ℂ := ![1, Complex.I]
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.vecMulVec g (star g)
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  have hC_eq : C = !![(2 : ℂ), -Complex.I; Complex.I, 2] := by
    ext i j
    simp only [C, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [g] <;> norm_num
  have hm : m ≠ 0 := by intro h; simpa [m] using congrFun h 0
  have hC01 : C 0 1 ≠ 0 := by simp [hC_eq]
  have hgg_psd : (Matrix.vecMulVec g (star g)).PosSemidef := by
    have hgg_eq :
        Matrix.vecMulVec g (star g) =
          Matrix.of fun i j : Fin 2 ↦ star ((star g) i) * (star g) j := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [hgg_eq]
    exact TauCeti.posSemidef_rankOne (star g)
  have hC_posDef : C.PosDef := Matrix.PosDef.one.add_posSemidef hgg_psd
  have hC : C.PosSemidef := hC_posDef.posSemidef
  have hB : B ≠ Bᴴ := by
    intro h; have h01 := congrFun (congrFun h 0) 1; simp [B] at h01
  refine ⟨m, m₂, C, B, 2, hm, hC01, hC_posDef, hB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_sum_norm_sq_properComplexGaussianMeasure m hC]
    simp [m, hC_eq, Matrix.trace]; norm_num
  · rw [integral_sum_norm_sq_pow_two_properComplexGaussianMeasure m hC]
    simp [m, hC_eq, Matrix.trace, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [integral_sesquilinear_properComplexGaussianMeasure m hC B]
    have hmBm : star m ⬝ᵥ (B *ᵥ m) = 2 + Complex.I := by
      simp [m, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hBCtr : (B * C).trace = 4 + Complex.I := by
      rw [Matrix.trace_mul_comm]
      simp [hC_eq, B, Matrix.trace, Fin.sum_univ_two]; ring
    rw [hmBm, hBCtr]; ring
  · rw [integral_norm_sq_sesquilinear_properComplexGaussianMeasure m hC B]
    have hCBtr : (C * B).trace = 4 + Complex.I := by
      simp [hC_eq, B, Matrix.trace, Fin.sum_univ_two]; ring
    have hCBsq : ‖(C * B).trace‖ ^ 2 = 17 := by
      rw [hCBtr, complex_norm_sq_eq_re_mul_star]; simp; norm_num
    have hCBCB : (C * B * (C * Bᴴ)).trace.re = 14 := by
      simp [hC_eq, B, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      norm_num
    have hmBm : star m ⬝ᵥ (B *ᵥ m) = 2 + Complex.I := by
      simp [m, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hmBmsq : ‖star m ⬝ᵥ (B *ᵥ m)‖ ^ 2 = 5 := by
      rw [hmBm, complex_norm_sq_eq_re_mul_star]; simp; norm_num
    have hcross : (star (star m ⬝ᵥ (B *ᵥ m)) * (C * B).trace).re = 9 := by
      rw [hmBm, hCBtr]; simp; norm_num
    have hq1 : (star m ⬝ᵥ ((B * C * Bᴴ) *ᵥ m)).re = 8 := by
      simp [m, hC_eq, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hq2 : (star m ⬝ᵥ ((Bᴴ * C * B) *ᵥ m)).re = 8 := by
      simp [m, hC_eq, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hCBsq, hCBCB, hmBmsq, hcross, hq1, hq2]
    norm_num
  · rw [integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure m m₂ 2 hC]
    have hmm₂ : star m ⬝ᵥ m₂ = 2 - Complex.I := by
      simp [m, m₂, dotProduct, Fin.sum_univ_two]; ring
    have hmm₂sq : ‖star m ⬝ᵥ m₂‖ ^ 2 = 5 := by
      rw [hmm₂, complex_norm_sq_eq_re_mul_star]; simp; norm_num
    have hmm₂re : (star m ⬝ᵥ m₂).re = 2 := by rw [hmm₂]; simp
    have hCtr : C.trace.re = 4 := by
      simp [hC_eq, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hCCtr : (C * C).trace.re = 10 := by
      simp [hC_eq, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hqm₁ : (star m ⬝ᵥ (C *ᵥ m)).re = 6 := by
      simp [m, hC_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hqm₂ : (star m₂ ⬝ᵥ (C *ᵥ m₂)).re = 10 := by
      simp [m₂, hC_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hmm₂sq, hmm₂re, hCtr, hCCtr, hqm₁, hqm₂]
    norm_num

/-- Sharpness counterexample showing `hC : C.PosSemidef` cannot be omitted from the sesquilinear
and squared-norm expectation identities: for `C = -1` on `Fin 1`, the measure collapses to
`Measure.dirac m`, so both trace correction terms fail. -/
theorem exists_not_posSemidef_properComplexGaussian_quadratic_counterexample (m : Fin 1 → ℂ) :
    ∃ C : Matrix (Fin 1) (Fin 1) ℂ,
      ¬ C.PosSemidef ∧
      properComplexGaussianMeasure m C = Measure.dirac m ∧
      (∫ z, (∑ i : Fin 1, ‖z i‖ ^ 2) ∂properComplexGaussianMeasure m C ≠
        (∑ i : Fin 1, ‖m i‖ ^ 2) + C.trace.re) ∧
      (∫ z, star z ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ z) ∂properComplexGaussianMeasure m C ≠
        star m ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ m) +
          ((1 : Matrix (Fin 1) (Fin 1) ℂ) * C).trace) := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := -1
  have hnot : ¬ C.PosSemidef := by
    intro hC
    have hdiag : 0 ≤ (C 0 0).re := (RCLike.nonneg_iff.mp hC.diag_nonneg).1
    simp [C] at hdiag
    norm_num at hdiag
  have hdirac : properComplexGaussianMeasure m C = Measure.dirac m :=
    properComplexGaussianMeasure_of_not_posSemidef m hnot
  refine ⟨C, hnot, hdirac, ?_, ?_⟩
  · rw [hdirac, integral_dirac]
    simp [C, Matrix.trace]
  · rw [hdirac, integral_dirac]
    intro heq
    have hre := congrArg Complex.re heq
    simp [C, Matrix.trace] at hre

end ProbabilityTheory
