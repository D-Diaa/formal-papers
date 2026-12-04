module

public import PaperLib.Probability.Moments.ProperComplexUnshifted

/-!
# Isotropic Sesquilinear and Squared-Norm Moments of Proper Complex Gaussians

This module establishes second- and fourth-order expectations of sesquilinear forms
`z ↦ ∑ n, u n * star (z n)`, shifted sesquilinear forms `z ↦ a + ∑ n, u n * star (z n)`, and
products with the total squared Euclidean norm `z ↦ ∑ n, ‖z n‖ ^ 2` under the standard isotropic
proper complex Gaussian law `TauCeti.Probability.properComplexGaussianMeasure 0 1`, together with
`ProbabilityTheory.HasLaw` transfer lemmas and a concrete two-dimensional witness.

## Main declarations

- `ProbabilityTheory.integrable_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.integrable_norm_sq_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.integrable_norm_pow_four_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.integrable_sesq_mul_conj_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_sesq_mul_conj_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_norm_pow_four_sesq_stdProperComplexGaussian`
- `ProbabilityTheory.integrable_norm_pow_four_add_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_norm_pow_four_add_sesq_stdProperComplexGaussian`
- `ProbabilityTheory.integrable_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian`,
  `ProbabilityTheory.integrable_sq_sum_norm_sq_stdProperComplexGaussian`,
  `ProbabilityTheory.integral_sq_sum_norm_sq_stdProperComplexGaussian`
- `ProbabilityTheory.HasLaw.integral_sesq_mul_conj_stdProperComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_norm_sq_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_norm_pow_four_sesq_stdProperComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_sq_sum_norm_sq_stdProperComplexGaussian`,
  `ProbabilityTheory.HasLaw.integral_norm_pow_four_add_sesq_stdProperComplexGaussian`
- `ProbabilityTheory.exists_stdProperComplexGaussian_sesq_witness`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Standard Isotropic Complex Gaussian Sesquilinear and Norm-Squared Moments -/

section IsotropicMoments

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl h2) (Or.inl h2'),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2', one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma memLp_sesq_std (u : ι → ℂ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ ∑ n, u n * star (z n)) p
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  memLp_finsetSum Finset.univ fun n _ ↦
    (memLp_apply_properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) n p hp).star.const_mul (u n)

private lemma memLp_sum_norm_sq_std :
    MemLp (fun z : ι → ℂ ↦ ∑ n, ‖z n‖ ^ 2) 2
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  refine memLp_finsetSum Finset.univ fun n _ ↦ ?_
  have h4 := (memLp_apply_properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) n 4 (by simp)).norm
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  simpa only [sq] using h4.fun_mul h4

/-- Integrability of the sesquilinear form `z ↦ ∑ n, u n * star (z n)` under the standard
isotropic proper complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_sesq_stdProperComplexGaussian (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ∑ n, u n * star (z n))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_sesq_std u 1 (by simp)).integrable le_rfl

/-- Integrability of `z ↦ ‖∑ n, u n * star (z n)‖ ^ 2` under the standard isotropic proper
complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_norm_sq_sesq_stdProperComplexGaussian (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 2)
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_sesq_std u 2 (by simp)).integrable_norm_pow (by norm_num)

/-- Integrability of `z ↦ ‖∑ n, u n * star (z n)‖ ^ 4` under the standard isotropic proper
complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_norm_pow_four_sesq_stdProperComplexGaussian (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 4)
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_sesq_std u 4 (by simp)).integrable_norm_pow (by norm_num)

/-- Integrability of `(∑ n, u n * star (z n)) * star (∑ n, v n * star (z n))` under the
standard isotropic proper complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_sesq_mul_conj_stdProperComplexGaussian (u v : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ (∑ n, u n * star (z n)) * star (∑ n, v n * star (z n)))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  (memLp_sesq_std u 2 (by simp)).integrable_mul (memLp_sesq_std v 2 (by simp)).star

/-- Second-order sesquilinear covariance identity under the standard isotropic proper complex
Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_sesq_mul_conj_stdProperComplexGaussian (u v : ι → ℂ) :
    ∫ z, (∑ n, u n * star (z n)) * star (∑ n, v n * star (z n))
        ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ∑ n, u n * star (v n) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hμ : μ = properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) := rfl
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hterm (n m : ι) :
      Integrable (fun z : ι → ℂ ↦ (u n * star (v m)) * (z m * star (z n))) μ :=
    (integrable_mul_conj_properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) m n).const_mul _
  have hsum_m (n : ι) :
      Integrable (fun z : ι → ℂ ↦ ∑ m, (u n * star (v m)) * (z m * star (z n))) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ hterm n m
  have hexp : (fun z : ι → ℂ ↦ (∑ n, u n * star (z n)) * star (∑ n, v n * star (z n))) =
      fun z ↦ ∑ n, ∑ m, (u n * star (v m)) * (z m * star (z n)) := by
    ext z
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [star_mul', star_star]
    ring
  rw [hexp, integral_finsetSum Finset.univ fun n _ ↦ hsum_m n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m _ ↦ hterm n m]
  simp_rw [hμ, integral_const_mul, integral_mul_conj_properComplexGaussianMeasure 0 h1,
    Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hmn; simp [hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Second-order squared-norm identity for a sesquilinear form under the standard isotropic
proper complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_sq_sesq_stdProperComplexGaussian (u : ι → ℂ) :
    ∫ z, ‖∑ n, u n * star (z n)‖ ^ 2 ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ∑ n, ‖u n‖ ^ 2 := by
  have heq : (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 2) =
      fun z ↦ ((∑ n, u n * star (z n)) * star (∑ n, u n * star (z n))).re := by
    ext z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [heq]
  have hre : ∫ z, ((∑ n, u n * star (z n)) * star (∑ n, u n * star (z n))).re
      ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (∫ z, (∑ n, u n * star (z n)) * star (∑ n, u n * star (z n))
        ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)).re := by
    simpa only [RCLike.re_eq_complex_re] using
      integral_re (integrable_sesq_mul_conj_stdProperComplexGaussian u u)
  rw [hre, integral_sesq_mul_conj_stdProperComplexGaussian u u, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Integrability of `z ↦ ‖a + ∑ n, u n * star (z n)‖ ^ 4` under the standard isotropic proper
complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_norm_pow_four_add_sesq_stdProperComplexGaussian (a : ℂ) (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * star (z n)‖ ^ 4)
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
  ((memLp_const a).add (memLp_sesq_std u 4 (by simp))).integrable_norm_pow (by norm_num)

/-- Shifted fourth-moment identity for a sesquilinear form under the standard isotropic proper
complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_pow_four_add_sesq_stdProperComplexGaussian (a : ℂ) (u : ι → ℂ) :
    ∫ z, ‖a + ∑ n, u n * star (z n)‖ ^ 4
        ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      ‖a‖ ^ 4 + 4 * ‖a‖ ^ 2 * (∑ n, ‖u n‖ ^ 2) + 2 * (∑ n, ‖u n‖ ^ 2) ^ 2 := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  let L : Matrix (Fin 1) ι ℂ := Matrix.of fun _ n ↦ star (u n)
  let c : Fin 1 → ℂ := fun _ ↦ star a
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hL : (L * (1 : Matrix ι ι ℂ) * Lᴴ).PosSemidef := h1.mul_mul_conjTranspose_same L
  have hmap : μ.map (fun z ↦ L *ᵥ z + c) =
      properComplexGaussianMeasure c (L * (1 : Matrix ι ι ℂ) * Lᴴ) := by
    simpa only [Matrix.mulVec_zero, zero_add] using
      map_affine_properComplexGaussianMeasure (0 : ι → ℂ) h1 L c
  have hnorm : (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * star (z n)‖ ^ 4) =
      fun z ↦ ‖(L *ᵥ z + c) 0‖ ^ 4 := by
    ext z
    have hconj : star (a + ∑ n, u n * star (z n)) = (L *ᵥ z + c) 0 := by
      simp only [L, c, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        star_add, star_sum, star_mul', star_star]
      rw [add_comm]
    rw [← norm_star, hconj]
  have hcov : ((L * (1 : Matrix ι ι ℂ) * Lᴴ) 0 0).re = ∑ n, ‖u n‖ ^ 2 := by
    rw [Matrix.mul_one, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [L, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_conj, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm]
  have hint_map : ∫ z, ‖(L *ᵥ z + c) 0‖ ^ 4 ∂μ =
      ∫ w : Fin 1 → ℂ, ‖w 0‖ ^ 4 ∂(μ.map (fun z ↦ L *ᵥ z + c)) := by
    rw [integral_map (by fun_prop) (by
      rw [hmap]
      exact (integrable_norm_pow_four_eval_properComplexGaussianMeasure
        c (L * (1 : Matrix ι ι ℂ) * Lᴴ) 0).aestronglyMeasurable)]
  rw [hint_map, hmap, integral_norm_pow_four_eval_properComplexGaussianMeasure c hL 0, hcov]
  simp only [c, norm_star]

/-- Fourth-moment identity for a sesquilinear form under the standard isotropic proper complex
Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_pow_four_sesq_stdProperComplexGaussian (u : ι → ℂ) :
    ∫ z, ‖∑ n, u n * star (z n)‖ ^ 4 ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      2 * (∑ n, ‖u n‖ ^ 2) ^ 2 := by
  simpa only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_mul] using
    integral_norm_pow_four_add_sesq_stdProperComplexGaussian (0 : ℂ) u

/-- Integrability of `z ↦ ‖∑ n, u n * star (z n)‖ ^ 2 * (∑ r, ‖z r‖ ^ 2)` under the standard
isotropic proper complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian (u : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 2 * (∑ r, ‖z r‖ ^ 2))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  have h1 : MemLp (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 2) 2
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
    have h4 := (memLp_sesq_std u 4 (by simp)).norm
    have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    simpa only [sq] using h4.fun_mul h4
  exact h1.integrable_mul memLp_sum_norm_sq_std

/-- Mixed fourth-order expectation between a sesquilinear form and the total squared norm under
the standard isotropic proper complex Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian (u : ι → ℂ) :
    ∫ z, ‖∑ n, u n * star (z n)‖ ^ 2 * (∑ r, ‖z r‖ ^ 2)
        ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (Fintype.card ι + 1 : ℝ) * ∑ n, ‖u n‖ ^ 2 := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hμ : μ = properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) := rfl
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  let term : ι → ι → ι → (ι → ℂ) → ℂ := fun n m r z ↦
    (u n * star (u m)) * (z m * star (z n) * z r * star (z r))
  have hterm (n m r : ι) : Integrable (term n m r) μ :=
    (integrable_mul_conj_mul_conj_properComplexGaussianMeasure
      0 (1 : Matrix ι ι ℂ) m n r r).const_mul _
  have hsum_r (n m : ι) : Integrable (fun z ↦ ∑ r, term n m r z) μ :=
    integrable_finsetSum Finset.univ fun r _ ↦ hterm n m r
  have hsum_m (n : ι) : Integrable (fun z ↦ ∑ m, ∑ r, term n m r z) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦ hsum_r n m
  have hsum_n : Integrable (fun z ↦ ∑ n, ∑ m, ∑ r, term n m r z) μ :=
    integrable_finsetSum Finset.univ fun n _ ↦ hsum_m n
  have hexp : (fun z : ι → ℂ ↦ ‖∑ n, u n * star (z n)‖ ^ 2 * (∑ r, ‖z r‖ ^ 2)) =
      fun z ↦ (∑ n, ∑ m, ∑ r, term n m r z).re := by
    ext z
    have hnorm : ((‖∑ a, u a * star (z a)‖ ^ 2 : ℝ) : ℂ) =
        (∑ a, u a * star (z a)) * star (∑ b, u b * star (z b)) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsum_norm : ((∑ c, ‖z c‖ ^ 2 : ℝ) : ℂ) = ∑ c, z c * star (z c) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hprod : ((‖∑ a, u a * star (z a)‖ ^ 2 * (∑ c, ‖z c‖ ^ 2) : ℝ) : ℂ) =
        ∑ n, ∑ m, ∑ r, term n m r z := by
      calc
        ((‖∑ a, u a * star (z a)‖ ^ 2 * (∑ c, ‖z c‖ ^ 2) : ℝ) : ℂ)
          = ((∑ a, u a * star (z a)) * (∑ b, star (u b) * z b)) * (∑ c, z c * star (z c)) := by
              rw [Complex.ofReal_mul, hnorm, hsum_norm, star_sum]
              simp only [star_mul', star_star]
        _ = ∑ a, ((u a * star (z a)) * (∑ b, star (u b) * z b)) * (∑ c, z c * star (z c)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ a, ∑ b, ∑ c, term a b c z := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [mul_assoc (u a * star (z a)), Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              dsimp only [term]
              ring
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re hprod)
  have hre : ∫ z, (∑ n, ∑ m, ∑ r, term n m r z).re ∂μ =
      (∫ z, ∑ n, ∑ m, ∑ r, term n m r z ∂μ).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hsum_n
  have hint_complex : ∫ z, ∑ n, ∑ m, ∑ r, term n m r z ∂μ =
      ∑ n, (((Fintype.card ι : ℂ) + 1) * (u n * star (u n))) := by
    rw [integral_finsetSum Finset.univ fun n _ ↦ hsum_m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m _ ↦ hsum_r n m]
    have hinner (m : ι) : ∫ z, ∑ r, term n m r z ∂μ =
        (u n * star (u m)) * (((Fintype.card ι : ℂ) + 1) * (if m = n then 1 else 0)) := by
      rw [integral_finsetSum Finset.univ fun r _ ↦ hterm n m r]
      simp_rw [hμ, term, integral_const_mul,
        integral_mul_conj_mul_conj_properComplexGaussianMeasure 0 h1 m n _ _,
        Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply]
      rw [← Finset.mul_sum]
      congr 1
      simp only [star_zero, zero_mul, zero_add, ite_true, mul_one]
      have hsum_one : ∑ _ : ι, (if m = n then (1 : ℂ) else 0) =
          (Fintype.card ι : ℂ) * (if m = n then 1 else 0) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsum_delta : ∑ r : ι, (if m = r then (1 : ℂ) else 0) * (if r = n then 1 else 0) =
          if m = n then 1 else 0 := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Ne.symm hrm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [Finset.sum_add_distrib, hsum_one, hsum_delta]
      ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single n]
    · simp [mul_comm, mul_left_comm]
    · intro m _ hmn; simp [hmn]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  rw [hexp, hre, hint_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hun : u n * star (u n) = ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcard : ((Fintype.card ι : ℂ) + 1) = (((Fintype.card ι + 1 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hun, hcard, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability of `z ↦ (∑ n, ‖z n‖ ^ 2) ^ 2` under the standard isotropic proper complex
Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integrable_sq_sum_norm_sq_stdProperComplexGaussian :
    Integrable (fun z : ι → ℂ ↦ (∑ n, ‖z n‖ ^ 2) ^ 2)
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  have h : Integrable (fun z : ι → ℂ ↦ (∑ n, ‖z n‖ ^ 2) * (∑ n, ‖z n‖ ^ 2))
      (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) :=
    memLp_sum_norm_sq_std.integrable_mul memLp_sum_norm_sq_std
  simpa only [sq] using h

/-- Second moment of the total squared Euclidean norm under the standard isotropic proper complex
Gaussian law `properComplexGaussianMeasure 0 1`. -/
theorem integral_sq_sum_norm_sq_stdProperComplexGaussian :
    ∫ z, (∑ n, ‖z n‖ ^ 2) ^ 2 ∂properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (Fintype.card ι : ℝ) * (Fintype.card ι + 1) := by
  let μ := properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  have hμ : μ = properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ) := rfl
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hterm (n k : ι) : Integrable (fun z : ι → ℂ ↦ ‖z n‖ ^ 2 * ‖z k‖ ^ 2) μ :=
    integrable_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) n k
  have hsum_k (n : ι) : Integrable (fun z : ι → ℂ ↦ ∑ k, ‖z n‖ ^ 2 * ‖z k‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm n k
  have hexp : (fun z : ι → ℂ ↦ (∑ n, ‖z n‖ ^ 2) ^ 2) =
      fun z ↦ ∑ n, ∑ k, ‖z n‖ ^ 2 * ‖z k‖ ^ 2 := by
    ext z; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_finsetSum Finset.univ fun n _ ↦ hsum_k n]
  have hinner (n : ι) :
      ∫ z, ∑ k, ‖z n‖ ^ 2 * ‖z k‖ ^ 2 ∂μ = (Fintype.card ι : ℝ) + 1 := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm n k]
    have hterm_eq (k : ι) :
        ∫ z, ‖z n‖ ^ 2 * ‖z k‖ ^ 2 ∂μ = 1 + if k = n then (1 : ℝ) else 0 := by
      rw [hμ, integral_norm_sq_mul_norm_sq_eval_properComplexGaussianMeasure 0 h1]
      by_cases hkn : k = n <;> simp [hkn, Matrix.one_apply]
    simp_rw [hterm_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section HasLawIsotropic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ}

/-- Random-variable integrability of `ω ↦ ∑ n, u n * star (Z ω n)` when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    Integrable (fun ω ↦ ∑ n, u n * star (Z ω n)) P :=
  hZ.integrable_fun_comp (ProbabilityTheory.integrable_sesq_stdProperComplexGaussian u)

/-- Random-variable integrability of `ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 2` when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_norm_sq_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    Integrable (fun ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 2) P :=
  hZ.integrable_fun_comp (ProbabilityTheory.integrable_norm_sq_sesq_stdProperComplexGaussian u)

/-- Random-variable integrability of `ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 4` when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_norm_pow_four_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    Integrable (fun ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 4) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_pow_four_sesq_stdProperComplexGaussian u)

/-- Random-variable integrability of
`ω ↦ (∑ n, u n * star (Z ω n)) * star (∑ n, v n * star (Z ω n))` when `Z` has standard isotropic
proper complex Gaussian law. -/
theorem HasLaw.integrable_sesq_mul_conj_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u v : ι → ℂ) :
    Integrable (fun ω ↦ (∑ n, u n * star (Z ω n)) * star (∑ n, v n * star (Z ω n))) P :=
  hZ.integrable_fun_comp (ProbabilityTheory.integrable_sesq_mul_conj_stdProperComplexGaussian u v)

/-- Random-variable second-order sesquilinear covariance identity when `Z` has standard isotropic
proper complex Gaussian law. -/
theorem HasLaw.integral_sesq_mul_conj_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u v : ι → ℂ) :
    ∫ ω, (∑ n, u n * star (Z ω n)) * star (∑ n, v n * star (Z ω n)) ∂P =
      ∑ n, u n * star (v n) :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_sesq_mul_conj_stdProperComplexGaussian
      u v).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_sesq_mul_conj_stdProperComplexGaussian u v)

/-- Random-variable second-order squared-norm identity for a sesquilinear form when `Z` has
standard isotropic proper complex Gaussian law. -/
theorem HasLaw.integral_norm_sq_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    ∫ ω, ‖∑ n, u n * star (Z ω n)‖ ^ 2 ∂P = ∑ n, ‖u n‖ ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_sq_sesq_stdProperComplexGaussian
      u).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_sq_sesq_stdProperComplexGaussian u)

/-- Random-variable fourth-moment identity for a sesquilinear form when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integral_norm_pow_four_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    ∫ ω, ‖∑ n, u n * star (Z ω n)‖ ^ 4 ∂P = 2 * (∑ n, ‖u n‖ ^ 2) ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_pow_four_sesq_stdProperComplexGaussian
      u).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_pow_four_sesq_stdProperComplexGaussian u)

/-- Random-variable integrability of `ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 2 * (∑ r, ‖Z ω r‖ ^ 2)`
when `Z` has standard isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    Integrable (fun ω ↦ ‖∑ n, u n * star (Z ω n)‖ ^ 2 * (∑ r, ‖Z ω r‖ ^ 2)) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian u)

/-- Random-variable mixed fourth-order expectation between a sesquilinear form and the total
squared norm when `Z` has standard isotropic proper complex Gaussian law. -/
theorem HasLaw.integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (u : ι → ℂ) :
    ∫ ω, ‖∑ n, u n * star (Z ω n)‖ ^ 2 * (∑ r, ‖Z ω r‖ ^ 2) ∂P =
      (Fintype.card ι + 1 : ℝ) * ∑ n, ‖u n‖ ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian
      u).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian u)

/-- Random-variable integrability of `ω ↦ (∑ n, ‖Z ω n‖ ^ 2) ^ 2` when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_sq_sum_norm_sq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) :
    Integrable (fun ω ↦ (∑ n, ‖Z ω n‖ ^ 2) ^ 2) P :=
  hZ.integrable_fun_comp ProbabilityTheory.integrable_sq_sum_norm_sq_stdProperComplexGaussian

/-- Random-variable second moment of the total squared Euclidean norm when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integral_sq_sum_norm_sq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) :
    ∫ ω, (∑ n, ‖Z ω n‖ ^ 2) ^ 2 ∂P = (Fintype.card ι : ℝ) * (Fintype.card ι + 1) :=
  (hZ.integral_comp
    ProbabilityTheory.integrable_sq_sum_norm_sq_stdProperComplexGaussian.aestronglyMeasurable).trans
    ProbabilityTheory.integral_sq_sum_norm_sq_stdProperComplexGaussian

/-- Random-variable integrability of `ω ↦ ‖a + ∑ n, u n * star (Z ω n)‖ ^ 4` when `Z` has
standard isotropic proper complex Gaussian law. -/
theorem HasLaw.integrable_norm_pow_four_add_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (a : ℂ) (u : ι → ℂ) :
    Integrable (fun ω ↦ ‖a + ∑ n, u n * star (Z ω n)‖ ^ 4) P :=
  hZ.integrable_fun_comp
    (ProbabilityTheory.integrable_norm_pow_four_add_sesq_stdProperComplexGaussian a u)

/-- Random-variable shifted fourth-moment identity for a sesquilinear form when `Z` has standard
isotropic proper complex Gaussian law. -/
theorem HasLaw.integral_norm_pow_four_add_sesq_stdProperComplexGaussian
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) P) (a : ℂ) (u : ι → ℂ) :
    ∫ ω, ‖a + ∑ n, u n * star (Z ω n)‖ ^ 4 ∂P =
      ‖a‖ ^ 4 + 4 * ‖a‖ ^ 2 * (∑ n, ‖u n‖ ^ 2) + 2 * (∑ n, ‖u n‖ ^ 2) ^ 2 :=
  (hZ.integral_comp
    (ProbabilityTheory.integrable_norm_pow_four_add_sesq_stdProperComplexGaussian
      a u).aestronglyMeasurable).trans
    (ProbabilityTheory.integral_norm_pow_four_add_sesq_stdProperComplexGaussian a u)

end HasLawIsotropic

end IsotropicMoments

/-! ### Active Two-Dimensional Isotropic Witness -/

/-- Active non-vacuity witness on `Fin 2` for standard isotropic proper complex Gaussian
sesquilinear and squared-norm fourth-moment identities at `u = ![1, I]` and `a = 2`. -/
theorem exists_stdProperComplexGaussian_sesq_witness :
    ∃ (u : Fin 2 → ℂ) (a : ℂ),
      u ≠ 0 ∧ a ≠ 0 ∧
      ∫ z, ‖∑ n, u n * star (z n)‖ ^ 4
          ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 8 ∧
      ∫ z, ‖∑ n, u n * star (z n)‖ ^ 2 * (∑ r, ‖z r‖ ^ 2)
          ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 6 ∧
      ∫ z, (∑ n, ‖z n‖ ^ 2) ^ 2
          ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 6 ∧
      ∫ z, ‖a + ∑ n, u n * star (z n)‖ ^ 4
          ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 56 := by
  let u : Fin 2 → ℂ := ![1, Complex.I]
  let a : ℂ := 2
  have hu_ne : u ≠ 0 := by intro h; have h0 := congrFun h 0; simp [u] at h0
  have ha_ne : a ≠ 0 := by norm_num [a]
  have hu_sum : ∑ n : Fin 2, ‖u n‖ ^ 2 = 2 := by rw [Fin.sum_univ_two]; simp [u]; norm_num
  have ha_norm : ‖a‖ = 2 := by simp [a]
  refine ⟨u, a, hu_ne, ha_ne, ?_, ?_, ?_, ?_⟩
  · rw [integral_norm_pow_four_sesq_stdProperComplexGaussian u, hu_sum]; norm_num
  · rw [integral_norm_sq_sesq_mul_sum_norm_sq_stdProperComplexGaussian u, hu_sum,
      Fintype.card_fin]; norm_num
  · rw [integral_sq_sum_norm_sq_stdProperComplexGaussian (ι := Fin 2), Fintype.card_fin]; norm_num
  · rw [integral_norm_pow_four_add_sesq_stdProperComplexGaussian a u, hu_sum, ha_norm]; norm_num

end ProbabilityTheory
