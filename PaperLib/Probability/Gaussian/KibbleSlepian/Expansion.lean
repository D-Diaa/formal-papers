module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# The Kibble–Slepian Expansion of Multivariate Gaussian Densities

Fourier-analytic derivation of the $n$-dimensional Kibble–Slepian expansion for a centered
multivariate Gaussian density with unit-diagonal covariance `S`, its $L^2(\gamma^\iota)$ Hermite
chaos expansion, necessary support conditions for Hermite chaos coefficients, and a sharp 3D
equicorrelation counterexample (`ρ = 4 / 5`). All declarations are proved using only standard Lean
axioms.

## Main definitions

* `PaperLib.Matrix.offDiagModulus`: off-diagonal modulus matrix of a real square matrix.
* `PaperLib.ProbabilityTheory.StrictPair`: ordered index pairs `(fst, snd)` with `fst < snd`.
* `PaperLib.ProbabilityTheory.strictPairDeg`: coordinate degree induced by `w : StrictPair ι → ℕ`.

## Main results

* `PaperLib.Matrix.isSymm_offDiagModulus`, `PaperLib.Matrix.posDef_of_one_sub_offDiagModulus`,
  `PaperLib.Matrix.two_smul_one_sub_posDef_of_one_sub_offDiagModulus`,
  `PaperLib.Matrix.two_smul_inv_sub_one_posDef_of_posDef`,
  `PaperLib.Matrix.PosDef.exists_lower_bound_norm_sq`: comparison matrix and quadratic bounds.
* `PaperLib.Real.integral_neg_I_mul_pow_mul_cexp_gaussian`,
  `PaperLib.ProbabilityTheory.integral_cexp_inner_mul_neg_quad`: Hermite and Gaussian Fourier
  inversion identities.
* `PaperLib.ProbabilityTheory.hasSum_kibbleSlepian_multivariateGaussianPDFReal`,
  `PaperLib.ProbabilityTheory.hasSum_kibbleSlepian_ratio`,
  `PaperLib.ProbabilityTheory.memLp_two_multivariateGaussianPDFReal_div_pi`,
  `PaperLib.ProbabilityTheory.hasSum_toLp_multivariateGaussianPDFReal_div_pi`,
  `PaperLib.ProbabilityTheory.integral_prod_hermite_multivariateGaussian_eq_zero_of_odd`,
  `PaperLib.ProbabilityTheory.integral_prod_hermite_multivariateGaussian_eq_zero_of_lt`:
  Kibble–Slepian expansion, $L^2(\gamma^\iota)$ chaos expansion, and Hermite moment vanishing.
* `PaperLib.ProbabilityTheory.exists_posDef_unitDiag_not_memLp_two_and_kibbleSlepian_diverges`:
  sharp 3D equicorrelation counterexample (`ρ = 4 / 5`).

## References

* W. F. Kibble, *An extension of a theorem of Mehler's on Hermite polynomials*,
  Math. Proc. Cambridge Philos. Soc. 41 (1945), 12–15, DOI: 10.1017/S0305004100022313.
* D. Slepian, *On the Symmetrized Kronecker Power of a Matrix and Extensions of Mehler's Formula
  for Hermite Polynomials*, SIAM J. Math. Anal. 3 (1972), 606–616, DOI: 10.1137/0503060.
* V. I. Bogachev, *Measure Theory*, Springer (2007), DOI: 10.1007/978-3-540-34514-5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixOrder Nat NNReal Real
  RealInnerProductSpace Topology

/-! ### 1. Off-Diagonal Modulus Matrix and Positive-Definite Bounds -/

namespace PaperLib.Matrix

open _root_.Matrix

section OffDiagModulus

variable {ι : Type*} [DecidableEq ι]

/-- Off-diagonal modulus matrix of a real square matrix `S`: zero on the diagonal and `|S i j|`
off the diagonal. -/
def offDiagModulus (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else |S i j|

private lemma offDiagModulus_def (S : Matrix ι ι ℝ) :
    offDiagModulus S = Matrix.of fun i j ↦ if i = j then 0 else |S i j| := by
  rw [offDiagModulus]

/-- Entrywise evaluation of `PaperLib.Matrix.offDiagModulus`. -/
lemma offDiagModulus_apply (S : Matrix ι ι ℝ) (i j : ι) :
    offDiagModulus S i j = if i = j then 0 else |S i j| := by
  rw [offDiagModulus_def, Matrix.of_apply]

/-- The off-diagonal modulus matrix of a symmetric real matrix is symmetric. -/
lemma isSymm_offDiagModulus {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (offDiagModulus S).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, offDiagModulus_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rw [hS.apply j i]

/-- A real symmetric matrix with unit diagonal whose comparison matrix `1 - offDiagModulus S` is
positive definite is itself positive definite. -/
theorem posDef_of_one_sub_offDiagModulus {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm)
    (hdiag : ∀ i, S i i = 1) (hdom : (1 - offDiagModulus S).PosDef) : S.PosDef := by
  refine ⟨isHermitian_iff_isSymm.mpr hS_symm, fun x hx ↦ ?_⟩
  let y : ι →₀ ℝ := x.mapRange abs abs_zero
  have hy_ne : y ≠ 0 := fun hy ↦ hx <| Finsupp.ext fun i ↦
    abs_eq_zero.mp (by simpa [y] using DFunLike.congr_fun hy i)
  have hpos : 0 < y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (1 - offDiagModulus S) i j * yj :=
    hdom.2 hy_ne
  have hysum :
      (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (1 - offDiagModulus S) i j * yj) =
        x.sum fun i xi ↦ x.sum fun j xj ↦ |xi| * (1 - offDiagModulus S) i j * |xj| := by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp [star_trivial]
  rw [hysum] at hpos
  refine lt_of_lt_of_le hpos (Finsupp.sum_le_sum fun i _ ↦ Finsupp.sum_le_sum fun j _ ↦ ?_)
  by_cases hij : i = j
  · subst hij
    simp [offDiagModulus_apply, hdiag i, star_trivial, ← sq, sq_abs]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, offDiagModulus_apply, ite_eq_right hij,
      zero_sub, mul_neg, neg_mul, star_trivial]
    have h1 : -(x i * S i j * x j) ≤ |x i| * |S i j| * |x j| := by
      calc -(x i * S i j * x j) ≤ |x i * S i j * x j| := neg_le_abs _
        _ = |x i| * |S i j| * |x j| := by rw [abs_mul, abs_mul]
    linarith

/-- Under `(1 - offDiagModulus S).PosDef`, symmetry, and unit diagonal, the matrix `2 • 1 - S` is
also positive definite. -/
theorem two_smul_one_sub_posDef_of_one_sub_offDiagModulus {S : Matrix ι ι ℝ}
    (hS_symm : S.IsSymm) (hdiag : ∀ i, S i i = 1) (hdom : (1 - offDiagModulus S).PosDef) :
    (2 • (1 : Matrix ι ι ℝ) - S).PosDef := by
  let M : Matrix ι ι ℝ := 2 • (1 : Matrix ι ι ℝ) - S
  have hM_symm : M.IsSymm := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      hS_symm.apply j i]
    split_ifs <;> simp_all [eq_comm]
  have hM_diag : ∀ i, M i i = 1 := fun i ↦ by simp [M, two_smul, hdiag i]
  have hM_off : offDiagModulus M = offDiagModulus S := by
    ext i j
    simp only [offDiagModulus_apply]
    split_ifs with hij
    · rfl
    · simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
        zero_sub, abs_neg]
  exact posDef_of_one_sub_offDiagModulus hM_symm hM_diag (hM_off ▸ hdom)

end OffDiagModulus

/-- If `S` and `2 • 1 - S` are positive definite, then `2 • S⁻¹ - 1` is positive definite. -/
theorem two_smul_inv_sub_one_posDef_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (h2S : (2 • (1 : Matrix ι ι ℝ) - S).PosDef) :
    (2 • S⁻¹ - (1 : Matrix ι ι ℝ)).PosDef := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : R.det ≠ 0 := by
    rw [show R.det = √S.det by simpa [R] using hS.posSemidef.det_sqrt]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hRinv_pd : R⁻¹.PosDef := (hR_psd.posDef_iff_det_ne_zero.mpr hR_det).inv
  have hconj : ((R⁻¹)ᴴ * (2 • (1 : Matrix ι ι ℝ) - S) * R⁻¹).PosDef :=
    h2S.conjTranspose_mul_mul_same hRinv_pd.mulVec_injective
  have hRinv_H : (R⁻¹)ᴴ = R⁻¹ := hRinv_pd.isHermitian.eq
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR_det)
  have hmul_Rinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det)
  have hSinv_eq : R⁻¹ * R⁻¹ = S⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc S * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hRR]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_Rinv, Matrix.mul_one, hmul_Rinv]
  have heq : (R⁻¹)ᴴ * (2 • (1 : Matrix ι ι ℝ) - S) * R⁻¹ = 2 • S⁻¹ - (1 : Matrix ι ι ℝ) := by
    rw [hRinv_H, two_smul, two_smul, ← hRR]
    calc R⁻¹ * ((1 + 1) - R * R) * R⁻¹
        = (R⁻¹ * 1 + R⁻¹ * 1 - R⁻¹ * (R * R)) * R⁻¹ := by simp only [Matrix.mul_sub, Matrix.mul_add]
      _ = R⁻¹ * R⁻¹ + R⁻¹ * R⁻¹ - (R⁻¹ * R) * (R * R⁻¹) := by
          simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = (R * R)⁻¹ + (R * R)⁻¹ - 1 := by rw [hRR, hSinv_eq, hRinv_mul, hmul_Rinv, Matrix.one_mul]
  rwa [← heq]

/-- Every real positive-definite matrix admits a strictly positive quadratic lower bound
`c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫` on `EuclideanSpace ℝ ι`. -/
theorem PosDef.exists_lower_bound_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  obtain ⟨c, _, hc, _, hbound⟩ := TauCeti.exists_uniform_quadratic_bounds (X := Unit)
    (fun _ ↦ M) continuous_const (fun _ ↦ hM)
  refine ⟨c, hc, fun x ↦ (hbound () x).1.trans_eq ?_⟩
  rw [Matrix.toQuadraticForm'_apply, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.inner_toEuclideanCLM M x x).symm

end PaperLib.Matrix

/-! ### 2. Univariate Hermite and Multivariate Gaussian Fourier Integrals -/

namespace PaperLib.Real

private lemma integrable_neg_I_mul_pow_mul_cexp_gaussian (n : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ ↦ (-Complex.I * (t : ℂ)) ^ n *
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ) - ((t : ℂ) ^ 2) / 2)) := by
  have hdom : Integrable (fun t : ℝ ↦
      (Polynomial.X ^ n : Polynomial ℝ).eval t * Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0)))) :=
    TauCeti.integrable_eval_mul_gaussianEnvelope 0 (Polynomial.X ^ n) (w := 1) one_ne_zero
  refine hdom.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hre : (Complex.I * (x : ℂ) * (t : ℂ) - ((t : ℂ) ^ 2) / 2).re = -t ^ 2 / 2 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, zero_sub, Complex.div_ofNat_re,
      sq, Complex.mul_re]
    ring
  rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_exp, hre, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, Polynomial.eval_pow,
    Polynomial.eval_X, abs_pow, sub_zero, NNReal.coe_one, mul_one, abs_of_pos (Real.exp_pos _),
    neg_div]

/-- **Univariate Hermite Fourier integral identity.** For every degree `n : ℕ` and `x : ℝ`,
`(2 * π)⁻¹ * ∫ t, (-I * t) ^ n * exp (I * x * t - t ^ 2 / 2) dt = H_n(x) * φ(x)`, where `H_n`
is `Polynomial.hermite n` and `φ = ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem integral_neg_I_mul_pow_mul_cexp_gaussian (n : ℕ) (x : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ n *
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ) - ((t : ℂ) ^ 2) / 2) =
      (Polynomial.aeval x (Polynomial.hermite n) *
        ProbabilityTheory.gaussianPDFReal 0 1 x : ℂ) := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ) - ((t : ℂ) ^ 2) / 2)
  let F : ℕ → ℂ := fun m ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ m * E t
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * (Complex.I * (x : ℂ) - (t : ℂ))) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa using (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal
    exact ((hs.const_mul (Complex.I * (x : ℂ))).sub (hsq.div_const 2)).cexp.congr_deriv (by
      simp only [E, Pi.sub_apply, mul_one, div_eq_mul_inv]; ring)
  have hF0 : F 0 = (ProbabilityTheory.gaussianPDFReal 0 1 x : ℂ) := by
    have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) x
    rw [charFun_apply_real,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero] at hcf
    simp only [Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
      Complex.ofReal_one, one_mul, zero_sub] at hcf
    have hgauss : (fun t : ℝ ↦ (ProbabilityTheory.gaussianPDFReal 0 1 t : ℂ) *
          Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * E t := by
      ext t
      rw [TauCeti.Probability.gaussianPDFReal_zero_one t]
      push_cast; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [hgauss, integral_const_mul] at hcf
    have hmul := congrArg (fun z : ℂ ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * z) hcf
    rw [← mul_assoc, ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)] at hmul
    push_cast at hmul
    simpa [F, E, TauCeti.Probability.gaussianPDFReal_zero_one x, mul_comm, mul_left_comm,
      mul_assoc] using hmul
  have hF1 : F 1 = (x : ℂ) * F 0 := by
    have hderiv : ∀ t : ℝ, HasDerivAt E
        (Complex.I * ((x : ℂ) * E t - (-Complex.I * (t : ℂ)) * E t)) t := fun t ↦
      (hE_deriv t).congr_deriv (by
        have hi : Complex.I * (-Complex.I) = 1 := by simp
        calc E t * (Complex.I * (x : ℂ) - (t : ℂ))
            = E t * (Complex.I * (x : ℂ) - Complex.I * (-Complex.I) * (t : ℂ)) := by
              rw [hi, one_mul]
          _ = _ := by ring)
    have h0 := integrable_neg_I_mul_pow_mul_cexp_gaussian 0 x
    have h1 := integrable_neg_I_mul_pow_mul_cexp_gaussian 1 x
    simp only [pow_zero, one_mul, pow_one] at h0 h1
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      (((h0.const_mul (x : ℂ)).sub h1).const_mul Complex.I) h0
    rw [integral_const_mul, mul_eq_zero] at hzero
    have hint := hzero.resolve_left Complex.I_ne_zero
    rw [integral_sub (h0.const_mul (x : ℂ)) h1, integral_const_mul, sub_eq_zero] at hint
    dsimp only [F]; simp only [pow_one, pow_zero, one_mul]; rw [← hint, mul_left_comm]
  have hrec : ∀ m : ℕ, F (m + 2) = (x : ℂ) * F (m + 1) - ((m + 1 : ℕ) : ℂ) * F m := by
    intro m
    let g : ℝ → ℂ := fun t ↦ (-Complex.I * (t : ℂ)) ^ (m + 1) * E t
    have hderiv : ∀ t : ℝ, HasDerivAt g
        (Complex.I * (-((m + 1 : ℕ) : ℂ) * ((-Complex.I * (t : ℂ)) ^ m * E t) +
          (x : ℂ) * ((-Complex.I * (t : ℂ)) ^ (m + 1) * E t) -
          (-Complex.I * (t : ℂ)) ^ (m + 2) * E t)) t := fun t ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (s : ℂ)) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (-Complex.I * (t : ℂ)) ^ m * (-Complex.I * 1)) t :=
        (((hasDerivAt_pow (m + 1) (-Complex.I * (t : ℂ))).comp (t : ℂ)
          ((hasDerivAt_id' (t : ℂ)).const_mul (-Complex.I))).comp_ofReal).congr_deriv
          (by simp)
      refine (hpow.mul (hE_deriv t)).congr_deriv ?_
      have hi : Complex.I * (-Complex.I) = 1 := by simp
      calc ((m + 1 : ℕ) : ℂ) * (-Complex.I * (t : ℂ)) ^ m * (-Complex.I * 1) * E t +
            (-Complex.I * (t : ℂ)) ^ (m + 1) * (E t * (Complex.I * (x : ℂ) - (t : ℂ)))
          = ((m + 1 : ℕ) : ℂ) * (-Complex.I * (t : ℂ)) ^ m * (-Complex.I) * E t +
              (-Complex.I * (t : ℂ)) ^ (m + 1) *
                (E t * (Complex.I * (x : ℂ) - Complex.I * (-Complex.I) * (t : ℂ))) := by
            rw [mul_one, hi, one_mul]
        _ = _ := by rw [pow_succ (-Complex.I * (t : ℂ)) (m + 1)]; ring
    have hm0 := integrable_neg_I_mul_pow_mul_cexp_gaussian m x
    have hm1 := integrable_neg_I_mul_pow_mul_cexp_gaussian (m + 1) x
    have hm2 := integrable_neg_I_mul_pow_mul_cexp_gaussian (m + 2) x
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      ((((hm0.const_mul (-((m + 1 : ℕ) : ℂ))).add (hm1.const_mul (x : ℂ))).sub hm2).const_mul
        Complex.I) hm1
    rw [integral_const_mul, mul_eq_zero] at hzero
    have hint := hzero.resolve_left Complex.I_ne_zero
    have hm01 : Integrable (fun t : ℝ ↦
        -((m + 1 : ℕ) : ℂ) * ((-Complex.I * (t : ℂ)) ^ m * E t) +
          (x : ℂ) * ((-Complex.I * (t : ℂ)) ^ (m + 1) * E t)) :=
      (hm0.const_mul (-((m + 1 : ℕ) : ℂ))).add (hm1.const_mul (x : ℂ))
    change ∫ t : ℝ, (-((m + 1 : ℕ) : ℂ) * ((-Complex.I * (t : ℂ)) ^ m * E t) +
        (x : ℂ) * ((-Complex.I * (t : ℂ)) ^ (m + 1) * E t)) -
        (-Complex.I * (t : ℂ)) ^ (m + 2) * E t = 0 at hint
    rw [integral_sub hm01 hm2, integral_add (hm0.const_mul _) (hm1.const_mul _),
      integral_const_mul, integral_const_mul, sub_eq_zero] at hint
    dsimp only [F]; rw [← hint]; ring
  have hpair : ∀ m : ℕ,
      F m = (Polynomial.aeval x (Polynomial.hermite m) *
          ProbabilityTheory.gaussianPDFReal 0 1 x : ℂ) ∧
        F (m + 1) = (Polynomial.aeval x (Polynomial.hermite (m + 1)) *
          ProbabilityTheory.gaussianPDFReal 0 1 x : ℂ) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [Polynomial.hermite_zero] using hF0,
        by simpa [Polynomial.hermite_one, hF0] using hF1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec m, ih.2, ih.1, Polynomial.hermite_add_two]
      simp only [map_sub, map_mul, Polynomial.aeval_X, nsmul_eq_mul, map_natCast]
      push_cast; ring
  exact (hpair n).1

end PaperLib.Real

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory PaperLib.Matrix PaperLib.Real

/-- **Multivariate Gaussian Fourier inversion formula.** For any positive-definite real covariance
`S` and `x : EuclideanSpace ℝ ι`,
`((2 * π) ^ card ι)⁻¹ * ∫ t : ι → ℝ, exp (I * ∑ i, x i * t i - ⟪t, S t⟫ / 2) dt` equals
`multivariateGaussianPDFReal 0 S x`. -/
theorem integral_cexp_inner_mul_neg_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ *
        ∫ t : ι → ℝ, Complex.exp (Complex.I * ∑ i, (x i * t i : ℂ) -
          (⟪WithLp.toLp 2 t, S.toEuclideanLin (WithLp.toLp 2 t)⟫ : ℂ) / 2) =
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x : ℂ) := by
  have hcf := charFun_multivariateGaussian (μ := 0) hS.inv.posSemidef x
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hS.inv 0
  rw [charFun_apply, hm, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S⁻¹)
    (Filter.Eventually.of_forall fun _ ↦
      TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S⁻¹ _)] at hcf
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, Complex.real_smul,
    TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub] at hcf
  let _ : Invertible S := hS.isUnit.invertible
  have hSinv_inv : (S⁻¹)⁻¹ = S := Matrix.inv_inv_of_invertible S
  have hSdet : (S⁻¹).det = S.det⁻¹ := by simp [Matrix.det_nonsing_inv]
  have hdet_pos : 0 < S.det := hS.det_pos
  have hinner_Sinv : (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) = ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.inner_toEuclideanCLM S⁻¹ x x).symm
  rw [hinner_Sinv] at hcf
  let C_S : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hmul := congrArg (fun z : ℂ ↦ (C_S : ℂ) * z) hcf
  rw [← integral_const_mul] at hmul
  have hconst : (C_S : ℂ) * (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (S⁻¹).det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ := by
    have hdet_ne : (S.det ^ (-(1 : ℝ) / 2) : ℝ) ≠ 0 := by positivity
    have hpi : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) =
        ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
      rw [← Real.rpow_add (by positivity),
        show -(Fintype.card ι : ℝ) / 2 + -(Fintype.card ι : ℝ) / 2 = -(Fintype.card ι : ℝ)
          from by ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hreal : C_S * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (S.det ^ (-(1 : ℝ) / 2))⁻¹) =
        ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
      dsimp only [C_S]
      rw [mul_mul_mul_comm, hpi, mul_inv_cancel₀ hdet_ne, mul_one]
    simpa [C_S, hSdet, Real.inv_rpow hdet_pos.le] using congrArg (algebraMap ℝ ℂ) hreal
  have hRHS : (C_S : ℂ) * Complex.exp (-((⟪x, S⁻¹.toEuclideanLin x⟫ : ℂ) / 2)) =
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x : ℂ) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat, C_S]
    ring_nf
  have hLHS : ∫ v : EuclideanSpace ℝ ι,
        (C_S : ℂ) * (((2 * Real.pi : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
            (S⁻¹).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪v, (S⁻¹)⁻¹.toEuclideanLin v⟫ / 2) : ℝ) *
          Complex.exp (⟪v, x⟫ * Complex.I)) =
      ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ *
        ∫ t : ι → ℝ, Complex.exp (Complex.I * ∑ i, (x i * t i : ℂ) -
          (⟪WithLp.toLp 2 t, S.toEuclideanLin (WithLp.toLp 2 t)⟫ : ℂ) / 2) := by
    have hfun : (fun v : EuclideanSpace ℝ ι ↦
          (C_S : ℂ) * (((2 * Real.pi : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
              (S⁻¹).det ^ (-(1 : ℝ) / 2) *
              Real.exp (-⟪v, (S⁻¹)⁻¹.toEuclideanLin v⟫ / 2) : ℝ) *
            Complex.exp (⟪v, x⟫ * Complex.I))) =
        fun v : EuclideanSpace ℝ ι ↦
          ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ *
            Complex.exp (Complex.I * (⟪x, v⟫ : ℂ) - (⟪v, S.toEuclideanLin v⟫ : ℂ) / 2) := by
      ext v
      rw [hSinv_inv, ← hconst]
      calc (C_S : ℂ) * (((((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              (S⁻¹).det ^ (-(1 : ℝ) / 2)) *
              Real.exp (-⟪v, S.toEuclideanLin v⟫ / 2) : ℝ) : ℂ) *
              Complex.exp ((⟪v, x⟫ : ℂ) * Complex.I))
          = ((C_S : ℂ) * (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                (S⁻¹).det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) *
              (((Real.exp (-⟪v, S.toEuclideanLin v⟫ / 2) : ℝ) : ℂ) *
                Complex.exp ((⟪v, x⟫ : ℂ) * Complex.I)) := by
            rw [Complex.ofReal_mul (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              (S⁻¹).det ^ (-(1 : ℝ) / 2)))]
            ring
        _ = _ := by
            congr 1; push_cast; rw [← Complex.exp_add]; congr 1
            rw [real_inner_comm x v]; ring
    rw [hfun, integral_const_mul, ← (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
    congr 2; ext t; congr 2; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact hLHS.symm.trans (hmul.trans hRHS)

/-! ### 3. General $n$-Dimensional Kibble–Slepian Density Expansion -/

/-- Ordered index pairs `(fst, snd)` with `fst < snd`, indexing the off-diagonal correlation
powers in the Kibble–Slepian expansion. -/
@[ext]
structure StrictPair (ι : Type*) [LinearOrder ι] where
  /-- Smaller coordinate of the ordered pair. -/
  fst : ι
  /-- Larger coordinate of the ordered pair. -/
  snd : ι
  /-- Strict order relation `fst < snd`. -/
  lt : fst < snd

/-- Decidable equality on `PaperLib.ProbabilityTheory.StrictPair`. -/
instance instDecidableEqStrictPair {ι : Type*} [LinearOrder ι] :
    DecidableEq (StrictPair ι) := fun a b ↦
  decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd) StrictPair.ext_iff.symm

/-- `Fintype` instance on `PaperLib.ProbabilityTheory.StrictPair`. -/
instance instFintypeStrictPair {ι : Type*} [Fintype ι] [LinearOrder ι] :
    Fintype (StrictPair ι) :=
  Fintype.ofEquiv {p : ι × ι // p.1 < p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Total degree of coordinate `i` induced by an edge-multiplicity assignment
`w : StrictPair ι → ℕ`. -/
def strictPairDeg {ι : Type*} [Fintype ι] [LinearOrder ι] (w : StrictPair ι → ℕ) (i : ι) : ℕ :=
  (∑ p : StrictPair ι, if p.fst = i then w p else 0) +
    (∑ p : StrictPair ι, if p.snd = i then w p else 0)

private lemma strictPairDeg_def {ι : Type*} [Fintype ι] [LinearOrder ι] :
    strictPairDeg = fun (w : StrictPair ι → ℕ) (i : ι) ↦
      (∑ p : StrictPair ι, if p.fst = i then w p else 0) +
        (∑ p : StrictPair ι, if p.snd = i then w p else 0) := by
  funext w i; rw [strictPairDeg]

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.strictPairDeg`. -/
lemma strictPairDeg_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : StrictPair ι → ℕ) (i : ι) :
    strictPairDeg w i =
      (∑ p : StrictPair ι, if p.fst = i then w p else 0) +
        (∑ p : StrictPair ι, if p.snd = i then w p else 0) := by
  rw [strictPairDeg_def]

section StrictPairHelpers

private lemma hasSum_and_summable_norm_prod_fin {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {k : ℕ} {f : Fin k → ℕ → 𝕜} {S : Fin k → 𝕜} (hf : ∀ i, HasSum (f i) (S i))
    (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : Fin k → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : Fin k → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  induction k with
  | zero =>
    refine ⟨?_, (hasSum_fintype _).summable⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
  | succ k ih =>
    obtain ⟨hS, hN⟩ := ih (fun j ↦ hf j.succ) (fun j ↦ habs j.succ)
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun α ↦ (α 0, fun j ↦ α j.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun α ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i }
    let g : (Fin k → ℕ) → 𝕜 := fun β ↦ ∏ j : Fin k, f j.succ (β j)
    have hmul := HasSum.mul (hf 0) hS
      (summable_mul_of_summable_norm (f := f 0) (g := g) (habs 0) hN)
    have hnorm := Summable.mul_norm (f := f 0) (g := g) (habs 0) hN
    refine ⟨Fin.prod_univ_succ S ▸ eqv.hasSum_iff.mp (hmul.congr_fun fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv]),
      eqv.summable_iff.mp (hnorm.congr fun p ↦ by
        simp [Function.comp_apply, Fin.prod_univ_succ, eqv, g])⟩

private lemma hasSum_and_summable_norm_prod_fintype {𝕜 ι : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] [Fintype ι] {f : ι → ℕ → 𝕜} {S : ι → 𝕜} (hf : ∀ i, HasSum (f i) (S i))
    (habs : ∀ i, Summable fun n ↦ ‖f i n‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, f i (α i)) (∏ i, S i) ∧
      Summable (fun α : ι → ℕ ↦ ‖∏ i, f i (α i)‖) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨hS, hN⟩ := hasSum_and_summable_norm_prod_fin (f := fun j ↦ f (e.symm j))
    (S := fun j ↦ S (e.symm j)) (fun j ↦ hf (e.symm j)) (fun j ↦ habs (e.symm j))
  let eqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) e.symm
  have hprod : ∀ β : Fin (Fintype.card ι) → ℕ,
      ∏ i : ι, f i (eqv β i) = ∏ j : Fin (Fintype.card ι), f (e.symm j) (β j) := fun β ↦
    (Fintype.prod_equiv e.symm _ _ fun _ ↦ by simp [eqv, Equiv.piCongrLeft']).symm
  refine ⟨?_, eqv.summable_iff.mp (hN.congr fun β ↦ congrArg norm (hprod β).symm)⟩
  rw [← Fintype.prod_equiv e.symm (fun j ↦ S (e.symm j)) S (fun _ ↦ rfl)]
  exact eqv.hasSum_iff.mp (hS.congr_fun hprod)

private lemma prod_strictPair_pow_eq {R ι : Type*} [CommMonoid R] [Fintype ι] [LinearOrder ι]
    (t : ι → R) (w : StrictPair ι → ℕ) :
    ∏ p : StrictPair ι, (t p.fst * t p.snd) ^ w p = ∏ i : ι, (t i) ^ strictPairDeg w i := by
  have hcoord : ∀ idx : StrictPair ι → ι,
      ∏ p : StrictPair ι, (t (idx p)) ^ w p =
        ∏ i : ι, (t i) ^ (∑ p : StrictPair ι, if idx p = i then w p else 0) := fun idx ↦ by
    simp_rw [← Finset.prod_pow_eq_pow_sum]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_eq_single (idx p)] <;> simp_all [eq_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, hcoord (fun p ↦ p.fst), hcoord (fun p ↦ p.snd)]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, strictPairDeg_apply]

private lemma sum_strictPair_eq {R ι : Type*} [AddCommMonoid R] [Fintype ι] [LinearOrder ι]
    (f : ι → ι → R) :
    ∑ i : ι, ∑ j : ι, (if i < j then f i j else 0) =
      ∑ p : StrictPair ι, f p.fst p.snd := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  exact (Finset.sum_bij (fun (p : StrictPair ι) _ ↦ (p.fst, p.snd)) (fun p _ ↦ by simp [p.lt])
    (fun _ _ _ _ h ↦ StrictPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun p hp ↦ ⟨⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma inner_toLp_symm_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (v : ι → ℝ) :
    ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫ =
      (∑ i : ι, M i i * v i ^ 2) + 2 * ∑ p : StrictPair ι, M p.fst p.snd * v p.fst * v p.snd := by
  have hinner : ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫ =
      ∑ i : ι, ∑ j : ι, M i j * v i * v j := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
      Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      change v i * (M i j * v j) = M i j * v i * v j; ring
  rw [hinner]
  have hsplit : ∑ i : ι, ∑ j : ι, M i j * v i * v j =
      (∑ i : ι, ∑ j : ι, if i = j then M i j * v i * v j else 0) +
      (∑ i : ι, ∑ j : ι, if i < j then M i j * v i * v j else 0) +
      (∑ i : ι, ∑ j : ι, if j < i then M i j * v i * v j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right hij.ne, ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le)]; ring
    · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl i)]; ring
    · rw [ite_eq_right hji.ne', ite_eq_right (not_lt.mpr hji.le), ite_eq_left hji]; ring
  have hdiag : ∑ i : ι, ∑ j : ι, (if i = j then M i j * v i * v j else 0) =
      ∑ i : ι, M i i * v i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_ite_eq Finset.univ i]; simp [sq, mul_assoc]
  have hlow : ∑ i : ι, ∑ j : ι, (if j < i then M i j * v i * v j else 0) =
      ∑ i : ι, ∑ j : ι, (if i < j then M i j * v i * v j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs <;> [ (rw [hM.apply j i]; ring); rfl ]
  rw [hsplit, hdiag, hlow, sum_strictPair_eq (fun i j ↦ M i j * v i * v j)]; ring

private lemma hasSum_exp_div_factorial_real (a : ℝ) :
    HasSum (fun n : ℕ ↦ a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a

private lemma hasSum_exp_div_factorial_complex (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z

private lemma hasSum_kibbleSlepian_integrand {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdiag : ∀ i, S i i = 1)
    (x : EuclideanSpace ℝ ι) (t : ι → ℝ) :
    HasSum (fun w : StrictPair ι → ℕ ↦
        (∏ p : StrictPair ι, (S p.fst p.snd : ℂ) ^ w p / ((w p).factorial : ℂ)) *
          ∏ i : ι, (-Complex.I * (t i : ℂ)) ^ strictPairDeg w i *
            Complex.exp (Complex.I * (x i : ℂ) * (t i : ℂ) - ((t i : ℂ) ^ 2) / 2))
      (Complex.exp (Complex.I * ∑ i, (x i * t i : ℂ) -
        (⟪WithLp.toLp 2 t, S.toEuclideanLin (WithLp.toLp 2 t)⟫ : ℂ) / 2)) := by
  let E : ι → ℂ := fun i ↦ Complex.exp (Complex.I * (x i : ℂ) * (t i : ℂ) - ((t i : ℂ) ^ 2) / 2)
  let c : StrictPair ι → ℂ := fun p ↦
    (S p.fst p.snd : ℂ) * ((-Complex.I * (t p.fst : ℂ)) * (-Complex.I * (t p.snd : ℂ)))
  obtain ⟨hS_F, _⟩ := hasSum_and_summable_norm_prod_fintype (𝕜 := ℂ)
    (f := fun p n ↦ c p ^ n / (n.factorial : ℂ)) (S := fun p ↦ Complex.exp (c p))
    (fun p ↦ hasSum_exp_div_factorial_complex (c p))
    (fun p ↦ (hasSum_exp_div_factorial_real ‖c p‖).summable.congr fun n ↦ by
      rw [norm_div, norm_pow, Complex.norm_natCast])
  have hmul := hS_F.mul_right (∏ i : ι, E i)
  have hexp_eq : (∏ p : StrictPair ι, Complex.exp (c p)) * (∏ i : ι, E i) =
      Complex.exp (Complex.I * ∑ i, (x i * t i : ℂ) -
        (⟪WithLp.toLp 2 t, S.toEuclideanLin (WithLp.toLp 2 t)⟫ : ℂ) / 2) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hquad := inner_toLp_symm_eq hS_symm t
    simp_rw [hdiag, one_mul] at hquad
    have hquad_c := congrArg (algebraMap ℝ ℂ) hquad
    simp only [map_add, map_mul, map_sum, map_pow, Complex.coe_algebraMap,
      Complex.ofReal_ofNat] at hquad_c
    have hpair_prod : ∀ p : StrictPair ι,
        c p = -((S p.fst p.snd : ℂ) * (t p.fst : ℂ) * (t p.snd : ℂ)) := fun p ↦ by
      calc c p = (S p.fst p.snd : ℂ) * (t p.fst : ℂ) * (t p.snd : ℂ) *
              (Complex.I * Complex.I) := by dsimp [c]; ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    simp_rw [hpair_prod, Finset.sum_neg_distrib, hquad_c]
    rw [Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_div]; ring_nf
  rw [hexp_eq] at hmul
  refine hmul.congr_fun fun w ↦ ?_
  have hpow := prod_strictPair_pow_eq (fun i ↦ -Complex.I * (t i : ℂ)) w
  have hterm : (∏ p : StrictPair ι, c p ^ w p / ((w p).factorial : ℂ)) =
      (∏ p : StrictPair ι, (S p.fst p.snd : ℂ) ^ w p / ((w p).factorial : ℂ)) *
        ∏ p : StrictPair ι,
          ((-Complex.I * (t p.fst : ℂ)) * (-Complex.I * (t p.snd : ℂ))) ^ w p := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by dsimp only [c]; rw [mul_pow]; ring
  rw [hterm, hpow, mul_assoc, ← Finset.prod_mul_distrib]

private lemma norm_kibbleSlepian_integrand_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (w : StrictPair ι → ℕ) (t : ι → ℝ) :
    ‖(∏ p : StrictPair ι, (S p.fst p.snd : ℂ) ^ w p / ((w p).factorial : ℂ)) *
        ∏ i : ι, (-Complex.I * (t i : ℂ)) ^ strictPairDeg w i *
          Complex.exp (Complex.I * (x i : ℂ) * (t i : ℂ) - ((t i : ℂ) ^ 2) / 2)‖ =
      (∏ p : StrictPair ι, (|S p.fst p.snd| * |t p.fst| * |t p.snd|) ^ w p /
          ((w p).factorial : ℝ)) * Real.exp (-(∑ i : ι, t i ^ 2) / 2) := by
  let E : ι → ℂ := fun i ↦ Complex.exp (Complex.I * (x i : ℂ) * (t i : ℂ) - ((t i : ℂ) ^ 2) / 2)
  rw [norm_mul, norm_prod, norm_prod]
  have h1 : ∏ p : StrictPair ι, ‖(S p.fst p.snd : ℂ) ^ w p / ((w p).factorial : ℂ)‖ =
      ∏ p : StrictPair ι, |S p.fst p.snd| ^ w p / ((w p).factorial : ℝ) :=
    Finset.prod_congr rfl fun p _ ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hre : ∀ i : ι, ‖E i‖ = Real.exp (-t i ^ 2 / 2) := fun i ↦ by
    dsimp only [E]; rw [Complex.norm_exp]; congr 1
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, zero_sub, Complex.div_ofNat_re, sq]
    ring
  have h2 : ∏ i : ι, ‖(-Complex.I * (t i : ℂ)) ^ strictPairDeg w i * E i‖ =
      (∏ p : StrictPair ι, (|t p.fst| * |t p.snd|) ^ w p) * Real.exp (-(∑ i : ι, t i ^ 2) / 2) := by
    simp_rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hre, Finset.prod_mul_distrib]
    rw [prod_strictPair_pow_eq (fun i ↦ |t i|) w, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib]
  change (∏ p : StrictPair ι, ‖(S p.fst p.snd : ℂ) ^ w p / ((w p).factorial : ℂ)‖) *
      ∏ i : ι, ‖(-Complex.I * (t i : ℂ)) ^ strictPairDeg w i * E i‖ = _
  rw [h1, h2, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_; rw [mul_pow, mul_pow]; ring

private lemma integrable_kibbleSlepian_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdom : (1 - offDiagModulus S).PosDef) :
    Integrable (fun t : ι → ℝ ↦
      Real.exp ((∑ p : StrictPair ι, |S p.fst p.snd| * |t p.fst| * |t p.snd|) -
        (∑ i : ι, t i ^ 2) / 2)) volume := by
  obtain ⟨c, hc, hlow⟩ := PaperLib.Matrix.PosDef.exists_lower_bound_norm_sq hdom
  have hdom_int : Integrable (fun t : ι → ℝ ↦ ∏ i : ι, Real.exp (-(c / 2) * t i ^ 2)) :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
  refine hdom_int.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hq := hlow (WithLp.toLp 2 (fun i ↦ |t i|))
  have hsymm : (1 - offDiagModulus S).IsSymm :=
    (Matrix.isSymm_one (α := ℝ)).sub (isSymm_offDiagModulus hS_symm)
  rw [inner_toLp_symm_eq hsymm (fun i ↦ |t i|)] at hq
  have hdiag_m : ∑ i : ι, (1 - offDiagModulus S) i i * |t i| ^ 2 = ∑ i : ι, t i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [offDiagModulus_apply, sq_abs]
  have hoff_m : ∑ p : StrictPair ι, (1 - offDiagModulus S) p.fst p.snd * |t p.fst| * |t p.snd| =
      -∑ p : StrictPair ι, |S p.fst p.snd| * |t p.fst| * |t p.snd| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Matrix.one_apply_ne p.lt.ne, offDiagModulus_apply, p.lt.ne]
  rw [hdiag_m, hoff_m] at hq
  have hnorm : ‖WithLp.toLp 2 (fun i ↦ |t i|)‖ ^ 2 = ∑ i : ι, t i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hq
  rw [← Finset.mul_sum]
  linarith

end StrictPairHelpers

/-- **General $n$-dimensional Kibble–Slepian density expansion.** If `S` is a symmetric real
correlation matrix with unit diagonal such that `(1 - offDiagModulus S).PosDef`, then for every
`x : EuclideanSpace ℝ ι`, the density `multivariateGaussianPDFReal 0 S x` is the unconditional sum
over edge multiplicities `w : StrictPair ι → ℕ` of
`(∏ p, S p.fst p.snd ^ w p / (w p)!) * ∏ i, H_{strictPairDeg w i}(x i) * φ(x i)`. -/
theorem hasSum_kibbleSlepian_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdiag : ∀ i, S i i = 1)
    (hdom : (1 - offDiagModulus S).PosDef) (x : EuclideanSpace ℝ ι) :
    HasSum (fun w : StrictPair ι → ℕ ↦
      (∏ p : StrictPair ι, S p.fst p.snd ^ w p / ((w p).factorial : ℝ)) *
        ∏ i : ι, Polynomial.aeval (x i) (Polynomial.hermite (strictPairDeg w i)) *
          gaussianPDFReal 0 1 (x i))
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x) := by
  have hS : S.PosDef := posDef_of_one_sub_offDiagModulus hS_symm hdiag hdom
  refine Complex.hasSum_ofReal.mp ?_
  rw [← integral_cexp_inner_mul_neg_quad hS x]
  let E : ι → ℝ → ℂ := fun i u ↦
    Complex.exp (Complex.I * (x i : ℂ) * (u : ℂ) - ((u : ℂ) ^ 2) / 2)
  let G : (StrictPair ι → ℕ) → (ι → ℝ) → ℝ := fun w t ↦
    (∏ p : StrictPair ι, (|S p.fst p.snd| * |t p.fst| * |t p.snd|) ^ w p /
        ((w p).factorial : ℝ)) *
      Real.exp (-(∑ i : ι, t i ^ 2) / 2)
  have hG_hasSum : ∀ t : ι → ℝ, HasSum (fun w ↦ G w t)
      (Real.exp ((∑ p : StrictPair ι, |S p.fst p.snd| * |t p.fst| * |t p.snd|) -
        (∑ i : ι, t i ^ 2) / 2)) := fun t ↦ by
    let a : StrictPair ι → ℝ := fun p ↦ |S p.fst p.snd| * |t p.fst| * |t p.snd|
    obtain ⟨hS_G, _⟩ := hasSum_and_summable_norm_prod_fintype (𝕜 := ℝ)
      (f := fun p n ↦ a p ^ n / (n.factorial : ℝ)) (S := fun p ↦ Real.exp (a p))
      (fun p ↦ hasSum_exp_div_factorial_real (a p))
      (fun p ↦ (hasSum_exp_div_factorial_real (a p)).summable.congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg (by positivity) n)
          (Nat.cast_nonneg _))])
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum, ← neg_div]
    exact hS_G.mul_right (Real.exp (-(∑ i : ι, t i ^ 2) / 2))
  have hG_int : Integrable (fun t : ι → ℝ ↦ ∑' w, G w t) :=
    (integrable_kibbleSlepian_bound hS_symm hdom).congr
      (Filter.Eventually.of_forall fun t ↦ (hG_hasSum t).tsum_eq.symm)
  have hdom_int := hasSum_integral_of_dominated_convergence G
    (fun w ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun w ↦ Filter.Eventually.of_forall fun t ↦
      le_of_eq (norm_kibbleSlepian_integrand_eq S x w t))
    (Filter.Eventually.of_forall fun t ↦ (hG_hasSum t).summable) hG_int
    (Filter.Eventually.of_forall (hasSum_kibbleSlepian_integrand hS_symm hdiag x))
  refine (hdom_int.mul_left (((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹)).congr_fun fun w ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (f := fun i (u : ℝ) ↦ (-Complex.I * (u : ℂ)) ^ strictPairDeg w i * E i u)]
  have hpi : ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ = ∏ _i : ι, (2 * Real.pi : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
  rw [mul_left_comm, hpi, ← Finset.prod_mul_distrib]
  push_cast; congr 1
  exact Finset.prod_congr rfl fun i _ ↦
    (integral_neg_I_mul_pow_mul_cexp_gaussian (strictPairDeg w i) (x i)).symm

/-- **Kibble–Slepian likelihood-ratio expansion.** Under the same correlation hypothesis as
`PaperLib.ProbabilityTheory.hasSum_kibbleSlepian_multivariateGaussianPDFReal`, dividing by the
product standard Gaussian density yields the pointwise Hermite expansion of the Radon–Nikodym ratio
`multivariateGaussianPDFReal 0 S x / ∏ i, gaussianPDFReal 0 1 (x i)`. -/
theorem hasSum_kibbleSlepian_ratio {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) (hdiag : ∀ i, S i i = 1)
    (hdom : (1 - offDiagModulus S).PosDef) (x : EuclideanSpace ℝ ι) :
    HasSum (fun w : StrictPair ι → ℕ ↦
      (∏ p : StrictPair ι, S p.fst p.snd ^ w p / ((w p).factorial : ℝ)) *
        ∏ i : ι, Polynomial.aeval (x i) (Polynomial.hermite (strictPairDeg w i)))
      (TauCeti.Probability.multivariateGaussianPDFReal 0 S x /
        ∏ i : ι, gaussianPDFReal 0 1 (x i)) := by
  have h := (hasSum_kibbleSlepian_multivariateGaussianPDFReal hS_symm hdiag hdom x).div_const
    (∏ i : ι, gaussianPDFReal 0 1 (x i))
  have hne : (∏ i : ι, gaussianPDFReal 0 1 (x i)) ≠ 0 :=
    (TauCeti.Probability.prod_gaussianPDFReal_pos ι (fun i ↦ x i)).ne'
  refine h.congr_fun fun w ↦ ?_
  rw [Finset.prod_mul_distrib, ← mul_assoc, mul_div_cancel_right₀ _ hne]

/-! ### 4. $L^2(\gamma^\iota)$ Hermite Chaos Expansion and Coefficient Support -/

/-- The Gaussian likelihood ratio `multivariateGaussianPDFReal 0 S / ∏ i, gaussianPDFReal 0 1`
belongs to `L²(γ^ι)` whenever `S` and `2 • 1 - S` are positive definite. -/
theorem memLp_two_multivariateGaussianPDFReal_div_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (h2S : (2 • (1 : Matrix ι ι ℝ) - S).PosDef) :
    MemLp (fun x : ι → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
        ∏ i, gaussianPDFReal 0 1 (x i))
      2 (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let f : (ι → ℝ) → ℝ := fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
      ∏ i, gaussianPDFReal 0 1 (x i)
  have hf_cont : Continuous f := by
    refine Continuous.div ?_ ?_ (fun x ↦ (TauCeti.Probability.prod_gaussianPDFReal_pos ι x).ne')
    · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; fun_prop
    · simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable,
    TauCeti.Probability.pi_gaussianReal_eq_withDensity ι, ← volume_pi,
    integrable_withDensity_iff_integrable_smul₀'
      (TauCeti.Probability.measurable_prod_gaussianPDFReal ι).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hM : (2 • S⁻¹ - (1 : Matrix ι ι ℝ)).PosDef :=
    two_smul_inv_sub_one_posDef_of_posDef hS h2S
  obtain ⟨c, hc, hlow⟩ := PaperLib.Matrix.PosDef.exists_lower_bound_norm_sq hM
  let C_S : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let C_I : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  have hC_pos : 0 < C_S ^ 2 / C_I := by have hdet : 0 < S.det := hS.det_pos; positivity
  have hdom : Integrable (fun x : ι → ℝ ↦
      (C_S ^ 2 / C_I) * ∏ i : ι, Real.exp (-(c / 2) * x i ^ 2)) volume :=
    (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have heq : (fun x : ι → ℝ ↦
        (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal • ‖f x‖ ^ 2) =
      fun x : ι → ℝ ↦ (C_S ^ 2 / C_I) * Real.exp
        (-⟪WithLp.toLp 2 x, (2 • S⁻¹ - (1 : Matrix ι ι ℝ)).toEuclideanLin
          (WithLp.toLp 2 x)⟫ / 2) := by
    ext x
    have hprod_pos : 0 < ∏ i, gaussianPDFReal 0 1 (x i) :=
      TauCeti.Probability.prod_gaussianPDFReal_pos ι x
    rw [ENNReal.toReal_ofReal hprod_pos.le, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    dsimp only [f]
    have hdiv : (∏ i, gaussianPDFReal 0 1 (x i)) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) ^ 2 /
          (∏ i, gaussianPDFReal 0 1 (x i)) ^ 2) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) ^ 2 /
          ∏ i, gaussianPDFReal 0 1 (x i) := by field_simp [hprod_pos.ne']
    rw [div_pow, hdiv, TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one ι x]
    dsimp only [C_S, C_I]
    simp only [sub_zero, mul_pow, ← Real.exp_nat_mul]
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    have hnorm : ∑ i : ι, x i ^ 2 =
        ⟪WithLp.toLp 2 x, (1 : Matrix ι ι ℝ).toEuclideanLin (WithLp.toLp 2 x)⟫ := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
        Matrix.inner_toEuclideanCLM, Matrix.one_mulVec]
      simp only [dotProduct, sq]
    have hquad2 : ⟪WithLp.toLp 2 x,
          (2 • S⁻¹ - (1 : Matrix ι ι ℝ)).toEuclideanLin (WithLp.toLp 2 x)⟫ =
        2 * ⟪WithLp.toLp 2 x, S⁻¹.toEuclideanLin (WithLp.toLp 2 x)⟫ - ∑ i : ι, x i ^ 2 := by
      rw [two_smul, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, inner_sub_right,
        inner_add_right, hnorm]; ring
    rw [hquad2]; ring
  rw [heq]
  refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · refine Continuous.const_mul
      (Real.continuous_exp.comp (Continuous.div_const (Continuous.neg ?_) _)) _
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).inner
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (2 • S⁻¹ - (1 : Matrix ι ι ℝ))).continuous.comp
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)))
  · rw [Real.norm_eq_abs, abs_of_pos (mul_pos hC_pos (Real.exp_pos _)), ← Real.exp_sum]
    gcongr
    have hq := hlow (WithLp.toLp 2 x)
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm] at hq; rw [← Finset.mul_sum]; linarith

/-- **$L^2(\gamma^\iota)$ Hermite chaos expansion of the Gaussian likelihood ratio.** When `S` and
`2 • 1 - S` are positive definite, the density ratio `multivariateGaussianPDFReal 0 S / ∏ i, φ(x i)`
admits the `L²(γ^ι)` Hilbert-basis expansion along `TauCeti.gaussianHermitePiBasis ℝ ι` with
coefficients `E_{N(0, S)}[∏ i, H_{α i}(Y_i)] / √(∏ i, (α i)!)`. -/
theorem hasSum_toLp_multivariateGaussianPDFReal_div_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (h2S : (2 • (1 : Matrix ι ι ℝ) - S).PosDef) :
    HasSum (fun α : ι → ℕ ↦
      ((∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))
          ∂(multivariateGaussian 0 S)) /
        Real.sqrt (∏ i, ((α i).factorial : ℝ))) •
        TauCeti.gaussianHermitePiBasis ℝ ι α)
      ((memLp_two_multivariateGaussianPDFReal_div_pi hS h2S).toLp _) := by
  let hmem := memLp_two_multivariateGaussianPDFReal_div_pi hS h2S
  refine (TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (hmem.toLp _)).congr_fun fun α ↦ ?_
  rw [← TauCeti.gaussianHermitePiBasis_apply ℝ ι α]
  congr 1
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hcongr1 :
      (∫ x : ι → ℝ, (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
            Real.sqrt ((α i).factorial : ℝ)) * (hmem.toLp _) x
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))) =
        ∫ x : ι → ℝ, (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
            Real.sqrt ((α i).factorial : ℝ)) *
          (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
            ∏ i, gaussianPDFReal 0 1 (x i))
          ∂(Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    simp only [hx]
  rw [hcongr1, TauCeti.Probability.pi_gaussianReal_eq_withDensity ι, ← volume_pi,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_prod_gaussianPDFReal ι).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr2 :
      (∫ x : ι → ℝ, (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal •
          ((∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
              Real.sqrt ((α i).factorial : ℝ)) *
            (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
              ∏ i, gaussianPDFReal 0 1 (x i)))) =
        (Real.sqrt (∏ i, ((α i).factorial : ℝ)))⁻¹ *
          ∫ x : ι → ℝ, TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) *
            ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hpos : 0 < ∏ i, gaussianPDFReal 0 1 (x i) :=
      TauCeti.Probability.prod_gaussianPDFReal_pos ι x
    rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul, Finset.prod_div_distrib,
      ← Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _]
    field_simp [hpos.ne']
  have hvol : ∫ x : ι → ℝ,
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) *
          ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) =
      ∫ y : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal 0 S y *
          ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i)) :=
    (PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
      (fun y : EuclideanSpace ℝ ι ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S y *
        ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i)))
  rw [hcongr2, hvol, ← div_eq_inv_mul, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (Filter.Eventually.of_forall fun _ ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S _)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]

section HermiteMoments

private lemma integrable_prod_aeval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (q : ι → Polynomial ℤ) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ∏ i : ι, Polynomial.aeval (y i) (q i))
      (multivariateGaussian 0 S) := by
  let D : ι → Finset ℕ := fun i ↦ Finset.range ((q i).natDegree + 1)
  let T : Finset (ι → ℕ) := Fintype.piFinset D
  have hexp : (fun y : EuclideanSpace ℝ ι ↦ ∏ i : ι, Polynomial.aeval (y i) (q i)) =
      fun y ↦ ∑ κ ∈ T, (∏ i : ι, ((q i).coeff (κ i) : ℝ)) * ∏ i : ι, y i ^ κ i := by
    ext y
    have hq : ∀ i, Polynomial.aeval (y i) (q i) =
        ∑ k ∈ D i, ((q i).coeff k : ℝ) * y i ^ k := fun i ↦ by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [zsmul_eq_mul]
    simp_rw [hq, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.prod_mul_distrib
  rw [hexp]
  refine integrable_finsetSum T fun κ _ ↦ ?_
  have hm := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) 0 S κ
  simp only [PiLp.zero_apply, sub_zero] at hm; exact hm.const_mul _

private lemma integrable_poly_mul_comp_affine_prod {κ : Type*} [Fintype κ] (m : ℕ)
    (p : Polynomial ℤ) (a s : κ → ℝ) (g : κ → ℕ) :
    Integrable (fun w : ℝ ↦ w ^ m * Polynomial.aeval w p *
        ∏ j : κ, Polynomial.aeval (a j + s j * w) (Polynomial.hermite (g j)))
      (gaussianReal 0 1) := by
  let q : Polynomial ℝ :=
    Polynomial.X ^ m * (p.map (Int.castRingHom ℝ)) *
      ∏ j : κ, ((Polynomial.hermite (g j)).map (Int.castRingHom ℝ)).comp
        (Polynomial.C (a j) + Polynomial.C (s j) * Polynomial.X)
  refine ((TauCeti.memLp_two_eval_gaussianReal 0 1 q).integrable one_le_two).congr
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [q, Polynomial.eval_prod, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma integral_prod_hermite_update_succ_inner {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (g : κ → ℕ) (a s : κ → ℝ) :
    (∫ w, Polynomial.aeval w (Polynomial.hermite (n + 1)) *
        ∏ j : κ, Polynomial.aeval (a j + s j * w) (Polynomial.hermite (g j)) ∂(gaussianReal 0 1)) =
      ∑ j : κ, s j * (g j : ℝ) *
        ∫ w, Polynomial.aeval w (Polynomial.hermite n) *
          ∏ l : κ, Polynomial.aeval (a l + s l * w)
            (Polynomial.hermite (Function.update g j (g j - 1) l)) ∂(gaussianReal 0 1) := by
  let P_rest : ℝ → ℝ := fun w ↦
    ∏ j : κ, Polynomial.aeval (a j + s j * w) (Polynomial.hermite (g j))
  let f : ℝ → ℝ := fun w ↦ Polynomial.aeval w (Polynomial.hermite n) * P_rest w
  have hf_deriv : ∀ w, HasDerivAt f
      (Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w +
        ∑ j : κ, s j * (g j : ℝ) *
          (Polynomial.aeval w (Polynomial.hermite n) *
            ∏ l : κ, Polynomial.aeval (a l + s l * w)
              (Polynomial.hermite (Function.update g j (g j - 1) l)))) w := fun w ↦ by
    have hfactor : ∀ j ∈ (Finset.univ : Finset κ),
        HasDerivAt (fun v : ℝ ↦ Polynomial.aeval (a j + s j * v) (Polynomial.hermite (g j)))
          (Polynomial.aeval (a j + s j * w)
            (Polynomial.derivative (Polynomial.hermite (g j))) * s j) w := fun j _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ a j + s j * v) (s j) w := by
        simpa using ((hasDerivAt_id' w).const_mul (s j)).const_add (a j)
      exact ((Polynomial.hermite (g j)).hasDerivAt_aeval _).comp w hlin
    refine (((Polynomial.hermite n).hasDerivAt_aeval w).mul
      (HasDerivAt.fun_finsetProd hfactor)).congr_deriv ?_
    rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod_j :
        ∏ l : κ, Polynomial.aeval (a l + s l * w)
            (Polynomial.hermite (Function.update g j (g j - 1) l)) =
          Polynomial.aeval (a j + s j * w) (Polynomial.hermite (g j - 1)) *
            ∏ l ∈ Finset.univ.erase j,
              Polynomial.aeval (a l + s l * w) (Polynomial.hermite (g l)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun l hl ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
    rw [hprod_j, Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul]
    simp only [smul_eq_mul]; ring
  have hterm0 : Integrable (fun w ↦
      Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w)
      (gaussianReal 0 1) := by
    simpa only [pow_zero, one_mul] using
      integrable_poly_mul_comp_affine_prod 0 (Polynomial.derivative (Polynomial.hermite n)) a s g
  have hterm_j : ∀ j : κ, Integrable (fun w ↦ s j * (g j : ℝ) *
      (Polynomial.aeval w (Polynomial.hermite n) *
        ∏ l : κ, Polynomial.aeval (a l + s l * w)
          (Polynomial.hermite (Function.update g j (g j - 1) l)))) (gaussianReal 0 1) := fun j ↦ by
    simpa only [pow_zero, one_mul] using (integrable_poly_mul_comp_affine_prod 0
      (Polynomial.hermite n) a s (Function.update g j (g j - 1))).const_mul (s j * (g j : ℝ))
  have hwf : Integrable (fun w ↦ w * f w) (gaussianReal 0 1) := by
    simpa only [pow_one, mul_assoc, f, P_rest] using
      integrable_poly_mul_comp_affine_prod 1 (Polynomial.hermite n) a s g
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f
    (fun w ↦ (hf_deriv w).differentiableAt) hwf
    ((hterm0.add (integrable_finsetSum Finset.univ fun j _ ↦ hterm_j j)).congr
      (Filter.Eventually.of_forall fun w ↦ (hf_deriv w).deriv.symm))
  have hLHS :
      (∫ w, Polynomial.aeval w (Polynomial.hermite (n + 1)) * P_rest w ∂(gaussianReal 0 1)) =
        (∫ w, w * f w ∂(gaussianReal 0 1)) -
          ∫ w, Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w
            ∂(gaussianReal 0 1) := by
    have hfun : (fun w ↦ Polynomial.aeval w (Polynomial.hermite (n + 1)) * P_rest w) =
        fun w ↦ w * f w -
          Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w := by
      ext w; rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X]
      dsimp only [f]; ring
    rw [hfun, integral_sub hwf hterm0]
  have hderiv :
      (∫ w, deriv f w ∂(gaussianReal 0 1)) =
        (∫ w, Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w
            ∂(gaussianReal 0 1)) +
          ∑ j : κ, s j * (g j : ℝ) *
            ∫ w, Polynomial.aeval w (Polynomial.hermite n) *
              ∏ l : κ, Polynomial.aeval (a l + s l * w)
                (Polynomial.hermite (Function.update g j (g j - 1) l)) ∂(gaussianReal 0 1) := by
    have hfun : (fun w ↦ deriv f w) = fun w ↦
        Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite n)) * P_rest w +
          ∑ j : κ, s j * (g j : ℝ) *
            (Polynomial.aeval w (Polynomial.hermite n) *
              ∏ l : κ, Polynomial.aeval (a l + s l * w)
                (Polynomial.hermite (Function.update g j (g j - 1) l))) := by
      ext w; simp only [(hf_deriv w).deriv]
    rw [hfun, integral_add hterm0 (integrable_finsetSum Finset.univ fun j _ ↦ hterm_j j),
      integral_finsetSum Finset.univ fun j _ ↦ hterm_j j]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hLHS, hstein, hderiv]; ring

private lemma integral_prod_hermite_update_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) (i₀ : ι) (β : ι → ℕ) :
    (∫ y, ∏ i, Polynomial.aeval (y i)
        (Polynomial.hermite (Function.update β i₀ (β i₀ + 1) i))
        ∂(multivariateGaussian 0 S)) =
      ∑ j ∈ Finset.univ.erase i₀, S i₀ j * (β j : ℝ) *
        ∫ y, ∏ i, Polynomial.aeval (y i)
            (Polynomial.hermite (Function.update β j (β j - 1) i))
          ∂(multivariateGaussian 0 S) := by
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S
  let Rest := {j : ι // j ≠ i₀}
  let W : EuclideanSpace ℝ ι → ℝ := fun y ↦ y i₀
  let Z : EuclideanSpace ℝ ι → (Rest → ℝ) := fun y j ↦ y j.1 - S j.1 i₀ * y i₀
  let T : EuclideanSpace ℝ ι →L[ℝ] (Unit → ℝ) × (Rest → ℝ) :=
    (ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.proj i₀ : EuclideanSpace ℝ ι →L[ℝ] ℝ)).prod
      (ContinuousLinearMap.pi fun j : Rest ↦
        (EuclideanSpace.proj j.1 : EuclideanSpace ℝ ι →L[ℝ] ℝ) -
          S j.1 i₀ • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ ι →L[ℝ] ℝ))
  have hT : HasGaussianLaw (fun y ↦ (fun (_ : Unit) ↦ W y, fun j ↦ Z y j)) μ := by
    convert (IsGaussian.hasGaussianLaw_id (μ := μ)).map T <;> rfl
  have hcov : ∀ (_ : Unit) (j : Rest), cov[W, fun y ↦ Z y j; μ] = 0 := fun _ j ↦ by
    have hWi : MemLp W 2 μ := by
      simpa [W] using
        (EuclideanSpace.proj (𝕜 := ℝ) i₀).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
    have hZj : MemLp (fun y ↦ y j.1) 2 μ := by
      simpa using
        (EuclideanSpace.proj (𝕜 := ℝ) j.1).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
    have hsub : (fun y ↦ Z y j) = (fun y ↦ y j.1) - fun y ↦ S j.1 i₀ * y i₀ := rfl
    rw [hsub, covariance_sub_right hWi hZj (hWi.const_mul _), covariance_const_mul_right]
    change cov[fun y : EuclideanSpace ℝ ι ↦ y i₀, fun y ↦ y j.1; μ] -
        S j.1 i₀ * cov[fun y : EuclideanSpace ℝ ι ↦ y i₀, fun y ↦ y i₀; μ] = 0
    have hsymm : S i₀ j.1 = S j.1 i₀ := by simpa using hS.isHermitian.apply j.1 i₀
    rw [covariance_eval_multivariateGaussian hS i₀ j.1,
      covariance_eval_multivariateGaussian hS i₀ i₀, hsymm, hdiag i₀]; ring
  have hind : IndepFun W Z μ :=
    (hT.indepFun_of_covariance_eval hcov).comp (measurable_pi_apply ()) measurable_id
  have hmapW : μ.map W = gaussianReal 0 1 := by
    simpa [μ, W, hdiag i₀] using
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i₀)).map_eq
  have hprod_law : μ.map (fun y ↦ (W y, Z y)) = (gaussianReal 0 1).prod (μ.map Z) := by
    rw [← hmapW]; exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind
  let Φ : (ι → ℕ) → ℝ × (Rest → ℝ) → ℝ := fun g p ↦
    Polynomial.aeval p.1 (Polynomial.hermite (g i₀)) *
      ∏ j : Rest, Polynomial.aeval (p.2 j + S j.1 i₀ * p.1) (Polynomial.hermite (g j.1))
  have hΦ_eq : ∀ (g : ι → ℕ) (y : EuclideanSpace ℝ ι),
      Φ g (W y, Z y) = ∏ i : ι, Polynomial.aeval (y i) (Polynomial.hermite (g i)) := fun g y ↦ by
    dsimp only [Φ, W, Z]
    have hrest : ∏ j : Rest, Polynomial.aeval (y j.1 - S j.1 i₀ * y i₀ + S j.1 i₀ * y i₀)
          (Polynomial.hermite (g j.1)) =
        ∏ j ∈ Finset.univ.erase i₀, Polynomial.aeval (y j) (Polynomial.hermite (g j)) := by
      simp_rw [sub_add_cancel]
      exact (Finset.prod_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp)
        (fun j ↦ Polynomial.aeval (y j) (Polynomial.hermite (g j)))).symm
    rw [hrest, Finset.mul_prod_erase Finset.univ
      (fun i ↦ Polynomial.aeval (y i) (Polynomial.hermite (g i))) (Finset.mem_univ i₀)]
  have hΦ_int : ∀ g : ι → ℕ, Integrable (Φ g) ((gaussianReal 0 1).prod (μ.map Z)) := fun g ↦ by
    rw [← hprod_law, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (integrable_prod_aeval_multivariateGaussian S (fun i ↦ Polynomial.hermite (g i))).congr
      (Filter.Eventually.of_forall fun y ↦ (hΦ_eq g y).symm)
  have hΦ_to_prod : ∀ g : ι → ℕ,
      (∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (g i)) ∂μ) =
        ∫ p, Φ g p ∂((gaussianReal 0 1).prod (μ.map Z)) := fun g ↦ by
    rw [← hprod_law, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hΦ_eq g y).symm)
  rw [hΦ_to_prod (Function.update β i₀ (β i₀ + 1)),
    integral_prod_symm _ (hΦ_int (Function.update β i₀ (β i₀ + 1)))]
  have hLHS_congr :
      (∫ z, ∫ w, Φ (Function.update β i₀ (β i₀ + 1)) (w, z) ∂(gaussianReal 0 1) ∂(μ.map Z)) =
        ∫ z, ∑ j : Rest, S i₀ j.1 * (β j.1 : ℝ) *
          ∫ w, Φ (Function.update β j.1 (β j.1 - 1)) (w, z) ∂(gaussianReal 0 1) ∂(μ.map Z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have htop : (fun w ↦ Φ (Function.update β i₀ (β i₀ + 1)) (w, z)) =
        fun w ↦ Polynomial.aeval w (Polynomial.hermite (β i₀ + 1)) *
          ∏ j : Rest, Polynomial.aeval (z j + S j.1 i₀ * w) (Polynomial.hermite (β j.1)) := by
      ext w; dsimp only [Φ]; rw [Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]
    rw [htop, integral_prod_hermite_update_succ_inner (β i₀) (fun j : Rest ↦ β j.1) z
      (fun j : Rest ↦ S j.1 i₀)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm : S i₀ j.1 = S j.1 i₀ := by simpa using hS.isHermitian.apply j.1 i₀
    rw [hsymm]
    congr 2; ext w; dsimp only [Φ]
    rw [Function.update_of_ne j.2.symm]
    congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
    by_cases hlj : l = j
    · subst hlj; simp [Function.update_self]
    · have hne : l.1 ≠ j.1 := fun h ↦ hlj (Subtype.ext h)
      simp [Function.update_of_ne hlj, Function.update_of_ne hne]
  have hRHS_int : ∀ j : Rest, Integrable (fun z ↦
      S i₀ j.1 * (β j.1 : ℝ) *
        ∫ w, Φ (Function.update β j.1 (β j.1 - 1)) (w, z) ∂(gaussianReal 0 1)) (μ.map Z) :=
    fun j ↦ ((hΦ_int (Function.update β j.1 (β j.1 - 1))).integral_prod_right).const_mul _
  rw [hLHS_congr, integral_finsetSum Finset.univ fun j _ ↦ hRHS_int j]
  have hsum_rest :
      (∑ j : Rest, ∫ z, S i₀ j.1 * (β j.1 : ℝ) *
          ∫ w, Φ (Function.update β j.1 (β j.1 - 1)) (w, z) ∂(gaussianReal 0 1) ∂(μ.map Z)) =
        ∑ j : Rest, S i₀ j.1 * (β j.1 : ℝ) *
          ∫ y, ∏ i, Polynomial.aeval (y i)
            (Polynomial.hermite (Function.update β j.1 (β j.1 - 1) i)) ∂μ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, ← integral_prod_symm _ (hΦ_int (Function.update β j.1 (β j.1 - 1))),
        ← hΦ_to_prod (Function.update β j.1 (β j.1 - 1))]
  rw [hsum_rest]
  exact (Finset.sum_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp)
    (fun j ↦ S i₀ j * (β j : ℝ) * ∫ y, ∏ i, Polynomial.aeval (y i)
      (Polynomial.hermite (Function.update β j (β j - 1) i)) ∂μ)).symm

private lemma sum_update_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ι → ℕ) {i : ι} (hi : 1 ≤ γ i) :
    ∑ k, Function.update γ i (γ i - 1) k = (∑ k, γ k) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update γ i (γ i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i)
  have her : ∑ k ∈ Finset.univ.erase i, Function.update γ i (γ i - 1) k =
      ∑ k ∈ Finset.univ.erase i, γ k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
  simp only [Function.update_self] at h1; omega

end HermiteMoments

/-- A centered unit-diagonal Gaussian expectation of a product of Hermite polynomials vanishes
whenever the total degree `∑ i, α i` is odd. -/
theorem integral_prod_hermite_multivariateGaussian_eq_zero_of_odd {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {α : ι → ℕ} (hodd : Odd (∑ i, α i)) :
    ∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))
      ∂(multivariateGaussian 0 S) = 0 := by
  suffices hstrong : ∀ m : ℕ, ∀ γ : ι → ℕ, ∑ i, γ i = m → Odd m →
      ∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (γ i))
        ∂(multivariateGaussian 0 S) = 0 from
    hstrong (∑ i, α i) α rfl hodd
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro γ hsum hm_odd
    have hpos : 0 < ∑ i, γ i := by rw [hsum]; exact hm_odd.pos
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    let β : ι → ℕ := Function.update γ i₀ (γ i₀ - 1)
    have hγ : γ = Function.update β i₀ (β i₀ + 1) := by
      ext i; by_cases hi : i = i₀ <;> simp [β, hi]; omega
    rw [hγ, integral_prod_hermite_update_succ hS hdiag i₀ β]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hbj : β j = 0
    · simp [hbj]
    · have hsum_β : ∑ i, β i = m - 1 := by rw [← hsum]; exact sum_update_sub_one γ (by omega)
      have hm_ge2 : 2 ≤ m := by
        have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hsum_γ' : ∑ i, Function.update β j (β j - 1) i = m - 2 := by
        rw [sum_update_sub_one β (by omega), hsum_β]; omega
      have hm2_odd : Odd (m - 2) := by obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k - 1, by omega⟩
      rw [ih (m - 2) (by omega) (Function.update β j (β j - 1)) hsum_γ' hm2_odd, mul_zero]

/-- A centered unit-diagonal Gaussian expectation of a product of Hermite polynomials vanishes
whenever one coordinate degree exceeds the sum of all remaining coordinate degrees. -/
theorem integral_prod_hermite_multivariateGaussian_eq_zero_of_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {α : ι → ℕ} (hlt : ∃ i, α i > ∑ j ∈ Finset.univ.erase i, α j) :
    ∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (α i))
      ∂(multivariateGaussian 0 S) = 0 := by
  suffices hstrong : ∀ m : ℕ, ∀ γ : ι → ℕ, ∑ i, γ i = m →
      (∃ i, γ i > ∑ j ∈ Finset.univ.erase i, γ j) →
      ∫ y, ∏ i, Polynomial.aeval (y i) (Polynomial.hermite (γ i))
        ∂(multivariateGaussian 0 S) = 0 from
    hstrong (∑ i, α i) α rfl hlt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro γ hsum ⟨i₀, hi₀⟩
    have hi₀_pos : 1 ≤ γ i₀ := by omega
    let β : ι → ℕ := Function.update γ i₀ (γ i₀ - 1)
    have hγ : γ = Function.update β i₀ (β i₀ + 1) := by
      ext i; by_cases hi : i = i₀ <;> simp [β, hi]; omega
    rw [hγ, integral_prod_hermite_update_succ hS hdiag i₀ β]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    by_cases hbj : β j = 0
    · simp [hbj]
    · have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      let γ' : ι → ℕ := Function.update β j (β j - 1)
      have hm_ge2 : 2 ≤ m := by
        have h1 := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i₀)
        have h2 := Finset.single_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _) hj
        have hgj : γ j = β j := (Function.update_of_ne hj_ne _ _).symm; omega
      have hsum_γ' : ∑ i, γ' i = m - 2 := by
        have hsum_β : ∑ i, β i = m - 1 := by rw [← hsum]; exact sum_update_sub_one γ hi₀_pos
        rw [show ∑ i, γ' i = (∑ i, β i) - 1 from sum_update_sub_one β (by omega), hsum_β]; omega
      have hlt' : γ' i₀ > ∑ l ∈ Finset.univ.erase i₀, γ' l := by
        have hi₀_eq : γ' i₀ = γ i₀ - 1 := by simp [γ', β, Function.update_of_ne hj_ne.symm]
        have hsplit_β := (Finset.add_sum_erase (Finset.univ.erase i₀) β hj).symm
        have hsplit_γ' := (Finset.add_sum_erase (Finset.univ.erase i₀) γ' hj).symm
        have her_eq : ∑ l ∈ (Finset.univ.erase i₀).erase j, γ' l =
            ∑ l ∈ (Finset.univ.erase i₀).erase j, β l :=
          Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
        have her_γ : ∑ l ∈ Finset.univ.erase i₀, β l = ∑ l ∈ Finset.univ.erase i₀, γ l :=
          Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
        have hgj' : γ' j = β j - 1 := Function.update_self _ _ _; omega
      rw [ih (m - 2) (by omega) γ' hsum_γ' ⟨i₀, hlt'⟩, mul_zero]

/-! ### 5. Sharpness Counterexample in Dimension 3 -/

private lemma strictPairDeg_const_finThree (k : ℕ) (i : Fin 3) :
    strictPairDeg (fun _ : StrictPair (Fin 3) ↦ k) i = 2 * k := by
  let p01 : StrictPair (Fin 3) := ⟨0, 1, by decide⟩
  let p02 : StrictPair (Fin 3) := ⟨0, 2, by decide⟩
  let p12 : StrictPair (Fin 3) := ⟨1, 2, by decide⟩
  have huniv : (Finset.univ : Finset (StrictPair (Fin 3))) = {p01, p02, p12} := by
    ext ⟨a, b, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [p01, p02, p12]
  simp only [strictPairDeg_apply, huniv,
    Finset.sum_insert (by decide : p01 ∉ ({p02, p12} : Finset _)),
    Finset.sum_insert (by decide : p02 ∉ ({p12} : Finset _)), Finset.sum_singleton]
  fin_cases i <;> simp [p01, p02, p12, two_mul]

private lemma odd_doubleFactorial_div_factorial_growth (k : ℕ) (hk : 1 ≤ k) :
    (4 / 5 : ℝ) ^ (k + 1) * (((2 * (k + 1) - 1 : ℕ)‼ : ℝ) / ((k + 1).factorial : ℝ)) ≥
      (6 / 5 : ℝ) * ((4 / 5 : ℝ) ^ k * (((2 * k - 1 : ℕ)‼ : ℝ) / (k.factorial : ℝ))) := by
  have h1 : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
  have hdf : ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1 : ℕ)‼ : ℝ) := by
    rw [h1, Nat.doubleFactorial_add_two, show 2 * k - 1 + 2 = 2 * k + 1 by omega]
    push_cast; ring
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [pow_succ, hdf, hfac]
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hratio : (6 / 5 : ℝ) ≤ (4 / 5 : ℝ) * (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; nlinarith
  calc (6 / 5 : ℝ) * ((4 / 5 : ℝ) ^ k * (((2 * k - 1 : ℕ)‼ : ℝ) / (k.factorial : ℝ)))
      ≤ ((4 / 5 : ℝ) * (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) *
          ((4 / 5 : ℝ) ^ k * (((2 * k - 1 : ℕ)‼ : ℝ) / (k.factorial : ℝ))) := by gcongr
    _ = _ := by ring

private lemma finThreeEquicorr_posDef :
    (Matrix.of (fun i j : Fin 3 ↦ if i = j then (1 : ℝ) else 4 / 5)).PosDef := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else (4 / 5 : ℝ)
  have hS_symm : S.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, S]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hS_symm)
      fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ S *ᵥ x =
      (1 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (4 / 5 : ℝ) * (x 0 + x 1 + x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, S, Matrix.of_apply]
    norm_num; ring
  rw [hsum]
  have hx_ne : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 > 0 := by
    by_contra hle; push Not at hle
    exact hx <| funext fun i ↦ by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [sq_nonneg (x 0 + x 1 + x 2)]

private lemma volume_finThree_slab_eq_top :
    let B : Set (Fin 3 → ℝ) :=
      {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 1 ∈ Set.Icc (x 0) (x 0 + 1) ∧ x 2 ∈ Set.Icc (x 0) (x 0 + 1)}
    MeasurableSet B ∧ (volume : Measure (Fin 3 → ℝ)) B = ⊤ := by
  let B : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 1 ∈ Set.Icc (x 0) (x 0 + 1) ∧ x 2 ∈ Set.Icc (x 0) (x 0 + 1)}
  have hB_meas : MeasurableSet B :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      (((measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
        (measurableSet_le (measurable_pi_apply 1)
          ((measurable_pi_apply 0).add measurable_const))).inter
        ((measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 2)).inter
          (measurableSet_le (measurable_pi_apply 2)
            ((measurable_pi_apply 0).add measurable_const))))
  refine ⟨hB_meas, ?_⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  rw [← hmp.measure_preimage hB_meas.nullMeasurableSet]
  let B' : Set (ℝ × (Fin 2 → ℝ)) :=
    {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1 ∧ p.2 ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc p.1 (p.1 + 1)}
  have hpre : e ⁻¹' B = B' := by
    ext ⟨s, y⟩
    simp only [e, B, B', Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun ⟨hs, hy1, hy2⟩ ↦ ⟨hs, fun i ↦ by fin_cases i <;> assumption⟩,
      fun ⟨hs, hy⟩ ↦ ⟨hs, hy 0, hy 1⟩⟩
  rw [hpre, Measure.volume_eq_prod, Measure.prod_apply (hpre ▸ hB_meas.preimage e.measurable)]
  have hslice : ∫⁻ s : ℝ, (volume : Measure (Fin 2 → ℝ)) (Prod.mk s ⁻¹' B') =
      ∫⁻ s : ℝ, (Set.Ici (0 : ℝ)).indicator 1 s := by
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : 0 ≤ s
    · have hpre_s : Prod.mk s ⁻¹' B' = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc s (s + 1) := by
        ext y; simp [B', hs]
      rw [hpre_s, Set.indicator_of_mem (Set.mem_Ici.mpr hs), Pi.one_apply, volume_pi, Measure.pi_pi]
      simp [Real.volume_Icc]
    · have hpre_s : Prod.mk s ⁻¹' B' = ∅ := by ext y; simp [B', hs]
      rw [hpre_s, measure_empty, Set.indicator_of_notMem (Set.mem_Ici.not.mpr hs)]
  rw [hslice, lintegral_indicator measurableSet_Ici]; simp [Real.volume_Ici]

private lemma finThreeEquicorr_not_memLp_two :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else (4 / 5 : ℝ)
    ¬ MemLp (fun x : Fin 3 → ℝ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
        ∏ i, gaussianPDFReal 0 1 (x i))
      2 (Measure.pi fun _ : Fin 3 ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  intro S hmem
  have hS_pd : S.PosDef := finThreeEquicorr_posDef
  let f : (Fin 3 → ℝ) → ℝ := fun x ↦
    TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
      ∏ i, gaussianPDFReal 0 1 (x i)
  have hint := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin 3), ← volume_pi,
    integrable_withDensity_iff_integrable_smul₀'
      (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin 3)).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  let Sinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (45 / 13 : ℝ) else (-20 / 13 : ℝ)
  have hSinv : S⁻¹ = Sinv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  let C_S : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let C_I : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2)
  have hC_pos : 0 < C_S ^ 2 / C_I := by have hdet : 0 < S.det := hS_pd.det_pos; positivity
  obtain ⟨hB_meas, hvolB⟩ := volume_finThree_slab_eq_top
  let B : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 1 ∈ Set.Icc (x 0) (x 0 + 1) ∧ x 2 ∈ Set.Icc (x 0) (x 0 + 1)}
  let c₀ : ℝ := C_S ^ 2 / C_I * Real.exp (-77 / 13)
  have hc₀_pos : 0 < c₀ := mul_pos hC_pos (Real.exp_pos _)
  have hlower : ∀ x ∈ B,
      c₀ ≤ (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal • ‖f x‖ ^ 2 := by
    intro x ⟨hx0, hx1, hx2⟩
    have hprod_pos : 0 < ∏ i, gaussianPDFReal 0 1 (x i) :=
      TauCeti.Probability.prod_gaussianPDFReal_pos (Fin 3) x
    rw [ENNReal.toReal_ofReal hprod_pos.le, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    dsimp only [f]
    have hdiv : (∏ i, gaussianPDFReal 0 1 (x i)) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) ^ 2 /
          (∏ i, gaussianPDFReal 0 1 (x i)) ^ 2) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) ^ 2 /
          ∏ i, gaussianPDFReal 0 1 (x i) := by field_simp [hprod_pos.ne']
    rw [div_pow, hdiv, TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin 3) x]
    dsimp only [c₀, C_S, C_I]
    simp only [sub_zero, mul_pow, ← Real.exp_nat_mul]
    rw [mul_div_mul_comm, ← Real.exp_sub]
    gcongr
    rw [show ((2 : ℕ) : ℝ) = 2 from by norm_num]
    have hquad : 2 * ⟪WithLp.toLp 2 x, S⁻¹.toEuclideanLin (WithLp.toLp 2 x)⟫ -
          ∑ i : Fin 3, x i ^ 2 =
        (-9 / 13 : ℝ) * x 0 ^ 2 - (6 / 13 : ℝ) * x 0 * ((x 1 - x 0) + (x 2 - x 0)) +
          (77 / 13 : ℝ) * ((x 1 - x 0) ^ 2 + (x 2 - x 0) ^ 2) -
          (80 / 13 : ℝ) * (x 1 - x 0) * (x 2 - x 0) := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
        Matrix.inner_toEuclideanCLM, hSinv]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Sinv, Matrix.of_apply]
      norm_num; ring
    have hu1 : 0 ≤ x 1 - x 0 := sub_nonneg.mpr hx1.1
    have hv1 : 0 ≤ x 2 - x 0 := sub_nonneg.mpr hx2.1
    have hsq1 : (x 1 - x 0) ^ 2 ≤ 1 := by nlinarith [hx1.2]
    have hsq2 : (x 2 - x 0) ^ 2 ≤ 1 := by nlinarith [hx2.2]
    have hbound : 2 * ⟪WithLp.toLp 2 x, S⁻¹.toEuclideanLin (WithLp.toLp 2 x)⟫ -
        ∑ i : Fin 3, x i ^ 2 ≤ 154 / 13 := by
      rw [hquad]
      nlinarith [sq_nonneg (x 0), mul_nonneg hx0 (add_nonneg hu1 hv1), mul_nonneg hu1 hv1]
    linarith
  have htop : ∫⁻ x : Fin 3 → ℝ,
      ‖(ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal • ‖f x‖ ^ 2‖ₑ = ⊤ := by
    refine eq_top_iff.mpr ?_
    have hle : ∫⁻ _ in B, ENNReal.ofReal c₀ ≤ ∫⁻ x : Fin 3 → ℝ,
        ‖(ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal • ‖f x‖ ^ 2‖ₑ := by
      refine le_trans (setLIntegral_mono' hB_meas fun x hx ↦ ?_) (setLIntegral_le_lintegral _ _)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_trans hc₀_pos.le (hlower x hx))]
      exact ENNReal.ofReal_le_ofReal (hlower x hx)
    rw [setLIntegral_const, hvolB, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne'] at hle
    exact hle
  exact hint.hasFiniteIntegral.ne htop

private lemma finThreeEquicorr_not_summable :
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else (4 / 5 : ℝ)
    ¬ Summable (fun w : StrictPair (Fin 3) → ℕ ↦
      (∏ p : StrictPair (Fin 3), S p.fst p.snd ^ w p / ((w p).factorial : ℝ)) *
        ∏ i : Fin 3, Polynomial.aeval ((0 : EuclideanSpace ℝ (Fin 3)) i)
          (Polynomial.hermite (strictPairDeg w i)) *
          gaussianPDFReal 0 1 ((0 : EuclideanSpace ℝ (Fin 3)) i)) := by
  intro S hsum
  let wDiag : ℕ → StrictPair (Fin 3) → ℕ := fun k _ ↦ k
  have hinj : Function.Injective wDiag := fun k₁ k₂ h ↦ congrFun h ⟨0, 1, by decide⟩
  have hlim := (hsum.comp_injective hinj).tendsto_atTop_zero
  let b : ℕ → ℝ := fun k ↦ (4 / 5 : ℝ) ^ k * (((2 * k - 1 : ℕ)‼ : ℝ) / (k.factorial : ℝ))
  have hb_ge : ∀ k : ℕ, 3 ≤ k → 1 ≤ b k := by
    have hb3 : 1 ≤ b 3 := by dsimp only [b]; norm_num [Nat.doubleFactorial, Nat.factorial]
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using hb3
    | succ m ih =>
      have hstep := odd_doubleFactorial_div_factorial_growth (m + 3) (by omega)
      have hb_nn : 0 ≤ b (m + 3) := by positivity
      exact (ih (by omega)).trans
        ((by linarith : b (m + 3) ≤ (6 / 5 : ℝ) * b (m + 3)).trans
          (by simpa [b, add_assoc] using hstep))
  have hphi : 0 < gaussianPDFReal 0 1 0 ^ 3 :=
    pow_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero) 3
  have hterm_norm : ∀ k : ℕ, 3 ≤ k → gaussianPDFReal 0 1 0 ^ 3 ≤
      ‖(∏ p : StrictPair (Fin 3), S p.fst p.snd ^ wDiag k p / ((wDiag k p).factorial : ℝ)) *
        ∏ i : Fin 3, Polynomial.aeval ((0 : EuclideanSpace ℝ (Fin 3)) i)
          (Polynomial.hermite (strictPairDeg (wDiag k) i)) *
          gaussianPDFReal 0 1 ((0 : EuclideanSpace ℝ (Fin 3)) i)‖ := by
    intro k hk
    have hcard : Fintype.card (StrictPair (Fin 3)) = 3 := by decide
    have hS_off : ∀ p : StrictPair (Fin 3), S p.fst p.snd = 4 / 5 := fun p ↦ by simp [S, p.lt.ne]
    have hH2k : Polynomial.aeval (0 : ℝ) (Polynomial.hermite (2 * k)) =
        (-1 : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) := by
      have hcoeff := Polynomial.coeff_hermite_explicit k 0
      simp only [add_zero, Nat.choose_zero_right] at hcoeff
      simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff]
    have hnorm_eq :
        ‖(∏ p : StrictPair (Fin 3), S p.fst p.snd ^ wDiag k p / ((wDiag k p).factorial : ℝ)) *
          ∏ i : Fin 3, Polynomial.aeval ((0 : EuclideanSpace ℝ (Fin 3)) i)
            (Polynomial.hermite (strictPairDeg (wDiag k) i)) *
            gaussianPDFReal 0 1 ((0 : EuclideanSpace ℝ (Fin 3)) i)‖ =
        gaussianPDFReal 0 1 0 ^ 3 * (b k) ^ 3 := by
      simp only [wDiag, hS_off, strictPairDeg_const_finThree, PiLp.zero_apply, hH2k,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_div, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * k - 1 : ℕ)‼ : ℝ)),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 0)]
      dsimp only [b]; ring
    rw [hnorm_eq]; have hbk : 1 ≤ b k ^ 3 := one_le_pow₀ (hb_ge k hk); nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim.norm (gaussianPDFReal 0 1 0 ^ 3) hphi
  have h1 := hterm_norm (max N 3) (le_max_right N 3)
  have h2 := hN (max N 3) (le_max_left N 3)
  simp only [Real.dist_eq, norm_zero, sub_zero, abs_norm, Function.comp_apply] at h2; linarith

/-- **Sharpness counterexample in dimension 3.** There exists a positive-definite real
correlation matrix `S : Matrix (Fin 3) (Fin 3) ℝ` with unit diagonal (the equicorrelation matrix
with off-diagonal entry `4 / 5`) such that `2 • 1 - S` fails to be positive definite, the density
ratio `multivariateGaussianPDFReal 0 S / ∏ i, gaussianPDFReal 0 1` fails to lie in `L²(γ³)`, and
the 3D Kibble–Slepian series at `0 : EuclideanSpace ℝ (Fin 3)` is not summable. -/
theorem exists_posDef_unitDiag_not_memLp_two_and_kibbleSlepian_diverges :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      S.PosDef ∧
      (∀ i, S i i = 1) ∧
      ¬ (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).PosDef ∧
      ¬ MemLp (fun x : Fin 3 → ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 S (WithLp.toLp 2 x) /
          ∏ i, gaussianPDFReal 0 1 (x i))
        2 (Measure.pi fun _ : Fin 3 ↦ (gaussianReal 0 1 : Measure ℝ)) ∧
      ¬ Summable (fun w : StrictPair (Fin 3) → ℕ ↦
        (∏ p : StrictPair (Fin 3), S p.fst p.snd ^ w p / ((w p).factorial : ℝ)) *
          ∏ i : Fin 3,
            Polynomial.aeval ((0 : EuclideanSpace ℝ (Fin 3)) i)
              (Polynomial.hermite (strictPairDeg w i)) *
            gaussianPDFReal 0 1 ((0 : EuclideanSpace ℝ (Fin 3)) i)) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else (4 / 5 : ℝ)
  have hnot2S : ¬ (2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S).PosDef := by
    intro h2S
    let v : Fin 3 → ℝ := fun _ ↦ 1
    have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have hpos := h2S.dotProduct_mulVec_pos hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply, S,
      Matrix.of_apply, two_smul, v] at hpos
    norm_num at hpos
  exact ⟨S, finThreeEquicorr_posDef, fun i ↦ by simp [S], hnot2S,
    finThreeEquicorr_not_memLp_two, finThreeEquicorr_not_summable⟩

end PaperLib.ProbabilityTheory
