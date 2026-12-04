module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Moments.Pi

/-!
# Quadratic-Form Chernoff Tail Bounds for Real Multivariate Gaussians

Exponential Chernoff concentration bounds for the squared Euclidean norm `‖Z‖ ^ 2` and shifted
squared norm `‖Z - d‖ ^ 2` of a centered real multivariate Gaussian `Z ∼ N(0, Cov)` with
positive-definite covariance `Cov : Matrix ι ι ℝ`.

## Main declarations

* `mem_integrableExpSet_normSq_multivariateGaussian_iff`, `mgf_normSq_multivariateGaussian`:
  exponential integrability and spectral MGF product formula for `‖Z‖ ^ 2`.
* `gaussianNormSq_rightTail_le_of_delta`, `gaussianNormSq_rightTail_le_of_le_one`,
  `gaussianNormSq_rightTail_le_of_one_le`: centered right-tail Chernoff bounds.
* `gaussianShiftedNormSq_leftTail_le_trace_inner`, `gaussianShiftedNormSq_leftTail_le`:
  noncentral left-tail Chernoff bounds in Frobenius-quadratic and `maxEigenvalue` forms.
* `gaussianNormTail_witness_fin_two`: non-degenerate `Fin 2` witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Moment-Generating Function of the Squared Norm -/

section NormSqMGF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential integrability characterization for `‖z‖ ^ 2` under `multivariateGaussian 0 Cov`. -/
theorem mem_integrableExpSet_normSq_multivariateGaussian_iff {Cov : Matrix ι ι ℝ}
    (hCov : Cov.PosSemidef) (s : ℝ) :
    s ∈ integrableExpSet (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
        (multivariateGaussian 0 Cov) ↔
      ∀ j : ι, 2 * s * hCov.isHermitian.eigenvalues j < 1 := by
  have hX : (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) =
      fun z ↦ ⟪z, (1 : Matrix ι ι ℝ).toEuclideanLin z⟫ := by ext z; simp
  have hsqrt : CFC.sqrt Cov * (1 : Matrix ι ι ℝ) * CFC.sqrt Cov = Cov := by
    rw [Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self Cov (Matrix.nonneg_iff_posSemidef.mpr hCov)
  rw [hX, TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff
    Cov Matrix.isHermitian_one s, hsqrt, hCov.isHermitian.posDef_one_sub_smul_iff (2 * s)]

/-- Spectral product formula for the moment-generating function of `‖z‖ ^ 2` under
`multivariateGaussian 0 Cov`. -/
theorem mgf_normSq_multivariateGaussian {Cov : Matrix ι ι ℝ} (hCov : Cov.PosSemidef)
    {s : ℝ} (hs : ∀ j : ι, 2 * s * hCov.isHermitian.eigenvalues j < 1) :
    mgf (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (multivariateGaussian 0 Cov) s =
      ∏ j : ι, (1 - 2 * s * hCov.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ) := by
  have hX : (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) =
      fun z ↦ ⟪z, (1 : Matrix ι ι ℝ).toEuclideanLin z⟫ := by ext z; simp
  have hsqrt : CFC.sqrt Cov * (1 : Matrix ι ι ℝ) * CFC.sqrt Cov = Cov := by
    rw [Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self Cov (Matrix.nonneg_iff_posSemidef.mpr hCov)
  have hpd : (1 - (2 * s) • (CFC.sqrt Cov * (1 : Matrix ι ι ℝ) * CFC.sqrt Cov)).PosDef := by
    rw [hsqrt, hCov.isHermitian.posDef_one_sub_smul_iff (2 * s)]; exact hs
  rw [hX, TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian_sqrt
    Cov Matrix.isHermitian_one hpd, hsqrt, hCov.isHermitian.det_one_sub_smul (2 * s)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact (Real.finsetProd_rpow Finset.univ
    (fun j : ι ↦ 1 - 2 * s * hCov.isHermitian.eigenvalues j)
    (fun j _ ↦ by linarith [hs j]) (-1 / 2 : ℝ)).symm

end NormSqMGF

/-! ### 2. Centered Right-Tail Chernoff Bounds -/

section RightTailBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma maxEigenvalue_pos {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) :
    0 < hCov.isHermitian.maxEigenvalue :=
  hCov.minEigenvalue_pos.trans_le hCov.isHermitian.minEigenvalue_le_maxEigenvalue

/-- **Parametric right-tail Chernoff bound** for the squared Euclidean norm of a centered
multivariate Gaussian vector `Z ∼ N(0, Cov)` with positive-definite covariance `Cov`. -/
theorem gaussianNormSq_rightTail_le_of_delta {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {t δ : ℝ} (ht : 0 < t)
    (hδ : 2 * (Fintype.card ι : ℝ) * hCov.isHermitian.maxEigenvalue * (t + Real.sqrt t) ≤ δ) :
    (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι | Cov.trace + δ < ‖z‖ ^ 2 } ≤
      Real.exp (-(Fintype.card ι : ℝ) * t) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set ν_M : ℝ := hCov.isHermitian.maxEigenvalue
  have hν_pos : 0 < ν_M := maxEigenvalue_pos hCov
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set s : ℝ := Real.sqrt t / (ν_M * (1 + 2 * Real.sqrt t))
  have hs_pos : 0 < s := by positivity
  have hs_ub : 2 * s * ν_M < 1 := by
    rw [show 2 * s * ν_M = 2 * Real.sqrt t / (1 + 2 * Real.sqrt t) by
      dsimp only [s]; field_simp [hν_pos.ne'], div_lt_one (by positivity)]
    linarith
  have h1_sub_2s : 1 - 2 * s * ν_M = 1 / (1 + 2 * Real.sqrt t) := by
    dsimp only [s]; field_simp [hν_pos.ne']; ring
  have heig_bound : ∀ j : ι, 2 * s * hCov.isHermitian.eigenvalues j < 1 := fun j ↦
    (mul_le_mul_of_nonneg_left (hCov.isHermitian.eigenvalues_le_maxEigenvalue j)
      (by positivity)).trans_lt hs_ub
  have hint_mem : s ∈ integrableExpSet (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
      (multivariateGaussian 0 Cov) :=
    (mem_integrableExpSet_normSq_multivariateGaussian_iff hCov.posSemidef s).mpr heig_bound
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (Cov.trace + δ) hs_pos.le
    (integrable_of_mem_integrableExpSet hint_mem)
  have hsub_le : (multivariateGaussian 0 Cov).real
      { z : EuclideanSpace ℝ ι | Cov.trace + δ < ‖z‖ ^ 2 } ≤
      (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι | Cov.trace + δ ≤ ‖z‖ ^ 2 } := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ hz ↦ hz.le))
  have hterm_le : ∀ j : ι, (1 - 2 * s * hCov.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ) ≤
      Real.exp (s * hCov.isHermitian.eigenvalues j + s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)) := by
    intro j; set νj : ℝ := hCov.isHermitian.eigenvalues j
    have hνj_pos : 0 < νj := hCov.eigenvalues_pos j
    have hνj_le : νj ≤ ν_M := hCov.isHermitian.eigenvalues_le_maxEigenvalue j
    have hlog := Real.neg_log_one_sub_sub_le (x := 2 * s * νj) (by positivity) (heig_bound j)
    rw [show (1 - 2 * s * νj) ^ (-1 / 2 : ℝ) = Real.exp ((1 / 2) * (-Real.log (1 - 2 * s * νj)))
      by rw [Real.rpow_def_of_pos (by linarith [heig_bound j])]; ring_nf]
    refine Real.exp_le_exp.mpr ?_
    have hquad_le : (2 * s * νj) ^ 2 / (2 * (1 - 2 * s * νj)) ≤
        2 * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)) := by
      have hnum : (2 * s * νj) ^ 2 ≤ 4 * s ^ 2 * ν_M ^ 2 := by
        rw [show (2 * s * νj) ^ 2 = 4 * s ^ 2 * νj ^ 2 by ring]; gcongr
      calc (2 * s * νj) ^ 2 / (2 * (1 - 2 * s * νj))
          ≤ (4 * s ^ 2 * ν_M ^ 2) / (2 * (1 - 2 * s * ν_M)) := div_le_div₀ (by positivity) hnum
            (by linarith) (by linarith [mul_le_mul_of_nonneg_left hνj_le (by positivity : 0 ≤
              2 * s)])
        _ = 2 * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)) := by
            field_simp [hν_pos.ne', (show 1 - 2 * s * ν_M ≠ 0 by linarith)]; ring
    linarith
  have hprod_le : mgf (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (multivariateGaussian 0 Cov) s ≤
      Real.exp (s * Cov.trace + d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M))) := by
    rw [mgf_normSq_multivariateGaussian hCov.posSemidef heig_bound]
    calc ∏ j : ι, (1 - 2 * s * hCov.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ)
        ≤ ∏ j : ι, Real.exp (s * hCov.isHermitian.eigenvalues j +
            s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)) := Finset.prod_le_prod₀
          (fun j _ ↦ Real.rpow_nonneg (by linarith [heig_bound j]) (-1 / 2 : ℝ))
          (fun j _ ↦ hterm_le j)
      _ = Real.exp (∑ j : ι, (s * hCov.isHermitian.eigenvalues j +
            s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M))) := (Real.exp_sum _ _).symm
      _ = Real.exp (s * Cov.trace + d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M))) := by
          have htr : Cov.trace = ∑ j : ι, hCov.isHermitian.eigenvalues j := by
            simpa [RCLike.ofReal_real_eq_id] using hCov.isHermitian.trace_eq_sum_eigenvalues
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← htr]
  have hexp_bound : -s * (Cov.trace + δ) +
      (s * Cov.trace + d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M))) ≤ -d * t := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hsecond : d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)) =
        d * t / (1 + 2 * Real.sqrt t) := by
      rw [h1_sub_2s]; dsimp only [s]; field_simp [hν_pos.ne']; nlinarith [hsq]
    have hfirst : -s * (2 * d * ν_M * (t + Real.sqrt t)) =
        -(2 * d * t * (1 + Real.sqrt t)) / (1 + 2 * Real.sqrt t) := by
      dsimp only [s]; field_simp [hν_pos.ne']; nlinarith [hsq]
    have hsum : -(2 * d * t * (1 + Real.sqrt t)) / (1 + 2 * Real.sqrt t) +
        d * t / (1 + 2 * Real.sqrt t) = -d * t := by field_simp; ring
    nlinarith [hfirst, hsecond, hsum]
  calc (multivariateGaussian 0 Cov).real { z : EuclideanSpace ℝ ι | Cov.trace + δ < ‖z‖ ^ 2 }
      ≤ (multivariateGaussian 0 Cov).real
          { z : EuclideanSpace ℝ ι | Cov.trace + δ ≤ ‖z‖ ^ 2 } := hsub_le
    _ ≤ Real.exp (-s * (Cov.trace + δ)) *
          mgf (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (multivariateGaussian 0 Cov) s := hchernoff
    _ ≤ Real.exp (-s * (Cov.trace + δ)) *
          Real.exp (s * Cov.trace + d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M))) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (-s * (Cov.trace + δ) +
          (s * Cov.trace + d * (s ^ 2 * ν_M ^ 2 / (1 - 2 * s * ν_M)))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-d * t) := Real.exp_le_exp.mpr hexp_bound

/-- **Small-exponent right-tail Chernoff bound** (`0 < t ≤ 1`) for the squared Euclidean norm of
a centered multivariate Gaussian vector `Z ∼ N(0, Cov)`. -/
theorem gaussianNormSq_rightTail_le_of_le_one {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι |
          Cov.trace + 4 * hCov.isHermitian.maxEigenvalue * (Fintype.card ι : ℝ) * Real.sqrt t <
            ‖z‖ ^ 2 } ≤
      Real.exp (-(Fintype.card ι : ℝ) * t) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hν_pos : 0 < hCov.isHermitian.maxEigenvalue := maxEigenvalue_pos hCov
  have hsqrt_ge : t ≤ Real.sqrt t := by
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht₀.le).symm
      _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_one.mpr ht₁) (Real.sqrt_nonneg _)
      _ = Real.sqrt t := one_mul _
  refine gaussianNormSq_rightTail_le_of_delta hCov ht₀ ?_
  nlinarith [mul_pos hd_pos hν_pos, hsqrt_ge]

/-- **Large-exponent right-tail Chernoff bound** (`1 ≤ t`) for the squared Euclidean norm of a
centered multivariate Gaussian vector `Z ∼ N(0, Cov)`. -/
theorem gaussianNormSq_rightTail_le_of_one_le {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {t : ℝ} (ht : 1 ≤ t) :
    (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι |
          Cov.trace + 4 * hCov.isHermitian.maxEigenvalue * (Fintype.card ι : ℝ) * t <
            ‖z‖ ^ 2 } ≤
      Real.exp (-(Fintype.card ι : ℝ) * t) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hν_pos : 0 < hCov.isHermitian.maxEigenvalue := maxEigenvalue_pos hCov
  have hsqrt_le : Real.sqrt t ≤ t := by
    calc Real.sqrt t ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = t := Real.sqrt_sq (by linarith)
  refine gaussianNormSq_rightTail_le_of_delta hCov (by linarith) ?_
  nlinarith [mul_pos hd_pos hν_pos, hsqrt_le]

end RightTailBounds

/-! ### 3. Noncentral Left-Tail Chernoff Bounds -/

section LeftTailBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma log_one_add_ge_div {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have h1 : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hsimp : -((1 + x)⁻¹ - 1) = x / (1 + x) := by field_simp [h1.ne']; ring
  linarith

private lemma sub_div_one_add_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a - a / (1 + y) ≤ a * y := by
  have h1 : 0 < 1 + y := by linarith
  calc a - a / (1 + y) = a * y / (1 + y) := by field_simp [h1.ne']; ring
    _ ≤ a * y := div_le_self (mul_nonneg ha hy) (by linarith)

omit [Nonempty ι] in
private lemma gaussian_diag_decomposition {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) :
    let L : Matrix ι ι ℝ :=
      (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun k ↦ Real.sqrt (hCov.isHermitian.eigenvalues k))
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun w : ι → ℝ ↦ L.toEuclideanLin (WithLp.toLp 2 w)) =
      multivariateGaussian 0 Cov := by
  intro L
  have hLL : L * 1 * Lᵀ = Cov := by
    rw [Matrix.mul_one]; ext i j
    rw [Matrix.mul_apply, hCov.isHermitian.apply_eq_sum_eigenvalues i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [L]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_diagonal, star_trivial,
      show (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k *
          Real.sqrt (hCov.isHermitian.eigenvalues k) *
          ((hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) j k *
            Real.sqrt (hCov.isHermitian.eigenvalues k)) =
          (Real.sqrt (hCov.isHermitian.eigenvalues k) *
            Real.sqrt (hCov.isHermitian.eigenvalues k)) *
            (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k *
            (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) j k by ring,
      Real.mul_self_sqrt (hCov.eigenvalues_pos k).le]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, hLL] at h1
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop)] at h1
  simpa only [WithLp.ofLp_zero, Pi.zero_apply, Function.comp_def] using h1

/-- **Exact spectral-quadratic noncentral left-tail Chernoff bound**: for positive-definite `Cov`,
shift vector `d`, and `δ < ‖d‖ ^ 2`,
$$\Pr_{Z \sim \mathcal{N}(0, \mathrm{Cov})}\bigl[\|Z - d\|^2 \le \mathrm{tr}(\mathrm{Cov}) +
\delta\bigr]
  \le \exp\!\left(-\frac{(\|d\|^2 - \delta)^2}{8\bigl(\mathrm{tr}(\mathrm{Cov}^2) +
    \langle d, \mathrm{Cov}\,d\rangle\bigr)}\right).$$ -/
theorem gaussianShiftedNormSq_leftTail_le_trace_inner {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    (d : EuclideanSpace ℝ ι) {δ : ℝ} (hδ : δ < ‖d‖ ^ 2) :
    (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι | ‖z - d‖ ^ 2 ≤ Cov.trace + δ } ≤
      Real.exp (-(‖d‖ ^ 2 - δ) ^ 2 /
        (8 * ((Cov ^ 2).trace + ⟪d, Cov.toEuclideanLin d⟫))) := by
  let eb := hCov.isHermitian.eigenvectorBasis
  let ν : ι → ℝ := hCov.isHermitian.eigenvalues
  let c : ι → ℝ := fun k ↦ eb.repr d k
  let b : ι → ℝ := fun k ↦ c k / Real.sqrt (ν k)
  let L : Matrix ι ι ℝ :=
    (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun k ↦ Real.sqrt (ν k))
  let R : (ι → ℝ) → ℝ := fun w ↦ ∑ k : ι, ν k * (w k - b k) ^ 2
  have htr_sq : (Cov ^ 2).trace = ∑ k : ι, ν k ^ 2 := by
    simpa [ν, RCLike.ofReal_real_eq_id] using hCov.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
  have hinner_eq : ⟪d, Cov.toEuclideanLin d⟫ = ∑ k : ι, ν k * c k ^ 2 := by
    have hsum_d : ∑ k : ι, c k • eb k = d := by
      simpa only [c, eb.repr_apply_apply] using eb.sum_repr' d
    have hspec := hCov.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hsum_d] at hspec; simpa [ν, Real.norm_eq_abs, sq_abs] using hspec
  have htr_sq_pos : 0 < (Cov ^ 2).trace := by
    rw [htr_sq]
    exact Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hCov.eigenvalues_pos k)) Finset.univ_nonempty
  have hinner_nonneg : 0 ≤ ⟪d, Cov.toEuclideanLin d⟫ := by
    rw [hinner_eq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCov.eigenvalues_pos k).le (sq_nonneg _)
  set V : ℝ := (Cov ^ 2).trace + ⟪d, Cov.toEuclideanLin d⟫
  have hV_pos : 0 < V := by linarith
  set s : ℝ := (‖d‖ ^ 2 - δ) / (4 * V)
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hδ) (by positivity)
  have hνb : ∀ k : ι, ν k * b k ^ 2 = c k ^ 2 := fun k ↦ by
    have hνk_pos : 0 < ν k := hCov.eigenvalues_pos k
    have hsq : Real.sqrt (ν k) ^ 2 = ν k := Real.sq_sqrt hνk_pos.le
    dsimp only [b]; field_simp [(Real.sqrt_pos.mpr hνk_pos).ne']; nlinarith [hsq]
  have hparseval : ∀ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 = ∑ k : ι, (eb.repr v k) ^ 2 := fun v ↦ by
    rw [← eb.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs]
  have hL_repr : ∀ (w : ι → ℝ) (k : ι),
      eb.repr (L.toEuclideanLin (WithLp.toLp 2 w)) k = w k * Real.sqrt (ν k) := fun w k ↦ by
    have hek : ∀ k' i, (eb k').ofLp i =
        (hCov.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k' := fun k' i ↦ by
      simp [eb, Matrix.IsHermitian.eigenvectorBasis]
    have hsum_ofLp : ∀ s : Finset ι, (∑ j ∈ s, (w j * Real.sqrt (ν j)) • eb j).ofLp =
        ∑ j ∈ s, (w j * Real.sqrt (ν j)) • (eb j).ofLp := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih, WithLp.ofLp_add]
    have hLvec : L.toEuclideanLin (WithLp.toLp 2 w) =
        ∑ j : ι, (w j * Real.sqrt (ν j)) • eb j := by
      ext i
      simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_diagonal, WithLp.ofLp_toLp, hsum_ofLp, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hek j i]; ring
    rw [hLvec, map_sum]; simp [OrthonormalBasis.repr_self eb, Pi.single_apply]
  have hnorm_R : ∀ w : ι → ℝ, ‖L.toEuclideanLin (WithLp.toLp 2 w) - d‖ ^ 2 = R w := fun w ↦ by
    rw [hparseval]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, hL_repr w k]
    have hνk_pos : 0 < ν k := hCov.eigenvalues_pos k
    have hsq : Real.sqrt (ν k) ^ 2 = ν k := Real.sq_sqrt hνk_pos.le
    dsimp only [b, c]; field_simp [(Real.sqrt_pos.mpr hνk_pos).ne']; nlinarith [hsq]
  have hd_sq_eq : ‖d‖ ^ 2 = ∑ k : ι, ν k * b k ^ 2 := by
    rw [hparseval d]; exact Finset.sum_congr rfl fun k _ ↦ (hνb k).symm
  have hν_sq_b_eq : ∑ k : ι, ν k ^ 2 * b k ^ 2 = ⟪d, Cov.toEuclideanLin d⟫ := by
    rw [hinner_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ν k ^ 2 * b k ^ 2 = ν k * (ν k * b k ^ 2) by ring, hνb k]
  let π₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmeas_eq : (multivariateGaussian 0 Cov).real
      { z : EuclideanSpace ℝ ι | ‖z - d‖ ^ 2 ≤ Cov.trace + δ } =
      π₀.real { w : ι → ℝ | R w ≤ Cov.trace + δ } := by
    have hmeas_set : MeasurableSet { z : EuclideanSpace ℝ ι | ‖z - d‖ ^ 2 ≤ Cov.trace + δ } :=
      isClosed_le (by fun_prop) continuous_const |>.measurableSet
    rw [← gaussian_diag_decomposition hCov, measureReal_def, measureReal_def,
      Measure.map_apply (by fun_prop) hmeas_set]
    congr 2; ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [hnorm_R]
  have hint_neg : Integrable (fun w : ι → ℝ ↦ Real.exp (-s * R w)) π₀ := by
    have hmeas_R : Measurable R := Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).sub measurable_const |>.pow_const 2)
    simpa [neg_mul] using ProbabilityTheory.integrable_exp_mul_of_le (μ := π₀) s 0 hs_pos.le
      hmeas_R.neg.aemeasurable (ae_of_all _ fun w ↦ neg_nonpos.mpr
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCov.eigenvalues_pos k).le (sq_nonneg _)))
  have hchernoff := ProbabilityTheory.measure_le_le_exp_mul_mgf (Cov.trace + δ)
    (neg_nonpos.mpr hs_pos.le) hint_neg
  have hmgf_prod : mgf R π₀ (-s) =
      ∏ k : ι, mgf (fun u : ℝ ↦ ν k * (u - b k) ^ 2) (gaussianReal 0 1) (-s) := by
    simpa [R, π₀] using (TauCeti.mgf_sum_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
      (fun k (u : ℝ) ↦ ν k * (u - b k) ^ 2) (-s))
  have hmgf_coord : ∀ k : ι, mgf (fun u : ℝ ↦ ν k * (u - b k) ^ 2) (gaussianReal 0 1) (-s) =
      (1 + 2 * s * ν k) ^ (-1 / 2 : ℝ) * Real.exp (-s * ν k * b k ^ 2 / (1 + 2 * s * ν k)) :=
    fun k ↦ by
      have hshift : (gaussianReal (0 : ℝ) 1).map (fun u : ℝ ↦ u - b k) = gaussianReal (-b k) 1 :=
        by simpa [sub_eq_add_neg, add_comm] using
          TauCeti.Probability.gaussianReal_map_const_add_const_mul (0 : ℝ) 1 (-b k) 1
      have h1 : mgf (fun u : ℝ ↦ ν k * (u - b k) ^ 2) (gaussianReal 0 1) (-s) =
          mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal (-b k) 1) (-s * ν k) := by
        rw [← hshift, mgf_map (by fun_prop) (by fun_prop)]
        simp only [mgf, Function.comp_def]; exact integral_congr_ae (ae_of_all _ fun u ↦ by ring_nf)
      rw [h1, TauCeti.Probability.mgf_sq_gaussianReal_one (-b k)
        (by have := hCov.eigenvalues_pos k; nlinarith),
        show 1 - 2 * (-s * ν k) = 1 + 2 * s * ν k by ring]; ring_nf
  have hcoord_bound : ∀ k : ι, Real.exp (s * (ν k + ν k * b k ^ 2)) *
        mgf (fun u : ℝ ↦ ν k * (u - b k) ^ 2) (gaussianReal 0 1) (-s) ≤
      Real.exp (2 * s ^ 2 * ν k ^ 2 + 2 * s ^ 2 * ν k ^ 2 * b k ^ 2) := fun k ↦ by
    rw [hmgf_coord k]
    have hνk_pos : 0 < ν k := hCov.eigenvalues_pos k
    have hden_pos : 0 < 1 + 2 * s * ν k := by positivity
    rw [show (1 + 2 * s * ν k) ^ (-1 / 2 : ℝ) = Real.exp ((-1 / 2 : ℝ) * Real.log (1 + 2 * s * ν k))
      by rw [Real.rpow_def_of_pos hden_pos, mul_comm], ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog := log_one_add_ge_div (by positivity : 0 ≤ 2 * s * ν k)
    have hlog_half : s * ν k / (1 + 2 * s * ν k) ≤ (1 / 2 : ℝ) * Real.log (1 + 2 * s * ν k) := by
      rw [show 2 * s * ν k / (1 + 2 * s * ν k) = 2 * (s * ν k / (1 + 2 * s * ν k)) by ring] at hlog
      linarith
    have h1 := sub_div_one_add_le (by positivity : 0 ≤ s * ν k) (by positivity : 0 ≤ 2 * s * ν k)
    have h2 := sub_div_one_add_le (by positivity : 0 ≤ s * ν k * b k ^ 2)
      (by positivity : 0 ≤ 2 * s * ν k)
    linarith [show s * ν k * (2 * s * ν k) = 2 * s ^ 2 * ν k ^ 2 by ring,
      show s * ν k * b k ^ 2 * (2 * s * ν k) = 2 * s ^ 2 * ν k ^ 2 * b k ^ 2 by ring,
      show s * ν k * b k ^ 2 - s * ν k * b k ^ 2 / (1 + 2 * s * ν k) =
        s * ν k * b k ^ 2 + -s * ν k * b k ^ 2 / (1 + 2 * s * ν k) by ring]
  have htr : Cov.trace = ∑ k : ι, ν k := by
    simpa [ν, RCLike.ofReal_real_eq_id] using hCov.isHermitian.trace_eq_sum_eigenvalues
  have hmgf_bound : Real.exp (s * (Cov.trace + ‖d‖ ^ 2)) * mgf R π₀ (-s) ≤
      Real.exp (2 * s ^ 2 * V) := by
    have hsum_eq : s * (Cov.trace + ‖d‖ ^ 2) = ∑ k : ι, s * (ν k + ν k * b k ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← htr, ← hd_sq_eq]
    have hsum_V : ∑ k : ι, (2 * s ^ 2 * ν k ^ 2 + 2 * s ^ 2 * ν k ^ 2 * b k ^ 2) =
        2 * s ^ 2 * V := by
      have h2 : ∑ k : ι, 2 * s ^ 2 * ν k ^ 2 * b k ^ 2 =
          2 * s ^ 2 * ∑ k : ι, ν k ^ 2 * b k ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htr_sq, h2, hν_sq_b_eq]; dsimp only [V]; ring
    calc Real.exp (s * (Cov.trace + ‖d‖ ^ 2)) * mgf R π₀ (-s)
        = ∏ k : ι, (Real.exp (s * (ν k + ν k * b k ^ 2)) *
            mgf (fun u : ℝ ↦ ν k * (u - b k) ^ 2) (gaussianReal 0 1) (-s)) := by
          rw [hsum_eq, Real.exp_sum, hmgf_prod, Finset.prod_mul_distrib]
      _ ≤ ∏ k : ι, Real.exp (2 * s ^ 2 * ν k ^ 2 + 2 * s ^ 2 * ν k ^ 2 * b k ^ 2) :=
          Finset.prod_le_prod₀
            (fun k _ ↦ mul_nonneg (Real.exp_pos _).le ProbabilityTheory.mgf_nonneg)
            (fun k _ ↦ hcoord_bound k)
      _ = Real.exp (2 * s ^ 2 * V) := by rw [← Real.exp_sum, hsum_V]
  have hopt : -s * (‖d‖ ^ 2 - δ) + 2 * s ^ 2 * V = -(‖d‖ ^ 2 - δ) ^ 2 / (8 * V) := by
    dsimp only [s]; field_simp [hV_pos.ne']; ring
  rw [hmeas_eq]
  have h1 : Real.exp (- -s * (Cov.trace + δ)) * mgf R π₀ (-s) = Real.exp (-s * (‖d‖ ^ 2 - δ)) *
      (Real.exp (s * (Cov.trace + ‖d‖ ^ 2)) * mgf R π₀ (-s)) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 1; ring_nf
  calc π₀.real { w : ι → ℝ | R w ≤ Cov.trace + δ }
      ≤ Real.exp (- -s * (Cov.trace + δ)) * mgf R π₀ (-s) := hchernoff
    _ = Real.exp (-s * (‖d‖ ^ 2 - δ)) *
          (Real.exp (s * (Cov.trace + ‖d‖ ^ 2)) * mgf R π₀ (-s)) := h1
    _ ≤ Real.exp (-s * (‖d‖ ^ 2 - δ)) * Real.exp (2 * s ^ 2 * V) :=
        mul_le_mul_of_nonneg_left hmgf_bound (Real.exp_pos _).le
    _ = Real.exp (-(‖d‖ ^ 2 - δ) ^ 2 / (8 * V)) := by rw [← Real.exp_add, hopt]

/-- **Spectral-norm noncentral left-tail Chernoff bound**: for positive-definite `Cov`, shift
vector `d`, and `δ < ‖d‖ ^ 2` (in particular for `0 ≤ δ < ‖d‖ ^ 2`),
$$\Pr_{Z \sim \mathcal{N}(0, \mathrm{Cov})}\bigl[\|Z - d\|^2 \le \mathrm{tr}(\mathrm{Cov}) +
\delta\bigr]
  \le \exp\!\left(-\frac{(\|d\|^2 - \delta)^2}{8\bigl(|\iota|\,\lambda_{\max}(\mathrm{Cov})^2 +
    \lambda_{\max}(\mathrm{Cov})\,\|d\|^2\bigr)}\right).$$ -/
theorem gaussianShiftedNormSq_leftTail_le {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    (d : EuclideanSpace ℝ ι) {δ : ℝ} (hδ : δ < ‖d‖ ^ 2) :
    (multivariateGaussian 0 Cov).real
        { z : EuclideanSpace ℝ ι | ‖z - d‖ ^ 2 ≤ Cov.trace + δ } ≤
      Real.exp (-(‖d‖ ^ 2 - δ) ^ 2 /
        (8 * ((Fintype.card ι : ℝ) * hCov.isHermitian.maxEigenvalue ^ 2 +
          hCov.isHermitian.maxEigenvalue * ‖d‖ ^ 2))) := by
  set ν_M : ℝ := hCov.isHermitian.maxEigenvalue
  have htr_sq : (Cov ^ 2).trace = ∑ k : ι, hCov.isHermitian.eigenvalues k ^ 2 := by
    simpa [RCLike.ofReal_real_eq_id] using hCov.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2
  have htr_sq_pos : 0 < (Cov ^ 2).trace := by
    rw [htr_sq]; exact Finset.sum_pos
      (fun k _ ↦ sq_pos_of_pos (hCov.eigenvalues_pos k)) Finset.univ_nonempty
  have htr_sq_le : (Cov ^ 2).trace ≤ (Fintype.card ι : ℝ) * ν_M ^ 2 := by
    rw [htr_sq]
    calc ∑ k : ι, hCov.isHermitian.eigenvalues k ^ 2
        ≤ ∑ _k : ι, ν_M ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          have h1 := (hCov.eigenvalues_pos k).le
          have h2 := hCov.isHermitian.eigenvalues_le_maxEigenvalue k; gcongr
      _ = (Fintype.card ι : ℝ) * ν_M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinner_nonneg : 0 ≤ ⟪d, Cov.toEuclideanLin d⟫ := by
    have hlow := hCov.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner d
    simp only [RCLike.re_to_real] at hlow
    exact le_trans (mul_nonneg hCov.minEigenvalue_pos.le (sq_nonneg _)) hlow
  have hinner_le : ⟪d, Cov.toEuclideanLin d⟫ ≤ ν_M * ‖d‖ ^ 2 := by
    simpa [RCLike.re_to_real] using hCov.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq d
  refine (gaussianShiftedNormSq_leftTail_le_trace_inner hCov d hδ).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

end LeftTailBounds

/-! ### 4. Non-Degenerate Finite-Dimensional Witness -/

section Witness

/-- Non-degenerate `Fin 2` witness jointly exhibiting an anisotropic non-diagonal
positive-definite covariance matrix, a nonzero shift vector, and the exact numerical right-tail
and shifted left-tail Chernoff bounds. -/
theorem gaussianNormTail_witness_fin_two :
    let Cov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    ∃ hCov : Cov.PosDef,
      Cov 0 1 ≠ 0 ∧ d ≠ 0 ∧
      hCov.isHermitian.minEigenvalue = 1 ∧ hCov.isHermitian.maxEigenvalue = 3 ∧
      Cov.trace = 4 ∧ (Cov ^ 2).trace = 10 ∧ ‖d‖ ^ 2 = 4 ∧
      (multivariateGaussian 0 Cov).real { z | 16 < ‖z‖ ^ 2 } ≤ Real.exp (-1 / 2) ∧
      (multivariateGaussian 0 Cov).real { z | 52 < ‖z‖ ^ 2 } ≤ Real.exp (-4) ∧
      (multivariateGaussian 0 Cov).real { z | ‖z - d‖ ^ 2 ≤ 5 } ≤ Real.exp (-1 / 16) ∧
      (multivariateGaussian 0 Cov).real { z | ‖z - d‖ ^ 2 ≤ 5 } ≤ Real.exp (-3 / 80) := by
  dsimp only
  set Cov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hsymm : Cov.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Cov]
  have htr : Cov.trace = 4 := by simp [Cov, Matrix.trace_fin_two]; norm_num
  have hdet : Cov.det = 3 := by simp [Cov, Matrix.det_fin_two]; norm_num
  have hsq_tr : (Cov ^ 2).trace = 10 := by simp [Cov, sq, Matrix.trace_fin_two]; norm_num
  have hCov : Cov.PosDef := (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hdisc : Cov.trace ^ 2 - 4 * Cov.det = 2 ^ 2 := by rw [htr, hdet]; norm_num
  have hmin : hCov.isHermitian.minEigenvalue = 1 := by
    change (Matrix.isHermitian_iff_isSymm.mpr hsymm).minEigenvalue = 1
    rw [Matrix.minEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq zero_le_two,
      htr]; norm_num
  have hmax : hCov.isHermitian.maxEigenvalue = 3 := by
    change (Matrix.isHermitian_iff_isSymm.mpr hsymm).maxEigenvalue = 3
    rw [Matrix.maxEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq zero_le_two,
      htr]; norm_num
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [d] at h0'
  have hd_sq : ‖d‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [d, Fin.sum_univ_two]; norm_num
  have hinner : ⟪d, Cov.toEuclideanLin d⟫ = 8 := by
    rw [PiLp.inner_apply]
    simp [Cov, d, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two]; norm_num
  have hright1 := gaussianNormSq_rightTail_le_of_le_one hCov
    (t := 1 / 4) (by norm_num) (by norm_num)
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [htr, hmax, Fintype.card_fin, hsqrt4] at hright1; norm_num at hright1
  have hright2 := gaussianNormSq_rightTail_le_of_one_le hCov (t := 2) (by norm_num)
  rw [htr, hmax, Fintype.card_fin] at hright2; norm_num at hright2
  have hleft_exact := gaussianShiftedNormSq_leftTail_le_trace_inner hCov d (δ := 1)
    (by rw [hd_sq]; norm_num)
  rw [htr, hsq_tr, hd_sq, hinner] at hleft_exact; norm_num at hleft_exact
  have hleft_eig := gaussianShiftedNormSq_leftTail_le hCov d (δ := 1) (by rw [hd_sq]; norm_num)
  rw [htr, hmax, Fintype.card_fin, hd_sq] at hleft_eig; norm_num at hleft_eig
  refine ⟨hCov, by simp [Cov], hd_ne, hmin, hmax, htr, hsq_tr, hd_sq,
    by simpa [neg_div] using hright1, hright2,
    by simpa [neg_div] using hleft_exact, by simpa [neg_div] using hleft_eig⟩

end Witness

end ProbabilityTheory
