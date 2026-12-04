module

public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Sample Mean and Centered Wishart Scatter of Multivariate Gaussian Samples

For a sample `X : Fin n → EuclideanSpace ℝ (Fin p)` of `n` vectors in `ℝ^p`, this module defines
the empirical sample mean `gaussianSampleMean X`, the centered Wishart sample scatter matrix
`gaussianSampleScatter X` (valued in `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`), and the
maximum-likelihood sample covariance `gaussianSampleCovMLE X = n⁻¹ • gaussianSampleScatter X`.

When `n ≥ 1` and `X₀, …, X_{n-1}` are independent with common law `multivariateGaussian m S` for a
positive-semidefinite covariance matrix `S` (allowing singular `S` and arbitrary dimension `p`),
Muirhead's Theorem 3.1.2 (Cochran's theorem for multivariate Gaussian samples) states that the
sample mean and centered sample scatter matrix are stochastically independent, with marginal laws
`multivariateGaussian m (n⁻¹ • S)` and `wishartGramMeasure (n - 1) S`. When `S` is positive
definite and `p + 1 ≤ n`, the scatter law coincides with `nonsingularWishartMeasure (n - 1) S`,
`gaussianSampleCovMLE` has law `nonsingularWishartMeasure (n - 1) (n⁻¹ • S)`, and both matrices are
positive definite almost everywhere.

## Main declarations

* `ProbabilityTheory.gaussianSampleMean`, `ProbabilityTheory.gaussianSampleScatter`,
  `ProbabilityTheory.gaussianSampleCovMLE`: empirical sample mean, centered Wishart scatter matrix,
  and maximum-likelihood sample covariance on `Fin n → EuclideanSpace ℝ (Fin p)`, with algebraic,
  centering, translation-invariance, continuity, measurability, and Huygens polarization identities
  (`coe_wishartGram_eq_gaussianSampleScatter_add`, `coe_gaussianSampleScatter_eq_sub`,
  `inv_smul_coe_wishartGram_eq_gaussianSampleCovMLE_add`).
* `ProbabilityTheory.hasLaw_gaussianSampleMean_prod_gaussianSampleScatter`,
  `ProbabilityTheory.hasLaw_gaussianSampleMean`,
  `ProbabilityTheory.hasLaw_gaussianSampleScatter`,
  `ProbabilityTheory.indepFun_gaussianSampleMean_gaussianSampleScatter`,
  `ProbabilityTheory.indepFun_gaussianSampleMean_gaussianSampleCovMLE`:
  joint product law, marginal Gaussian and Wishart-Gram laws, and independence of the sample mean
  and centered scatter / MLE covariance for i.i.d. `multivariateGaussian m S` samples (`1 ≤ n`,
  `S.PosSemidef`).
* `ProbabilityTheory.hasLaw_gaussianSampleScatter_nonsingularWishartMeasure`,
  `ProbabilityTheory.hasLaw_gaussianSampleCovMLE_nonsingularWishartMeasure`,
  `ProbabilityTheory.hasLaw_gaussianSampleMean_prod_gaussianSampleCovMLE_nonsingular`,
  `ProbabilityTheory.ae_posDef_gaussianSampleScatter`,
  `ProbabilityTheory.ae_posDef_gaussianSampleCovMLE`:
  nonsingular Wishart identifications and almost-sure positive definiteness when `S.PosDef` and
  `p + 1 ≤ n`.
* `ProbabilityTheory.gaussianSampleScatter_fin_four_witness`,
  `ProbabilityTheory.gaussianSampleScatter_fin_one_sharpness`:
  concrete non-vacuity witness on `n = 4, p = 2, S = 1` and singular boundary sharpness at
  `n = 1, p = 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Empirical Sample Mean, Centered Scatter, and Huygens Polarization -/

section SampleStatistics

/-- Empirical sample mean `(n : ℝ)⁻¹ • ∑ r, X r` of `n` vectors in `EuclideanSpace ℝ (Fin p)`.
At `n = 0`, division-by-zero totalization gives `0`. -/
def gaussianSampleMean {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ r, X r

/-- Definitional unfolding of `gaussianSampleMean`. -/
theorem gaussianSampleMean_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean X = (n : ℝ)⁻¹ • ∑ r, X r :=
  rfl

/-- On an empty sample (`n = 0`), `gaussianSampleMean` evaluates to `0`. -/
@[simp]
theorem gaussianSampleMean_zero_sample {p : ℕ} (X : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean X = 0 := by
  simp [gaussianSampleMean]

/-- Linearity of `gaussianSampleMean` with respect to samplewise vector addition. -/
theorem gaussianSampleMean_add {n p : ℕ} (X Y : Fin n → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean (fun r ↦ X r + Y r) = gaussianSampleMean X + gaussianSampleMean Y := by
  rw [gaussianSampleMean, gaussianSampleMean, gaussianSampleMean, Finset.sum_add_distrib, smul_add]

/-- Homogeneity of `gaussianSampleMean` with respect to scalar multiplication. -/
theorem gaussianSampleMean_smul {n p : ℕ} (c : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean (fun r ↦ c • X r) = c • gaussianSampleMean X := by
  rw [gaussianSampleMean, gaussianSampleMean, ← Finset.smul_sum, smul_comm]

/-- On a nonempty constant sample (`1 ≤ n`), `gaussianSampleMean` equals the constant vector. -/
@[simp]
theorem gaussianSampleMean_const {n p : ℕ} (hn : 1 ≤ n) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean (fun _ : Fin n ↦ m) = m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [gaussianSampleMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0, one_smul]

/-- Translation equivariance of `gaussianSampleMean` under adding a constant vector (`1 ≤ n`). -/
theorem gaussianSampleMean_add_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean (fun r ↦ X r + m) = gaussianSampleMean X + m := by
  rw [gaussianSampleMean_add, gaussianSampleMean_const hn]

/-- Translation equivariance of `gaussianSampleMean` under subtracting a constant vector
(`1 ≤ n`). -/
theorem gaussianSampleMean_sub_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleMean (fun r ↦ X r - m) = gaussianSampleMean X - m := by
  simpa only [sub_eq_add_neg] using gaussianSampleMean_add_const hn X (-m)

/-- Continuity of `gaussianSampleMean` in the sample tuple. -/
theorem continuous_gaussianSampleMean {n p : ℕ} :
    Continuous (gaussianSampleMean (n := n) (p := p)) := by
  unfold gaussianSampleMean
  fun_prop

/-- Borel measurability of `gaussianSampleMean`. -/
@[fun_prop]
theorem measurable_gaussianSampleMean {n p : ℕ} :
    Measurable (gaussianSampleMean (n := n) (p := p)) :=
  continuous_gaussianSampleMean.measurable

/-- Centering identity: deviations from `gaussianSampleMean X` sum to zero when `1 ≤ n`. -/
theorem sum_sub_gaussianSampleMean {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ r, (X r - gaussianSampleMean X) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, gaussianSampleMean, smul_smul, mul_inv_cancel₀ hn0, one_smul,
    sub_self]

/-- Centered Wishart sample scatter matrix `∑ r, (X r - X̄) (X r - X̄)ᵀ`, bundled in the
symmetric-matrix submodule `selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`. -/
def gaussianSampleScatter {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  TauCeti.Probability.wishartGram (fun r ↦ X r - gaussianSampleMean X)

/-- Definitional unfolding of `gaussianSampleScatter`. -/
theorem gaussianSampleScatter_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleScatter X =
      TauCeti.Probability.wishartGram (fun r ↦ X r - gaussianSampleMean X) :=
  rfl

/-- Matrix coercion of `gaussianSampleScatter` as the sum of centered rank-one outer products. -/
theorem coe_gaussianSampleScatter {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gaussianSampleScatter X : Matrix (Fin p) (Fin p) ℝ) =
      ∑ r, Matrix.vecMulVec (X r - gaussianSampleMean X).ofLp
        (X r - gaussianSampleMean X).ofLp :=
  TauCeti.Probability.coe_wishartGram _

/-- Every centered sample scatter matrix is positive semidefinite. -/
theorem posSemidef_coe_gaussianSampleScatter {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gaussianSampleScatter X : Matrix (Fin p) (Fin p) ℝ).PosSemidef :=
  TauCeti.Probability.posSemidef_coe_wishartGram _

/-- Continuity of `gaussianSampleScatter` in the sample tuple. -/
theorem continuous_gaussianSampleScatter {n p : ℕ} :
    Continuous (gaussianSampleScatter (n := n) (p := p)) :=
  TauCeti.Probability.continuous_wishartGram.comp
    (continuous_pi fun r ↦ (continuous_apply r).sub continuous_gaussianSampleMean)

/-- Borel measurability of `gaussianSampleScatter`. -/
@[fun_prop]
theorem measurable_gaussianSampleScatter {n p : ℕ} :
    Measurable (gaussianSampleScatter (n := n) (p := p)) :=
  continuous_gaussianSampleScatter.measurable

/-- On an empty sample (`n = 0`), `gaussianSampleScatter` vanishes. -/
@[simp]
theorem gaussianSampleScatter_zero {p : ℕ} (X : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleScatter X = 0 :=
  Subtype.ext (by simp [coe_gaussianSampleScatter])

/-- On a single-observation sample (`n = 1`), `gaussianSampleScatter` vanishes identically. -/
@[simp]
theorem gaussianSampleScatter_one {p : ℕ} (X : Fin 1 → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleScatter X = 0 := by
  refine Subtype.ext ?_
  have hmean : gaussianSampleMean X = X 0 := by simp [gaussianSampleMean]
  simp [coe_gaussianSampleScatter, hmean]

/-- Translation invariance of `gaussianSampleScatter` under adding a constant vector (`1 ≤ n`). -/
theorem gaussianSampleScatter_add_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleScatter (fun r ↦ X r + m) = gaussianSampleScatter X := by
  simp only [gaussianSampleScatter, gaussianSampleMean_add_const hn, add_sub_add_right_eq_sub]

/-- Translation invariance of `gaussianSampleScatter` under subtracting a constant vector
(`1 ≤ n`). -/
theorem gaussianSampleScatter_sub_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleScatter (fun r ↦ X r - m) = gaussianSampleScatter X := by
  simpa only [sub_eq_add_neg] using gaussianSampleScatter_add_const hn X (-m)

/-- **Huygens polarization identity** for the uncentered Gram matrix (`1 ≤ n`):
`∑ r, X r (X r)ᵀ = gaussianSampleScatter X + n • X̄ X̄ᵀ`. -/
theorem coe_wishartGram_eq_gaussianSampleScatter_add {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (TauCeti.Probability.wishartGram X : Matrix (Fin p) (Fin p) ℝ) =
      (gaussianSampleScatter X : Matrix (Fin p) (Fin p) ℝ) +
        (n : ℝ) • Matrix.vecMulVec (gaussianSampleMean X).ofLp (gaussianSampleMean X).ofLp := by
  set μ := gaussianSampleMean X
  have hsum_coord (k : Fin p) : ∑ r : Fin n, (X r k - μ k) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v k) (sum_sub_gaussianSampleMean hn X)
    simpa [μ] using h0
  ext i j
  rw [TauCeti.Probability.coe_wishartGram, coe_gaussianSampleScatter]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply, smul_eq_mul]
  have hsplit (r : Fin n) :
      X r i * X r j =
        (X r i - μ i) * (X r j - μ j) + (X r i - μ i) * μ j +
          μ i * (X r j - μ j) + μ i * μ j := by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum_coord i, hsum_coord j, zero_mul, mul_zero,
    add_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Rearranged Huygens identity expressing `gaussianSampleScatter X` as the uncentered outer-product
sum minus `n • X̄ X̄ᵀ` (`1 ≤ n`). -/
theorem coe_gaussianSampleScatter_eq_sub {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gaussianSampleScatter X : Matrix (Fin p) (Fin p) ℝ) =
      (∑ r, Matrix.vecMulVec (X r).ofLp (X r).ofLp) -
        (n : ℝ) • Matrix.vecMulVec (gaussianSampleMean X).ofLp (gaussianSampleMean X).ofLp := by
  rw [← TauCeti.Probability.coe_wishartGram, coe_wishartGram_eq_gaussianSampleScatter_add hn X,
    add_sub_cancel_right]

/-- Maximum-likelihood sample covariance matrix `(n : ℝ)⁻¹ • gaussianSampleScatter X` in the
symmetric-matrix submodule. -/
def gaussianSampleCovMLE {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  (n : ℝ)⁻¹ • gaussianSampleScatter X

/-- Definitional unfolding of `gaussianSampleCovMLE`. -/
theorem gaussianSampleCovMLE_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleCovMLE X = (n : ℝ)⁻¹ • gaussianSampleScatter X :=
  rfl

/-- Matrix coercion of `gaussianSampleCovMLE`. -/
theorem coe_gaussianSampleCovMLE {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gaussianSampleCovMLE X : Matrix (Fin p) (Fin p) ℝ) =
      (n : ℝ)⁻¹ • (gaussianSampleScatter X : Matrix (Fin p) (Fin p) ℝ) :=
  rfl

/-- Every maximum-likelihood sample covariance matrix is positive semidefinite. -/
theorem posSemidef_coe_gaussianSampleCovMLE {n p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (gaussianSampleCovMLE X : Matrix (Fin p) (Fin p) ℝ).PosSemidef :=
  (posSemidef_coe_gaussianSampleScatter X).smul (by positivity)

/-- On an empty sample (`n = 0`), `gaussianSampleCovMLE` vanishes. -/
@[simp]
theorem gaussianSampleCovMLE_zero {p : ℕ} (X : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleCovMLE X = 0 := by
  simp [gaussianSampleCovMLE]

/-- On a single-observation sample (`n = 1`), `gaussianSampleCovMLE` vanishes identically. -/
@[simp]
theorem gaussianSampleCovMLE_one {p : ℕ} (X : Fin 1 → EuclideanSpace ℝ (Fin p)) :
    gaussianSampleCovMLE X = 0 := by
  simp [gaussianSampleCovMLE]

/-- Continuity of `gaussianSampleCovMLE` in the sample tuple. -/
theorem continuous_gaussianSampleCovMLE {n p : ℕ} :
    Continuous (gaussianSampleCovMLE (n := n) (p := p)) :=
  continuous_gaussianSampleScatter.const_smul ((n : ℝ)⁻¹)

/-- Borel measurability of `gaussianSampleCovMLE`. -/
@[fun_prop]
theorem measurable_gaussianSampleCovMLE {n p : ℕ} :
    Measurable (gaussianSampleCovMLE (n := n) (p := p)) :=
  continuous_gaussianSampleCovMLE.measurable

/-- Translation invariance of `gaussianSampleCovMLE` under adding a constant vector (`1 ≤ n`). -/
theorem gaussianSampleCovMLE_add_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleCovMLE (fun r ↦ X r + m) = gaussianSampleCovMLE X := by
  simp only [gaussianSampleCovMLE, gaussianSampleScatter_add_const hn]

/-- Translation invariance of `gaussianSampleCovMLE` under subtracting a constant vector
(`1 ≤ n`). -/
theorem gaussianSampleCovMLE_sub_const {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    gaussianSampleCovMLE (fun r ↦ X r - m) = gaussianSampleCovMLE X := by
  simp only [gaussianSampleCovMLE, gaussianSampleScatter_sub_const hn]

/-- Normalized Huygens identity decomposing `(n : ℝ)⁻¹ • wishartGram X` into
`gaussianSampleCovMLE X + X̄ X̄ᵀ` (`1 ≤ n`). -/
theorem inv_smul_coe_wishartGram_eq_gaussianSampleCovMLE_add {n p : ℕ} (hn : 1 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ • (TauCeti.Probability.wishartGram X : Matrix (Fin p) (Fin p) ℝ) =
      (gaussianSampleCovMLE X : Matrix (Fin p) (Fin p) ℝ) +
        Matrix.vecMulVec (gaussianSampleMean X).ofLp (gaussianSampleMean X).ofLp := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [coe_wishartGram_eq_gaussianSampleScatter_add hn X, smul_add, ← coe_gaussianSampleCovMLE,
    smul_smul, inv_mul_cancel₀ hn0, one_smul]

end SampleStatistics

/-! ### Orthogonal Sample Rotation and Muirhead Theorem 3.1.2 -/

section MuirheadHelpers

private def constUnitVec (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun _ : Fin (k + 1) ↦ (Real.sqrt (k + 1 : ℝ))⁻¹

private theorem norm_constUnitVec (k : ℕ) : ‖constUnitVec k‖ = 1 := by
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hsq : ‖constUnitVec k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [constUnitVec, inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']
  nlinarith [norm_nonneg (constUnitVec k)]

private theorem finrank_orthogonal_span_constUnitVec (k : ℕ) :
    Module.finrank ℝ (ℝ ∙ constUnitVec k)ᗮ = k := by
  have hv : constUnitVec k ≠ 0 := by
    intro h0
    have := norm_constUnitVec k
    simp [h0] at this
  have hadd := (ℝ ∙ constUnitVec k).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hadd
  omega

private def helmertRows (k : ℕ) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) :=
  let bW : OrthonormalBasis (Fin k) ℝ (ℝ ∙ constUnitVec k)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ constUnitVec k)ᗮ).reindex
      (Fintype.equivOfCardEq (by simp [finrank_orthogonal_span_constUnitVec k]))
  Fin.cons (constUnitVec k) (fun i : Fin k ↦ (bW i : EuclideanSpace ℝ (Fin (k + 1))))

private theorem orthonormal_helmertRows (k : ℕ) : Orthonormal ℝ (helmertRows k) := by
  dsimp only [helmertRows]
  set bW : OrthonormalBasis (Fin k) ℝ (ℝ ∙ constUnitVec k)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ constUnitVec k)ᗮ).reindex
      (Fintype.equivOfCardEq (by simp [finrank_orthogonal_span_constUnitVec k]))
  refine ⟨fun r ↦ ?_, fun {r s} hrs ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
    · simpa using norm_constUnitVec k
    · simp [Submodule.norm_coe, bW.orthonormal.1 i]
  · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
    · exact absurd rfl hrs
    · simpa using Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self (constUnitVec k)) (bW j).2
    · simpa using Submodule.inner_left_of_mem_orthogonal
        (Submodule.mem_span_singleton_self (constUnitVec k)) (bW i).2
    · have hij : i ≠ j := fun h ↦ hrs (congrArg Fin.succ h)
      simpa [Submodule.coe_inner] using bW.orthonormal.2 hij

private def helmertOrthogonalMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r s ↦ helmertRows k r s

private theorem helmertOrthogonalMatrix_zero_apply (k : ℕ) (s : Fin (k + 1)) :
    helmertOrthogonalMatrix k 0 s = (Real.sqrt (k + 1 : ℝ))⁻¹ :=
  rfl

private theorem helmertOrthogonalMatrix_mul_transpose (k : ℕ) :
    helmertOrthogonalMatrix k * (helmertOrthogonalMatrix k)ᵀ = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ t : Fin (k + 1), helmertOrthogonalMatrix k r t *
      (helmertOrthogonalMatrix k)ᵀ t s) = ⟪helmertRows k r, helmertRows k s⟫ := by
    simp [helmertOrthogonalMatrix, PiLp.inner_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.1 (orthonormal_helmertRows k)]

private theorem transpose_mul_helmertOrthogonalMatrix (k : ℕ) :
    (helmertOrthogonalMatrix k)ᵀ * helmertOrthogonalMatrix k = 1 := by
  have hdet : IsUnit (helmertOrthogonalMatrix k).det := by
    refine isUnit_iff_ne_zero.2 fun hd ↦ ?_
    have h1 := congrArg Matrix.det (helmertOrthogonalMatrix_mul_transpose k)
    simp [Matrix.det_mul, hd] at h1
  rw [← Matrix.inv_eq_right_inv (helmertOrthogonalMatrix_mul_transpose k),
    Matrix.nonsing_inv_mul _ hdet]

/-- Left multiplication of sample rows by a column-orthonormal matrix preserves `wishartGram`. -/
private theorem wishartGram_rowTransform {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQtQ : Qᵀ * Q = 1) (Z : Fin n → EuclideanSpace ℝ (Fin p)) :
    TauCeti.Probability.wishartGram (fun r ↦ ∑ s, Q r s • Z s) =
      TauCeti.Probability.wishartGram Z := by
  refine Subtype.ext ?_
  ext i j
  rw [TauCeti.Probability.coe_wishartGram, TauCeti.Probability.coe_wishartGram]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hcoord (r : Fin n) (c : Fin p) :
      (∑ s : Fin n, Q r s • Z s) c = ∑ s : Fin n, Q r s * Z s c := by simp
  simp_rw [hcoord, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  have hterm : (∑ t : Fin n, ∑ r : Fin n, Q r s * Z s i * (Q r t * Z t j)) =
      ∑ t : Fin n, (Qᵀ * Q) s t * (Z s i * Z t j) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hterm, hQtQ]
  simp [Matrix.one_apply]

private def helmertTransform (k : ℕ) {p : ℕ}
    (Z : Fin (k + 1) → EuclideanSpace ℝ (Fin p)) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin p) :=
  fun r ↦ ∑ s, helmertOrthogonalMatrix k r s • Z s

private theorem helmert_mean_and_scatter {k p : ℕ}
    (Z : Fin (k + 1) → EuclideanSpace ℝ (Fin p)) :
    (Real.sqrt (k + 1 : ℝ))⁻¹ • helmertTransform k Z 0 = gaussianSampleMean Z ∧
      TauCeti.Probability.wishartGram (fun i : Fin k ↦ helmertTransform k Z i.succ) =
        gaussianSampleScatter Z := by
  set W := helmertTransform k Z
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hW0 : W 0 = (Real.sqrt (k + 1 : ℝ))⁻¹ • ∑ s, Z s := by
    simp only [W, helmertTransform, helmertOrthogonalMatrix_zero_apply, Finset.smul_sum]
  have hsq_inv : (Real.sqrt (k + 1 : ℝ))⁻¹ * (Real.sqrt (k + 1 : ℝ))⁻¹ =
      ((k + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hk.le]
    push_cast
    rfl
  have hmean : (Real.sqrt (k + 1 : ℝ))⁻¹ • W 0 = gaussianSampleMean Z := by
    rw [hW0, smul_smul, hsq_inv, gaussianSampleMean]
  refine ⟨hmean, Subtype.ext ?_⟩
  have hW0_eq : W 0 = Real.sqrt (k + 1 : ℝ) • gaussianSampleMean Z := by
    rw [← hmean, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hk), one_smul]
  have hgram := congrArg (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      Matrix (Fin p) (Fin p) ℝ)
    (wishartGram_rowTransform (transpose_mul_helmertOrthogonalMatrix k) Z)
  rw [TauCeti.Probability.coe_wishartGram, TauCeti.Probability.coe_wishartGram,
    Fin.sum_univ_succ] at hgram
  rw [TauCeti.Probability.coe_wishartGram,
    coe_gaussianSampleScatter_eq_sub (by omega : 1 ≤ k + 1) Z, ← hgram]
  have houter : Matrix.vecMulVec (W 0).ofLp (W 0).ofLp =
      ((k + 1 : ℕ) : ℝ) • Matrix.vecMulVec (gaussianSampleMean Z).ofLp
        (gaussianSampleMean Z).ofLp := by
    ext i j
    rw [hW0_eq]
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    calc (Real.sqrt (k + 1 : ℝ) * gaussianSampleMean Z i) *
          (Real.sqrt (k + 1 : ℝ) * gaussianSampleMean Z j)
        = (Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) *
            (gaussianSampleMean Z i * gaussianSampleMean Z j) := by ring
      _ = (k + 1 : ℝ) * (gaussianSampleMean Z i * gaussianSampleMean Z j) := by
            rw [Real.mul_self_sqrt hk.le]
  change (∑ x : Fin k, Matrix.vecMulVec (W x.succ).ofLp (W x.succ).ofLp) =
    Matrix.vecMulVec (W 0).ofLp (W 0).ofLp +
      (∑ i : Fin k, Matrix.vecMulVec (W i.succ).ofLp (W i.succ).ofLp) -
      ((k + 1 : ℕ) : ℝ) • Matrix.vecMulVec (gaussianSampleMean Z).ofLp
        (gaussianSampleMean Z).ofLp
  rw [houter, add_comm, add_sub_cancel_right]

private theorem hasLaw_pi_rowTransform_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hQ : Q * Qᵀ = 1)
    {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ s, HasLaw (Z s) (multivariateGaussian 0 S) P) (hindep : iIndepFun Z P) :
    HasLaw (fun ω r ↦ ∑ s, Q r s • Z s ω)
      (Measure.pi fun _ : Fin (k + 1) ↦ multivariateGaussian 0 S) P := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  set W : Fin (k + 1) → Ω → EuclideanSpace ℝ (Fin p) := fun r ω ↦ ∑ s, Q r s • Z s ω
  have hGZ : ∀ s, HasGaussianLaw (Z s) P := fun s ↦ (hZ s).hasGaussianLaw
  have hjointZ : HasGaussianLaw (fun ω s ↦ Z s ω) P := hindep.hasGaussianLaw hGZ
  let L : (Fin (k + 1) → EuclideanSpace ℝ (Fin p)) →L[ℝ]
      (Fin (k + 1) → EuclideanSpace ℝ (Fin p)) :=
    ContinuousLinearMap.pi fun r ↦ ∑ s : Fin (k + 1),
      Q r s • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin p)) s
  have hGW : HasGaussianLaw (fun ω r ↦ W r ω) P := by
    simpa [L, W, sum_apply, smul_apply] using hjointZ.map_fun L
  have hcov_pair (r r' : Fin (k + 1)) (x y : EuclideanSpace ℝ (Fin p)) :
      cov[fun ω ↦ ⟪x, W r ω⟫, fun ω ↦ ⟪y, W r' ω⟫; P] =
        (Q * Qᵀ) r r' * (x ⬝ᵥ S *ᵥ y) := by
    have hexpL (t : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin p)) :
        (fun ω ↦ ⟪u, W t ω⟫) = fun ω ↦ ∑ s : Fin (k + 1), Q t s * ⟪u, Z s ω⟫ := by
      funext ω
      simp [W, inner_sum, real_inner_smul_right]
    have hmem (t : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin p)) (s : Fin (k + 1)) :
        MemLp (fun ω ↦ Q t s * ⟪u, Z s ω⟫) 2 P :=
      ((hGZ s).map_fun (innerSL ℝ u)).memLp_two.const_mul (Q t s)
    rw [hexpL r x, hexpL r' y, covariance_fun_sum_fun_sum (hmem r x) (hmem r' y)]
    have hinner_cov (s : Fin (k + 1)) :
        cov[fun ω ↦ ⟪x, Z s ω⟫, fun ω ↦ ⟪y, Z s ω⟫; P] = x ⬝ᵥ S *ᵥ y := by
      rw [(hZ s).covariance_fun_comp (by fun_prop) (by fun_prop),
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS]
    have hdiag (s : Fin (k + 1)) :
        (∑ t : Fin (k + 1), cov[fun ω ↦ Q r s * ⟪x, Z s ω⟫, fun ω ↦ Q r' t * ⟪y, Z t ω⟫; P]) =
          Q r s * Q r' s * (x ⬝ᵥ S *ᵥ y) := by
      rw [Finset.sum_eq_single s]
      · rw [covariance_const_mul_left, covariance_const_mul_right, hinner_cov s]
        ring
      · intro t _ hts
        rw [covariance_const_mul_left, covariance_const_mul_right]
        have hind_st : (fun ω ↦ ⟪x, Z s ω⟫) ⟂ᵢ[P] (fun ω ↦ ⟪y, Z t ω⟫) :=
          (hindep.indepFun hts.symm).comp (by fun_prop) (by fun_prop)
        rw [hind_st.covariance_eq_zero ((hGZ s).map_fun (innerSL ℝ x)).memLp_two
          ((hGZ t).map_fun (innerSL ℝ y)).memLp_two]
        ring
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    simp_rw [hdiag]
    rw [← Finset.sum_mul, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  have hindepW : iIndepFun W P := by
    refine hGW.iIndepFun_of_covariance_inner fun r r' hne x y ↦ ?_
    rw [hcov_pair r r' x y, hQ, Matrix.one_apply_ne hne, zero_mul]
  have hlawW : ∀ r, HasLaw (W r) (multivariateGaussian 0 S) P := by
    intro r
    have hWr : HasGaussianLaw (W r) P := hGW.eval r
    refine ⟨hWr.aemeasurable, ?_⟩
    let _ : IsGaussian (P.map (W r)) := hWr.isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map hWr.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]
      rw [integral_id_multivariateGaussian]
      simp only [W]
      rw [integral_finsetSum _ fun s _ ↦ ((hGZ s).fun_smul (Q r s)).integrable]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [integral_smul, (hZ s).integral_eq, integral_id_multivariateGaussian, smul_zero]
    · ext x y
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (by fun_prop) (by fun_prop) hWr.aemeasurable,
        covarianceBilin_multivariateGaussian hS]
      change cov[fun ω ↦ ⟪x, W r ω⟫, fun ω ↦ ⟪y, W r ω⟫; P] = x ⬝ᵥ S *ᵥ y
      rw [hcov_pair r r x y, hQ, Matrix.one_apply_eq, one_mul]
  exact hindepW.hasLaw_pi hlawW

end MuirheadHelpers

section MuirheadIndependence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
  {m : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
  {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}

/-- **Muirhead Theorem 3.1.2 (Joint Law of Sample Mean and Sample Scatter).**
For `n ≥ 1` independent `multivariateGaussian m S` random vectors in `ℝ^p` with `S.PosSemidef`,
the pair `(gaussianSampleMean, gaussianSampleScatter)` has the product law
`(multivariateGaussian m (n⁻¹ • S)).prod (wishartGramMeasure (n - 1) S)`. -/
theorem hasLaw_gaussianSampleMean_prod_gaussianSampleScatter (hn : 1 ≤ n) (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ (gaussianSampleMean (X · ω), gaussianSampleScatter (X · ω)))
      ((multivariateGaussian m ((n : ℝ)⁻¹ • S)).prod
        (TauCeti.Probability.wishartGramMeasure (n - 1) S)) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set Z : Fin (k + 1) → Ω → EuclideanSpace ℝ (Fin p) := fun r ω ↦ X r ω - m
  have hZ : ∀ r, HasLaw (Z r) (multivariateGaussian 0 S) P := by
    intro r
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian m hS (-m) (1 : ℝ)
    simp only [one_pow, one_smul, neg_add_cancel] at hmap
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ↦ -m + z) = fun z ↦ z - m :=
      funext fun z ↦ by abel
    rw [hfun] at hmap
    exact (HasLaw.mk (by fun_prop) hmap).fun_comp (hX r)
  have hindepZ : iIndepFun Z P := hindep.comp (fun _ x ↦ x - m) fun _ ↦ by fun_prop
  have hrot : HasLaw (fun ω ↦ helmertTransform k (fun s ↦ Z s ω))
      (Measure.pi fun _ : Fin (k + 1) ↦ multivariateGaussian 0 S) P :=
    hasLaw_pi_rowTransform_multivariateGaussian hS
      (helmertOrthogonalMatrix_mul_transpose k) hZ hindepZ
  have hsplit := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S) 0).fun_comp_hasLaw
    hrot
  let f₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun w₀ ↦ m + (Real.sqrt (k + 1 : ℝ))⁻¹ • w₀
  let f₂ : (Fin k → EuclideanSpace ℝ (Fin p)) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    TauCeti.Probability.wishartGram
  have hf₁ : (multivariateGaussian 0 S).map f₁ =
      multivariateGaussian m (((k + 1 : ℕ) : ℝ)⁻¹ • S) := by
    have hk : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS m
      (Real.sqrt (k + 1 : ℝ))⁻¹
    simp only [smul_zero, add_zero, inv_pow, Real.sq_sqrt hk] at h
    simpa [f₁, Nat.cast_add, Nat.cast_one] using h
  have hprod_map :
      ((multivariateGaussian 0 S).prod
          (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 S)).map (Prod.map f₁ f₂) =
        (multivariateGaussian m (((k + 1 : ℕ) : ℝ)⁻¹ • S)).prod
          (TauCeti.Probability.wishartGramMeasure k S) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop : Measurable f₁)
      TauCeti.Probability.measurable_wishartGram, hf₁,
      TauCeti.Probability.wishartGramMeasure_eq_map_pi]
  have hpush := (HasLaw.mk (by fun_prop) hprod_map).fun_comp hsplit
  refine hpush.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hident := helmert_mean_and_scatter (fun r ↦ Z r ω)
  have hXeq : (fun r ↦ X r ω) = fun r ↦ Z r ω + m := funext fun r ↦ (sub_add_cancel _ _).symm
  refine Prod.ext ?_ ?_
  · change gaussianSampleMean (fun x ↦ X x ω) =
      m + (Real.sqrt (k + 1 : ℝ))⁻¹ • helmertTransform k (fun s ↦ Z s ω) 0
    rw [hident.1, hXeq, gaussianSampleMean_add_const (by omega), add_comm]
  · change gaussianSampleScatter (fun x ↦ X x ω) =
      TauCeti.Probability.wishartGram
        (fun j : Fin k ↦ helmertTransform k (fun s ↦ Z s ω) ((0 : Fin (k + 1)).succAbove j))
    have hsucc :
        (fun j : Fin k ↦ helmertTransform k (fun s ↦ Z s ω) ((0 : Fin (k + 1)).succAbove j)) =
          fun j : Fin k ↦ helmertTransform k (fun s ↦ Z s ω) j.succ := by
      funext j
      rw [Fin.succAbove_zero]
    rw [hsucc, hident.2, hXeq, gaussianSampleScatter_add_const (by omega)]

/-- Marginal law of `gaussianSampleMean`: for `n ≥ 1` i.i.d. `multivariateGaussian m S` samples with
`S.PosSemidef`, the sample mean has law `multivariateGaussian m (n⁻¹ • S)`. -/
theorem hasLaw_gaussianSampleMean (hn : 1 ≤ n) (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ gaussianSampleMean (X · ω)) (multivariateGaussian m ((n : ℝ)⁻¹ • S)) P :=
  MeasureTheory.measurePreserving_fst.fun_comp_hasLaw
    (hasLaw_gaussianSampleMean_prod_gaussianSampleScatter hn hS hX hindep)

/-- Marginal law of `gaussianSampleScatter`: for `n ≥ 1` i.i.d. `multivariateGaussian m S` samples
with `S.PosSemidef`, the centered scatter matrix has law `wishartGramMeasure (n - 1) S`. -/
theorem hasLaw_gaussianSampleScatter (hn : 1 ≤ n) (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ gaussianSampleScatter (X · ω))
      (TauCeti.Probability.wishartGramMeasure (n - 1) S) P :=
  MeasureTheory.measurePreserving_snd.fun_comp_hasLaw
    (hasLaw_gaussianSampleMean_prod_gaussianSampleScatter hn hS hX hindep)

/-- **Muirhead Theorem 3.1.2 (Independence of Sample Mean and Sample Scatter).**
For `n ≥ 1` independent `multivariateGaussian m S` random vectors with `S.PosSemidef`,
`gaussianSampleMean` and `gaussianSampleScatter` are stochastically independent. -/
theorem indepFun_gaussianSampleMean_gaussianSampleScatter (hn : 1 ≤ n) (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    IndepFun (fun ω ↦ gaussianSampleMean (X · ω)) (fun ω ↦ gaussianSampleScatter (X · ω)) P := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_gaussianSampleMean hn hS hX hindep)
    (hasLaw_gaussianSampleScatter hn hS hX hindep)).2
    (hasLaw_gaussianSampleMean_prod_gaussianSampleScatter hn hS hX hindep)

/-- Independence of `gaussianSampleMean` and the maximum-likelihood sample covariance
`gaussianSampleCovMLE` for `n ≥ 1` i.i.d. `multivariateGaussian m S` samples (`S.PosSemidef`). -/
theorem indepFun_gaussianSampleMean_gaussianSampleCovMLE (hn : 1 ≤ n) (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    IndepFun (fun ω ↦ gaussianSampleMean (X · ω)) (fun ω ↦ gaussianSampleCovMLE (X · ω)) P := by
  have hmeas : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ (n : ℝ)⁻¹ • A) := by fun_prop
  exact (indepFun_gaussianSampleMean_gaussianSampleScatter hn hS hX hindep).comp measurable_id hmeas

end MuirheadIndependence

/-! ### Nonsingular Wishart Identifications and Almost-Sure Positive Definiteness -/

section NonsingularCorollaries

private theorem inv_smul_eq_symmetricCongruenceLinearMap {n p : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (n : ℝ)⁻¹ • A =
      Matrix.symmetricCongruenceLinearMap ((Real.sqrt n)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) A := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq_inv : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn0]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, Matrix.coe_symmetricCongruenceLinearMap_apply]
  simp [Matrix.transpose_smul, smul_smul, hsq_inv]

private theorem map_inv_smul_nonsingularWishartMeasure {n p : ℕ} (hn : 1 ≤ n) (ν : ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    (TauCeti.Probability.nonsingularWishartMeasure ν S).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ (n : ℝ)⁻¹ • A) =
      TauCeti.Probability.nonsingularWishartMeasure ν ((n : ℝ)⁻¹ • S) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsq_inv : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
  let C : Matrix (Fin p) (Fin p) ℝ := (Real.sqrt n)⁻¹ • 1
  have hdet : C.det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero p (inv_ne_zero (Real.sqrt_ne_zero'.2 hn_pos))
  have hfun : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ (n : ℝ)⁻¹ • A) =
      ⇑(Matrix.symmetricCongruenceLinearMap C) :=
    funext inv_smul_eq_symmetricCongruenceLinearMap
  have hscale : C * S * Cᵀ = (n : ℝ)⁻¹ • S := by
    simp [C, Matrix.transpose_smul, smul_smul, hsq_inv]
  rw [hfun,
    TauCeti.Probability.map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
      ν S hdet, hscale]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
  {m : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
  {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}

/-- When `S.PosDef` and `p + 1 ≤ n`, `gaussianSampleScatter` has the nonsingular Wishart law
`nonsingularWishartMeasure (n - 1) S`. -/
theorem hasLaw_gaussianSampleScatter_nonsingularWishartMeasure (hpn : p + 1 ≤ n) (hS : S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ gaussianSampleScatter (X · ω))
      (TauCeti.Probability.nonsingularWishartMeasure ((n - 1 : ℕ) : ℝ) S) P := by
  rw [← TauCeti.Probability.wishartGramMeasure_eq_nonsingularWishartMeasure hS (by omega)]
  exact hasLaw_gaussianSampleScatter (by omega) hS.posSemidef hX hindep

/-- When `S.PosDef` and `p + 1 ≤ n`, the maximum-likelihood sample covariance
`gaussianSampleCovMLE` has law `nonsingularWishartMeasure (n - 1) (n⁻¹ • S)`. -/
theorem hasLaw_gaussianSampleCovMLE_nonsingularWishartMeasure (hpn : p + 1 ≤ n) (hS : S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ gaussianSampleCovMLE (X · ω))
      (TauCeti.Probability.nonsingularWishartMeasure ((n - 1 : ℕ) : ℝ) ((n : ℝ)⁻¹ • S)) P := by
  have hmeas : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ (n : ℝ)⁻¹ • A) := by fun_prop
  have hmap := map_inv_smul_nonsingularWishartMeasure (p := p) (by omega : 1 ≤ n)
    ((n - 1 : ℕ) : ℝ) S
  exact (HasLaw.mk hmeas.aemeasurable hmap).fun_comp
    (hasLaw_gaussianSampleScatter_nonsingularWishartMeasure hpn hS hX hindep)

/-- Joint product law of `(gaussianSampleMean, gaussianSampleCovMLE)` in the nonsingular regime
`S.PosDef` and `p + 1 ≤ n`. -/
theorem hasLaw_gaussianSampleMean_prod_gaussianSampleCovMLE_nonsingular (hpn : p + 1 ≤ n)
    (hS : S.PosDef) (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P)
    (hindep : iIndepFun X P) :
    HasLaw (fun ω ↦ (gaussianSampleMean (X · ω), gaussianSampleCovMLE (X · ω)))
      ((multivariateGaussian m ((n : ℝ)⁻¹ • S)).prod
        (TauCeti.Probability.nonsingularWishartMeasure ((n - 1 : ℕ) : ℝ) ((n : ℝ)⁻¹ • S))) P := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  exact (indepFun_gaussianSampleMean_gaussianSampleCovMLE (by omega) hS.posSemidef hX
    hindep).hasLaw_prod
    (hasLaw_gaussianSampleMean (by omega) hS.posSemidef hX hindep)
    (hasLaw_gaussianSampleCovMLE_nonsingularWishartMeasure hpn hS hX hindep)

/-- When `S.PosDef` and `p + 1 ≤ n`, `gaussianSampleScatter` is positive definite almost
everywhere. -/
theorem ae_posDef_gaussianSampleScatter (hpn : p + 1 ≤ n) (hS : S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, (gaussianSampleScatter (fun r ↦ X r ω) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  refine ((hasLaw_gaussianSampleScatter_nonsingularWishartMeasure hpn hS hX hindep).ae_iff
    (measurableSet_setOfPred.1 (TauCeti.measurableSet_posDefMatrix p))).2 ?_
  exact TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ S

/-- When `S.PosDef` and `p + 1 ≤ n`, the maximum-likelihood sample covariance `gaussianSampleCovMLE`
is positive definite almost everywhere. -/
theorem ae_posDef_gaussianSampleCovMLE (hpn : p + 1 ≤ n) (hS : S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian m S) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, (gaussianSampleCovMLE (fun r ↦ X r ω) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
  filter_upwards [ae_posDef_gaussianSampleScatter hpn hS hX hindep] with ω hω
  exact hω.smul hn_pos

end NonsingularCorollaries

/-! ### Non-Vacuity and Boundary Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness on `n = 4, p = 2, S = 1`: under the canonical 4-sample standard
Gaussian product measure on `Fin 4 → EuclideanSpace ℝ (Fin 2)`, `gaussianSampleMean` and
`gaussianSampleScatter` are independent and `gaussianSampleCovMLE` is almost surely positive
definite. -/
theorem gaussianSampleScatter_fin_four_witness :
    let P := Measure.pi fun _ : Fin 4 ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    IndepFun gaussianSampleMean gaussianSampleScatter P ∧
      ∀ᵐ X ∂P, (gaussianSampleCovMLE X : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  dsimp only
  have hX : ∀ r : Fin 4, HasLaw (fun X : Fin 4 → EuclideanSpace ℝ (Fin 2) ↦ X r)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Measure.pi fun _ : Fin 4 ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    fun r ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 4 ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      r).hasLaw
  have hindep : iIndepFun (fun (r : Fin 4) (X : Fin 4 → EuclideanSpace ℝ (Fin 2)) ↦ X r)
      (Measure.pi fun _ : Fin 4 ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  exact ⟨indepFun_gaussianSampleMean_gaussianSampleScatter (by decide) Matrix.PosSemidef.one hX
    hindep,
    ae_posDef_gaussianSampleCovMLE (by decide) Matrix.PosDef.one hX hindep⟩

/-- Sharpness of the sample-size threshold `p + 1 ≤ n` at `n = 1, p = 2`: for every single-vector
sample `X : Fin 1 → EuclideanSpace ℝ (Fin 2)`, `gaussianSampleScatter X = 0` and neither
`gaussianSampleScatter X` nor `gaussianSampleCovMLE X` is positive definite. -/
theorem gaussianSampleScatter_fin_one_sharpness (X : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    gaussianSampleScatter X = 0 ∧
      ¬ (gaussianSampleScatter X : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ¬ (gaussianSampleCovMLE X : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨gaussianSampleScatter_one X, ?_, ?_⟩
  · rw [gaussianSampleScatter_one, Submodule.coe_zero]
    intro h0
    have hpos := h0.det_pos
    simp at hpos
  · rw [gaussianSampleCovMLE_one, Submodule.coe_zero]
    intro h0
    have hpos := h0.det_pos
    simp at hpos

end Witnesses

end ProbabilityTheory
