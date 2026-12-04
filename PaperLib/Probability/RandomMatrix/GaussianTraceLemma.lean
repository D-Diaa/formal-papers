module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian Quadratic Form Moment Bound and Trace Lemma

Moment bounds and asymptotic concentration results (the complex Gaussian trace lemma) for centered
quadratic forms `xᴴ A x - M⁻¹ tr(A)` and independent bilinear cross forms `xᴴ A w` under the
isotropic proper complex Gaussian law
`μ_M = properComplexGaussianMeasure (0 : Fin M → ℂ) (((M : ℝ)⁻¹ : ℂ) • 1)`.

All results are proved under standard Lean axioms using Hermitian decomposition, spectral
diagonalization, unitary invariance of `μ_M`, coordinate independence, the AM-GM inequality,
and the first Borel-Cantelli lemma.

## Main results

* `ProbabilityTheory.opNorm_toEuclideanLin_le_iff`,
  `ProbabilityTheory.norm_inv_mul_trace_le_of_opNorm_le`,
  `ProbabilityTheory.sum_norm_sq_row_le_of_opNorm_le`: operator-norm equivalence, normalized trace
  bound `‖(M : ℂ)⁻¹ * A.trace‖ ≤ C`, and row-`ℓ²` bound `∑ j, ‖A i j‖ ^ 2 ≤ C ^ 2`.
* `ProbabilityTheory.traceLemma_even_moment_le`, `ProbabilityTheory.traceLemma_moment_bound`,
  `ProbabilityTheory.traceLemma_isBigO_moment`: even-integer `2k`, real `p > 0`, and asymptotic
  `O(M ^ (-p / 2))` moment bounds for `‖xᴴ A x - M⁻¹ tr(A)‖`.
* `ProbabilityTheory.traceLemma_sq_diff_tendsto_zero`: mean-square convergence
  `∫ ‖(xᴴ A_M x)^2 - (M⁻¹ tr A_M)^2‖^2 ∂μ_M → 0`.
* `ProbabilityTheory.traceLemma_tendsto_in_prob`, `ProbabilityTheory.traceLemma_ae_tendsto`:
  convergence in probability and almost surely on `Measure.infinitePi`.
* `ProbabilityTheory.traceLemma_cross_l2_eq`, `ProbabilityTheory.traceLemma_cross_l2_le`,
  `ProbabilityTheory.traceLemma_cross_tendsto_in_prob`: exact second moment, `C ^ 2 / M` bound,
  and convergence in probability for independent cross forms `xᴴ A w`.
* `ProbabilityTheory.exists_complexGaussianTraceLemma_witness`: concrete non-scalar,
  non-Hermitian witness sequence with `C = 1`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

private abbrev isoMeas (M : ℕ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure (0 : Fin M → ℂ)
    (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))

/-! ### Spectral-norm bounds and Hermitian decomposition -/

/-- Equivalence between the pointwise Euclidean operator-norm bound and the continuous linear map
operator-norm bound for `Matrix.toEuclideanLin A`. -/
theorem opNorm_toEuclideanLin_le_iff {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C) :
    (∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) ↔
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ C :=
  ⟨fun h ↦ ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ h v,
   fun h v ↦ (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap v).trans
     (mul_le_mul_of_nonneg_right h (norm_nonneg v))⟩

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_toEuclideanLin_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ‖A‖ ≤ C :=
  Matrix.l2_opNorm_toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A ▸
    ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
      simpa only [Matrix.toEuclideanCLM_apply] using hA v

open scoped Matrix.Norms.L2Operator in
private lemma toEuclideanLin_le_of_l2_opNorm_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hA : ‖A‖ ≤ C) (v : EuclideanSpace ℂ (Fin M)) : ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) A) v).trans
    (mul_le_mul_of_nonneg_right (by rwa [Matrix.l2_opNorm_toEuclideanCLM]) (norm_nonneg v))

/-- A Euclidean operator-norm bound `≤ C` implies the normalized trace bound
`‖(M : ℂ)⁻¹ * A.trace‖ ≤ C`. -/
theorem norm_inv_mul_trace_le_of_opNorm_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ‖((M : ℂ)⁻¹) * A.trace‖ ≤ C := by
  open Matrix.Norms.L2Operator in
  exact (Fintype.card_fin M ▸ Matrix.norm_normalized_trace_le_l2_opNorm A).trans
    (l2_opNorm_le_of_toEuclideanLin_le A hC hA)

/-- A Euclidean operator-norm bound `≤ C` implies the row-`ℓ²` bound
`∑ j, ‖A i j‖ ^ 2 ≤ C ^ 2` for every row index `i`. -/
theorem sum_norm_sq_row_le_of_opNorm_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖)
    (i : Fin M) :
    ∑ j : Fin M, ‖A i j‖ ^ 2 ≤ C ^ 2 := by
  open Matrix.Norms.L2Operator in
  have hAh : ‖Aᴴ‖ ≤ C :=
    Matrix.l2_opNorm_conjTranspose A ▸ l2_opNorm_le_of_toEuclideanLin_le A hC hA
  let e : EuclideanSpace ℂ (Fin M) := PiLp.single 2 i 1
  have hmul : ‖Matrix.toEuclideanLin Aᴴ e‖ ≤ C := by
    simpa [e, PiLp.norm_single] using toEuclideanLin_le_of_l2_opNorm_le Aᴴ hAh e
  have hsq : ‖Matrix.toEuclideanLin Aᴴ e‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have hsum : ‖Matrix.toEuclideanLin Aᴴ e‖ ^ 2 = ∑ j : Fin M, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Matrix.toEuclideanLin Aᴴ e) j = star (A i j) := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [e, PiLp.single_apply, Matrix.conjTranspose_apply]
    rw [hj, norm_star]
  linarith

private lemma hermitianPart_isHermitian {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    ((2⁻¹ : ℂ) • (A + Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]; simp

private lemma skewHermitianPart_isHermitian {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    ((-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, show star (-(2⁻¹ : ℂ) * Complex.I) =
      (2⁻¹ : ℂ) * Complex.I by simp]
  ext i j; simp [Matrix.sub_apply]; ring

private lemma eq_hermitianPart_add_I_smul_skew {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    A = ((2⁻¹ : ℂ) • (A + Aᴴ)) + Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)) := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
    calc Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [← mul_assoc, hI]; ring

private lemma hermitianPart_opNorm_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin ((2⁻¹ : ℂ) • (A + Aᴴ)) v‖ ≤ C * ‖v‖ := by
  open Matrix.Norms.L2Operator in
  refine toEuclideanLin_le_of_l2_opNorm_le _ ?_
  calc ‖(2⁻¹ : ℂ) • (A + Aᴴ)‖ = ‖(2⁻¹ : ℂ)‖ * ‖A + Aᴴ‖ := norm_smul _ _
    _ ≤ (2⁻¹ : ℝ) * (‖A‖ + ‖Aᴴ‖) := by
      rw [show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_add_le A Aᴴ) (by norm_num)
    _ = ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ C := l2_opNorm_le_of_toEuclideanLin_le A hC hA

private lemma skewHermitianPart_opNorm_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ∀ v : EuclideanSpace ℂ (Fin M),
      ‖Matrix.toEuclideanLin ((-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)) v‖ ≤ C * ‖v‖ := by
  open Matrix.Norms.L2Operator in
  refine toEuclideanLin_le_of_l2_opNorm_le _ ?_
  calc ‖(-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)‖ = ‖-(2⁻¹ : ℂ) * Complex.I‖ * ‖A - Aᴴ‖ := norm_smul _ _
    _ ≤ (2⁻¹ : ℝ) * (‖A‖ + ‖Aᴴ‖) := by
      rw [show ‖-(2⁻¹ : ℂ) * Complex.I‖ = (2⁻¹ : ℝ) by
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one]; norm_num]
      exact mul_le_mul_of_nonneg_left (norm_sub_le A Aᴴ) (by norm_num)
    _ = ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ C := l2_opNorm_le_of_toEuclideanLin_le A hC hA

private lemma abs_eigenvalues_le_of_opNorm_le {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.IsHermitian) {C : ℝ}
    (hHop : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin H v‖ ≤ C * ‖v‖) (j : Fin M) :
    |hH.eigenvalues j| ≤ C := by
  have hbound := hHop (hH.eigenvectorBasis j)
  rw [hH.toEuclideanLin_eigenvectorBasis j, norm_smul, hH.eigenvectorBasis.orthonormal.1 j,
    mul_one, mul_one] at hbound
  simpa using hbound

private lemma continuous_quadForm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Continuous (fun x : Fin M → ℂ ↦ star x ⬝ᵥ (A *ᵥ x)) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec]; fun_prop

private lemma quadForm_sub_trace_decomp_pow_le {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (k : ℕ)
    (x : Fin M → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k) ≤
      (2 : ℝ) ^ (2 * k) *
        (‖star x ⬝ᵥ (((2⁻¹ : ℂ) • (A + Aᴴ)) *ᵥ x) -
            ((M : ℂ)⁻¹) * ((2⁻¹ : ℂ) • (A + Aᴴ)).trace‖ ^ (2 * k) +
          ‖star x ⬝ᵥ (((-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)) *ᵥ x) -
            ((M : ℂ)⁻¹) * ((-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)).trace‖ ^ (2 * k)) := by
  set H₁ := (2⁻¹ : ℂ) • (A + Aᴴ); set H₂ := (-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)
  have hdecomp : star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace =
      (star x ⬝ᵥ (H₁ *ᵥ x) - ((M : ℂ)⁻¹) * H₁.trace) +
        Complex.I * (star x ⬝ᵥ (H₂ *ᵥ x) - ((M : ℂ)⁻¹) * H₂.trace) := by
    conv_lhs => rw [eq_hermitianPart_add_I_smul_skew A]
    simp only [H₁, H₂, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  have htri : ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ≤
      ‖star x ⬝ᵥ (H₁ *ᵥ x) - ((M : ℂ)⁻¹) * H₁.trace‖ +
        ‖star x ⬝ᵥ (H₂ *ᵥ x) - ((M : ℂ)⁻¹) * H₂.trace‖ := by
    rw [hdecomp]; exact (norm_add_le _ _).trans_eq (by rw [norm_mul, Complex.norm_I, one_mul])
  have hab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (2 * k) ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := fun a b ha hb ↦ by
    calc (a + b) ^ (2 * k) ≤ (2 * max a b) ^ (2 * k) :=
        pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) _
      _ = 2 ^ (2 * k) * (max a b) ^ (2 * k) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * k) * (a ^ (2 * k) + b ^ (2 * k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha (2 * k)]
        · rw [max_eq_left h]; linarith [pow_nonneg hb (2 * k)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri (2 * k)).trans
    (hab _ _ (norm_nonneg _) (norm_nonneg _))

/-! ### Isotropic proper complex Gaussian coordinates and unitary invariance -/

private lemma posSemidef_inv_smul_one (M : ℕ) :
    ((((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).PosSemidef := by
  have hsmul : (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      ((M : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by ext i j; simp [Complex.real_smul]
  rw [hsmul]; exact Matrix.PosSemidef.one.smul (by positivity)

private lemma map_conjTranspose_mulVec_isotropic (M : ℕ) (U : Matrix.unitaryGroup (Fin M) ℂ) :
    (isoMeas M).map (fun x ↦ (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ x) = isoMeas M := by
  have h := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) (posSemidef_inv_smul_one M)
    (U : Matrix (Fin M) (Fin M) ℂ)ᴴ 0
  have hUU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hcov : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *
      (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *
      ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ)ᴴ =
      (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  rw [hcov] at h; simpa only [Matrix.mulVec_zero, add_zero] using h

private lemma iIndepFun_eval_isotropic (M : ℕ) :
    iIndepFun (fun (j : Fin M) (x : Fin M → ℂ) ↦ x j) (isoMeas M) := by
  have hgauss : HasGaussianLaw (fun x : Fin M → ℂ ↦ x) (isoMeas M) :=
    ⟨aemeasurable_id, by
      simpa only [Measure.map_id'] using (isGaussian_properComplexGaussianMeasure (0 : Fin M → ℂ)
        (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))⟩
  refine hgauss.iIndepFun_of_covariance_inner fun i j hij a b ↦ ?_
  have hmem : ∀ k : Fin M, MemLp (fun z : Fin M → ℂ ↦ z k) 2 (isoMeas M) := fun k ↦
    memLp_apply_properComplexGaussianMeasure _ _ k 2 (by simp)
  have hmean_zero : ∀ k : Fin M, ∫ z : Fin M → ℂ, z k ∂(isoMeas M) = 0 := fun k ↦ by
    have hid := integral_id_properComplexGaussianMeasure (0 : Fin M → ℂ)
      (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    simpa only [hid, Pi.zero_apply] using
      (eval_integral (fun r : Fin M ↦ (hmem r).integrable one_le_two) k).symm
  have hint_in : ∀ (c : ℂ) (k : Fin M), ∫ z : Fin M → ℂ, ⟪c, z k⟫_ℝ ∂(isoMeas M) = 0 := fun c k ↦ by
    simpa [hmean_zero k] using (innerSL ℝ c).integral_comp_comm ((hmem k).integrable one_le_two)
  have hmem_in : ∀ (c : ℂ) (k : Fin M), MemLp (fun z : Fin M → ℂ ↦ ⟪c, z k⟫_ℝ) 2 (isoMeas M) :=
    fun c k ↦ (hmem k).continuousLinearMap_comp (innerSL ℝ c)
  rw [covariance_eq_sub (hmem_in a i) (hmem_in b j), hint_in a i, hint_in b j, mul_zero, sub_zero]
  have h1 : Integrable (fun z : Fin M → ℂ ↦ z i * z j) (isoMeas M) := by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_mul_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) _ i j
  have h2 : Integrable (fun z : Fin M → ℂ ↦ z i * star (z j)) (isoMeas M) := by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) _ i j
  have hi1 : ∫ z : Fin M → ℂ, z i * z j ∂(isoMeas M) = 0 := by
    simpa only [Pi.zero_apply, sub_zero] using
      integral_mul_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) (posSemidef_inv_smul_one M) i j
  have hi2 : ∫ z : Fin M → ℂ, z i * star (z j) ∂(isoMeas M) = 0 := by
    simpa only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
      using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
        (posSemidef_inv_smul_one M) i j
  have hcomb_eq : ∫ z : Fin M → ℂ,
      ((star a * star b) * (z i * z j) + (star a * b) * (z i * star (z j))) ∂(isoMeas M) = 0 := by
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      hi1, hi2, mul_zero, mul_zero, add_zero]
  have hre : ∫ z : Fin M → ℂ,
      (((star a * star b) * (z i * z j) + (star a * b) * (z i * star (z j))).re)
        ∂(isoMeas M) = 0 := by
    simpa only [Pi.add_apply, Complex.reCLM_apply, hcomb_eq, Complex.zero_re] using
      Complex.reCLM.integral_comp_comm
        ((h1.const_mul (star a * star b)).add (h2.const_mul (star a * b)))
  have hpoint : ∀ z : Fin M → ℂ,
      (((star a * star b) * (z i * z j) + (star a * b) * (z i * star (z j))).re) =
        2 * (⟪a, z i⟫_ℝ * ⟪b, z j⟫_ℝ) := fun z ↦ by
    simp only [Complex.inner, Complex.star_def]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hpoint, integral_const_mul] at hre
  simp only [Pi.mul_apply]; linarith

private lemma measurable_scaled_norm_sq_sub_one (M : ℕ) (j : Fin M) :
    Measurable (fun x : Fin M → ℂ ↦ (M : ℝ) * ‖x j‖ ^ 2 - 1) :=
  ((continuous_const.mul ((continuous_apply j).norm.pow 2)).sub continuous_const).measurable

private lemma measurable_sub_one : Measurable (fun t : ℝ ↦ t - 1) :=
  (continuous_id.sub continuous_const).measurable

private lemma map_scaled_norm_sq_sub_one {M : ℕ} (hM : 0 < M) (j : Fin M) :
    (isoMeas M).map (fun x : Fin M → ℂ ↦ (M : ℝ) * ‖x j‖ ^ 2 - 1) =
      (expMeasure 1).map (fun t : ℝ ↦ t - 1) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hnorm := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (posSemidef_inv_smul_one M) j
  simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hnorm
  rw [show (((M : ℝ)⁻¹ : ℂ)).re = (M : ℝ)⁻¹ by rw [← Complex.ofReal_inv, Complex.ofReal_re]]
    at hnorm
  have hm1 : Measurable (fun x : Fin M → ℂ ↦ ‖x j‖ ^ 2) :=
    ((continuous_apply j).norm.pow 2).measurable
  have hm2 : Measurable (fun r : ℝ ↦ (M : ℝ) * r - 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).measurable
  have hm3 : Measurable (fun t : ℝ ↦ (M : ℝ)⁻¹ * t) :=
    (continuous_const.mul continuous_id).measurable
  calc (isoMeas M).map (fun x : Fin M → ℂ ↦ (M : ℝ) * ‖x j‖ ^ 2 - 1)
      = ((isoMeas M).map (fun x : Fin M → ℂ ↦ ‖x j‖ ^ 2)).map (fun r : ℝ ↦ (M : ℝ) * r - 1) := by
        rw [Measure.map_map hm2 hm1]; rfl
    _ = ((expMeasure 1).map (fun t : ℝ ↦ (M : ℝ)⁻¹ * t)).map (fun r : ℝ ↦ (M : ℝ) * r - 1) := by
        rw [hnorm]
    _ = (expMeasure 1).map (fun t : ℝ ↦ t - 1) := by
        rw [Measure.map_map hm2 hm3]; congr 1; funext t; simp [mul_inv_cancel_left₀ hMne]

private lemma integrable_sub_one_pow_expMeasure (n : ℕ) :
    Integrable (fun t : ℝ ↦ (t - 1) ^ n) (expMeasure 1) := by
  have hexp : ∀ t : ℝ, (t - 1) ^ n = ∑ r ∈ Finset.range (n + 1),
      ((n.choose r : ℝ) * (-1 : ℝ) ^ (n - r)) * t ^ r := fun t ↦ by
    rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finsetSum _ fun r _ ↦ (integrable_pow_expMeasure zero_lt_one r).const_mul _

private lemma integral_scaled_norm_sq_sub_one_eq_zero {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ∫ x : Fin M → ℂ, ((M : ℝ) * ‖x j‖ ^ 2 - 1) ∂(isoMeas M) = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h1 := integral_map (μ := isoMeas M)
    (measurable_scaled_norm_sq_sub_one M j).aemeasurable aestronglyMeasurable_id
  have h2 := integral_map (μ := expMeasure 1)
    measurable_sub_one.aemeasurable aestronglyMeasurable_id
  simp only [id_eq] at h1 h2
  rw [← h1, map_scaled_norm_sq_sub_one hM j, h2]
  have hint_id : Integrable (fun t : ℝ ↦ t) (expMeasure 1) := by
    simpa using integrable_pow_expMeasure zero_lt_one 1
  exact (integral_sub hint_id (integrable_const (1 : ℝ))).trans (by
    rw [integral_id_expMeasure zero_lt_one, integral_const]; simp)

private lemma integrable_scaled_norm_sq_sub_one_pow {M : ℕ} (hM : 0 < M) (j : Fin M) (n : ℕ) :
    Integrable (fun x : Fin M → ℂ ↦ ((M : ℝ) * ‖x j‖ ^ 2 - 1) ^ n) (isoMeas M) := by
  have hcomp : Integrable (fun y : ℝ ↦ y ^ n) ((expMeasure 1).map (fun t : ℝ ↦ t - 1)) := by
    rw [integrable_map_measure (continuous_pow n).aestronglyMeasurable
      measurable_sub_one.aemeasurable]
    exact integrable_sub_one_pow_expMeasure n
  rw [← map_scaled_norm_sq_sub_one hM j] at hcomp
  exact (integrable_map_measure (continuous_pow n).aestronglyMeasurable
    (measurable_scaled_norm_sq_sub_one M j).aemeasurable).mp hcomp

private lemma integral_scaled_norm_sq_sub_one_even_pow {M : ℕ} (hM : 0 < M) (j : Fin M) (k : ℕ) :
    ∫ x : Fin M → ℂ, ((M : ℝ) * ‖x j‖ ^ 2 - 1) ^ (2 * k) ∂(isoMeas M) =
      ∫ t : ℝ, (t - 1) ^ (2 * k) ∂(expMeasure 1) := by
  have h1 := integral_map (μ := isoMeas M)
    (measurable_scaled_norm_sq_sub_one M j).aemeasurable
    (continuous_pow (2 * k)).aestronglyMeasurable
  rw [← h1, map_scaled_norm_sq_sub_one hM j,
    integral_map measurable_sub_one.aemeasurable (continuous_pow (2 * k)).aestronglyMeasurable]

/-! ### Combinatorial counting lemma for paired index tuples -/

private lemma card_no_singleton_fiber_le {k M : ℕ} (hM : 0 < M) :
    (Finset.univ.filter fun f : Fin (2 * k) → Fin M ↦
      ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun t ↦ f t = j).card).card ≤
      k ^ (2 * k) * M ^ k := by
  classical
  set S : Finset (Fin (2 * k) → Fin M) := Finset.univ.filter fun f : Fin (2 * k) → Fin M ↦
    ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun t ↦ f t = j).card
  have himage_card : ∀ f ∈ S, (Finset.univ.image f).card ≤ k := fun f hf ↦ by
    have hsum_le : 2 * (Finset.univ.image f).card ≤
        ∑ j ∈ Finset.univ.image f, (Finset.univ.filter fun t ↦ f t = j).card :=
      (by simp [mul_comm] : 2 * (Finset.univ.image f).card =
        ∑ _j ∈ Finset.univ.image f, 2).trans_le (Finset.sum_le_sum (Finset.mem_filter.mp hf).2)
    have hpart : ∑ j ∈ Finset.univ.image f, (Finset.univ.filter fun t ↦ f t = j).card = 2 * k := by
      simpa using (Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin (2 * k)))).symm
    omega
  let Φ : S → (Fin (2 * k) → Fin k) × (Fin k → Fin M) := fun ⟨f, hf⟩ ↦
    let I := Finset.univ.image f
    let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
    (fun t ↦ let idx := e.symm ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩
      ⟨idx.val, lt_of_lt_of_le idx.isLt (himage_card f hf)⟩,
     fun r ↦ if hr : r.val < I.card then (e ⟨r.val, hr⟩).val else ⟨0, hM⟩)
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    have hcomp : ∀ (f : Fin (2 * k) → Fin M) (hf : f ∈ S) (t : Fin (2 * k)),
        (Φ ⟨f, hf⟩).2 ((Φ ⟨f, hf⟩).1 t) = f t := fun f hf t ↦ by
      dsimp only [Φ]
      set I := Finset.univ.image f; set e : Fin I.card ≃o I := I.orderIsoOfFin rfl
      set idx := e.symm ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩
      split_ifs with hlt
      · rw [show (⟨idx.val, hlt⟩ : Fin I.card) = idx from Fin.ext rfl]
        exact congr_arg Subtype.val (e.apply_symm_apply ⟨f t, _⟩)
      · exact absurd idx.isLt hlt
    apply Subtype.ext; funext t
    change f₁ t = f₂ t
    rw [← hcomp f₁ hf₁ t, heq, hcomp f₂ hf₂ t]
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card ((Fin (2 * k) → Fin k) × (Fin k → Fin M)) :=
        Fintype.card_le_of_injective Φ hΦ_inj
    _ = k ^ (2 * k) * M ^ k := by simp [Fintype.card_prod]

/-! ### Even-integer moment bound for Hermitian and general matrices -/

private lemma prod_abs_le_avg_pow {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∏ t : Fin n, |a t| ≤ ∑ t : Fin n, (n : ℝ)⁻¹ * |a t| ^ n := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun t ↦ |a t| ^ n) (fun _ _ ↦ by positivity)
    (by simp [mul_inv_cancel₀ hne]) (fun _ _ ↦ by positivity)
  have hlhs : ∏ t : Fin n, (|a t| ^ n) ^ (n : ℝ)⁻¹ = ∏ t : Fin n, |a t| :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [← Real.rpow_natCast |a t| n, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hne,
        Real.rpow_one]
  rwa [hlhs] at hamgm

private lemma hermitian_quadForm_sub_trace_eq {M : ℕ} (hM : 0 < M)
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) (x : Fin M → ℂ) :
    let U : Matrix (Fin M) (Fin M) ℂ := ↑hH.eigenvectorUnitary
    let y : Fin M → ℂ := Uᴴ *ᵥ x
    star x ⬝ᵥ (H *ᵥ x) - ((M : ℂ)⁻¹) * H.trace =
      ((M : ℝ)⁻¹ : ℂ) *
        ((∑ j : Fin M, hH.eigenvalues j * ((M : ℝ) * ‖y j‖ ^ 2 - 1) : ℝ) : ℂ) := by
  intro U y
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hquad : star x ⬝ᵥ (H *ᵥ x) =
      ∑ j : Fin M, (hH.eigenvalues j : ℂ) * ((‖y j‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstar : star x ᵥ* U = star y := by
      ext j
      simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [Matrix.dotProduct_mulVec, hstar]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : star (y j) * y j = ((‖y j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_left_comm, hnorm]
  rw [hquad, hH.trace_eq_sum_eigenvalues, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (hH.eigenvalues j : ℂ) * (‖y j‖ : ℂ) ^ 2 - (M : ℂ)⁻¹ * (hH.eigenvalues j : ℂ)
      = ((M : ℂ)⁻¹ * (M : ℂ)) * ((hH.eigenvalues j : ℂ) * (‖y j‖ : ℂ) ^ 2) -
          (M : ℂ)⁻¹ * (hH.eigenvalues j : ℂ) := by rw [inv_mul_cancel₀ hMne, one_mul]
    _ = (M : ℂ)⁻¹ * ((hH.eigenvalues j : ℂ) * ((M : ℂ) * (‖y j‖ : ℂ) ^ 2 - 1)) := by ring

private lemma norm_hermitian_quadForm_pow {M : ℕ} (hM : 0 < M)
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) (k : ℕ) (x : Fin M → ℂ) :
    ‖star x ⬝ᵥ (H *ᵥ x) - ((M : ℂ)⁻¹) * H.trace‖ ^ (2 * k) =
      ((M : ℝ)⁻¹) ^ (2 * k) *
        (∑ j : Fin M, hH.eigenvalues j *
          ((M : ℝ) * ‖((hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ x) j‖ ^ 2 - 1)) ^
          (2 * k) := by
  rw [hermitian_quadForm_sub_trace_eq hM hH x, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  congr 1; rw [pow_mul, sq_abs, ← pow_mul]

private lemma integrable_prod_scaled_norm_sq_sub_one {M : ℕ} (hM : 0 < M)
    (lam : Fin M → ℝ) {k : ℕ} (hk : 0 < k) (f : Fin (2 * k) → Fin M) :
    Integrable (fun y : Fin M → ℂ ↦
        ∏ t : Fin (2 * k), (lam (f t) * ((M : ℝ) * ‖y (f t)‖ ^ 2 - 1))) (isoMeas M) := by
  have hcont : Continuous (fun y : Fin M → ℂ ↦
      ∏ t : Fin (2 * k), (lam (f t) * ((M : ℝ) * ‖y (f t)‖ ^ 2 - 1))) := by fun_prop
  have hdom : Integrable (fun y : Fin M → ℂ ↦
      (∏ t : Fin (2 * k), |lam (f t)|) *
        ∑ t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * ((M : ℝ) * ‖y (f t)‖ ^ 2 - 1) ^ (2 * k))
      (isoMeas M) :=
    Integrable.const_mul (integrable_finsetSum _ fun t _ ↦
      (integrable_scaled_norm_sq_sub_one_pow hM (f t) (2 * k)).const_mul _) _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  simp_rw [abs_mul, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  refine (prod_abs_le_avg_pow (Nat.mul_pos two_pos hk)
    (fun t : Fin (2 * k) ↦ (M : ℝ) * ‖y (f t)‖ ^ 2 - 1)).trans_eq
    (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [pow_mul, sq_abs, ← pow_mul, Nat.cast_mul, Nat.cast_ofNat]

private lemma integrable_quadForm_sub_trace_pow_hermitian {M : ℕ} (hM : 0 < M)
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) (k : ℕ) :
    Integrable (fun x : Fin M → ℂ ↦
        ‖star x ⬝ᵥ (H *ᵥ x) - ((M : ℂ)⁻¹) * H.trace‖ ^ (2 * k)) (isoMeas M) := by
  simp_rw [norm_hermitian_quadForm_pow hM hH k]
  have hU_meas : Measurable (fun x : Fin M → ℂ ↦
      (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ x) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  suffices hint : Integrable (fun y : Fin M → ℂ ↦
      ((M : ℝ)⁻¹) ^ (2 * k) *
        (∑ j : Fin M, hH.eigenvalues j * ((M : ℝ) * ‖y j‖ ^ 2 - 1)) ^ (2 * k)) (isoMeas M) by
    rw [← map_conjTranspose_mulVec_isotropic M hH.eigenvectorUnitary] at hint
    have hcont : Continuous (fun y : Fin M → ℂ ↦
        ((M : ℝ)⁻¹) ^ (2 * k) *
          (∑ j : Fin M, hH.eigenvalues j * ((M : ℝ) * ‖y j‖ ^ 2 - 1)) ^ (2 * k)) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable hU_meas.aemeasurable).mp hint
  refine Integrable.const_mul ?_ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hexp : ∀ y : Fin M → ℂ,
        (∑ j : Fin M, hH.eigenvalues j * ((M : ℝ) * ‖y j‖ ^ 2 - 1)) ^ (2 * k) =
          ∑ f : Fin (2 * k) → Fin M,
            ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * ((M : ℝ) * ‖y (f t)‖ ^ 2 - 1)) := fun y ↦ by
      rw [Finset.sum_pow']; simp [Fintype.piFinset_univ]
    simp_rw [hexp]
    exact integrable_finsetSum _ fun f _ ↦
      integrable_prod_scaled_norm_sq_sub_one hM hH.eigenvalues hk f

private lemma hermitian_even_moment_le {M : ℕ} (hM : 0 < M)
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hHop : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin H v‖ ≤ C * ‖v‖) (k : ℕ) :
    ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (H *ᵥ x) - ((M : ℂ)⁻¹) * H.trace‖ ^ (2 * k) ∂(isoMeas M) ≤
      ((k : ℝ) ^ (2 * k) * ∫ t : ℝ, (t - 1) ^ (2 * k) ∂(expMeasure 1)) *
        C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ)) := by
  classical
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · set Z : Fin M → (Fin M → ℂ) → ℝ := fun j y ↦ (M : ℝ) * ‖y j‖ ^ 2 - 1
    set m2k : ℝ := ∫ t : ℝ, (t - 1) ^ (2 * k) ∂(expMeasure 1)
    have hm2k_nn : 0 ≤ m2k := integral_nonneg fun t ↦ by rw [pow_mul]; positivity
    have hU_meas : Measurable (fun x : Fin M → ℂ ↦
        (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ x) :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    simp_rw [norm_hermitian_quadForm_pow hM hH k]
    have hcont_g : Continuous (fun y : Fin M → ℂ ↦
        ((M : ℝ)⁻¹) ^ (2 * k) * (∑ j : Fin M, hH.eigenvalues j * Z j y) ^ (2 * k)) := by fun_prop
    have hpush : ∫ x : Fin M → ℂ, ((M : ℝ)⁻¹) ^ (2 * k) *
        (∑ j : Fin M, hH.eigenvalues j *
          Z j ((hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)ᴴ *ᵥ x)) ^ (2 * k)
        ∂(isoMeas M) = ((M : ℝ)⁻¹) ^ (2 * k) *
          ∫ y : Fin M → ℂ, (∑ j : Fin M, hH.eigenvalues j * Z j y) ^ (2 * k) ∂(isoMeas M) := by
      have h1 := integral_map (μ := isoMeas M) hU_meas.aemeasurable hcont_g.aestronglyMeasurable
      rw [map_conjTranspose_mulVec_isotropic M hH.eigenvectorUnitary] at h1
      rw [← h1, integral_const_mul]
    rw [hpush]
    have hexp : ∀ y : Fin M → ℂ, (∑ j : Fin M, hH.eigenvalues j * Z j y) ^ (2 * k) =
        ∑ f : Fin (2 * k) → Fin M, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) :=
      fun y ↦ by rw [Finset.sum_pow']; simp [Fintype.piFinset_univ]
    simp_rw [hexp]
    have hint_f := integrable_prod_scaled_norm_sq_sub_one hM hH.eigenvalues hk
    rw [integral_finsetSum _ fun f _ ↦ hint_f f]
    set S : Finset (Fin (2 * k) → Fin M) := Finset.univ.filter fun f : Fin (2 * k) → Fin M ↦
      ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun t ↦ f t = j).card
    have hZ_indep : iIndepFun Z (isoMeas M) :=
      (iIndepFun_eval_isotropic M).comp (fun _ z ↦ (M : ℝ) * ‖z‖ ^ 2 - 1)
        (fun _ ↦ ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const).measurable)
    have hZ_meas : ∀ j : Fin M, AEMeasurable (Z j) (isoMeas M) := fun j ↦
      (measurable_scaled_norm_sq_sub_one M j).aemeasurable
    have hvanish : ∀ f : Fin (2 * k) → Fin M, f ∉ S →
        ∫ y : Fin M → ℂ, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) ∂(isoMeas M) = 0 :=
      fun f hf ↦ by
        have hnot : ¬ ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun t ↦ f t = j).card := by
          simpa [S] using hf
        push Not at hnot
        rcases hnot with ⟨j₀, hj₀, hlt⟩; rcases Finset.mem_image.mp hj₀ with ⟨t₀, _, rfl⟩
        have hpos : 0 < (Finset.univ.filter fun t ↦ f t = f t₀).card :=
          Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hj₀_card : (Finset.univ.filter fun t ↦ f t = f t₀).card = 1 := by omega
        have hfactor : ∀ y : Fin M → ℂ, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) =
            (∏ t : Fin (2 * k), hH.eigenvalues (f t)) *
              ∏ j : Fin M, (Z j y) ^ (Finset.univ.filter fun t ↦ f t = j).card := fun y ↦ by
          rw [Finset.prod_mul_distrib]; congr 1
          rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
            (fun _ _ ↦ Finset.mem_univ _) (fun t ↦ Z (f t) y)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
            Finset.prod_const]
        simp_rw [hfactor, integral_const_mul]
        rw [hZ_indep.integral_fun_prod_comp
          (f := fun j (r : ℝ) ↦ r ^ (Finset.univ.filter fun t ↦ f t = j).card) hZ_meas
          (fun j ↦ (continuous_pow _).aestronglyMeasurable)]
        have hzero : ∫ y : Fin M → ℂ, (Z (f t₀) y) ^ (Finset.univ.filter fun t ↦ f t = f t₀).card
            ∂(isoMeas M) = 0 := by
          simp_rw [hj₀_card, pow_one]; exact integral_scaled_norm_sq_sub_one_eq_zero hM (f t₀)
        rw [Finset.prod_eq_zero (Finset.mem_univ (f t₀)) hzero, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ hvanish f hf]
    have hterm_le : ∀ f : Fin (2 * k) → Fin M,
        ∫ y : Fin M → ℂ, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) ∂(isoMeas M) ≤
          C ^ (2 * k) * m2k := fun f ↦ by
      have hdom_int : Integrable (fun y : Fin M → ℂ ↦
          C ^ (2 * k) * ∑ t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * (Z (f t) y) ^ (2 * k)) (isoMeas M) :=
        Integrable.const_mul (integrable_finsetSum _ fun t _ ↦
          (integrable_scaled_norm_sq_sub_one_pow hM (f t) (2 * k)).const_mul _) _
      have h2 : ∫ y : Fin M → ℂ, |∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y)|
          ∂(isoMeas M) ≤ ∫ y : Fin M → ℂ,
            C ^ (2 * k) * ∑ t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * (Z (f t) y) ^ (2 * k)
            ∂(isoMeas M) := by
        refine integral_mono (hint_f f).abs hdom_int fun y ↦ ?_
        rw [Finset.abs_prod]; simp_rw [abs_mul, Finset.prod_mul_distrib]
        have hlam : ∏ t : Fin (2 * k), |hH.eigenvalues (f t)| ≤ C ^ (2 * k) :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            (fun t _ ↦ abs_eigenvalues_le_of_opNorm_le hH hHop (f t))).trans_eq (by simp)
        have hZle : ∏ t : Fin (2 * k), |Z (f t) y| ≤
            ∑ t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * (Z (f t) y) ^ (2 * k) := by
          refine (prod_abs_le_avg_pow (Nat.mul_pos two_pos hk) (fun t ↦ Z (f t) y)).trans_eq
            (Finset.sum_congr rfl fun t _ ↦ ?_)
          rw [pow_mul, sq_abs, ← pow_mul, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul hlam hZle (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      have h3 : ∫ y : Fin M → ℂ,
          C ^ (2 * k) * ∑ t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * (Z (f t) y) ^ (2 * k) ∂(isoMeas M) =
          C ^ (2 * k) * m2k := by
        rw [integral_const_mul, integral_finsetSum _ fun t _ ↦
          (integrable_scaled_norm_sq_sub_one_pow hM (f t) (2 * k)).const_mul _]
        have hne : (2 * k : ℝ) ≠ 0 := by positivity
        congr 1
        calc ∑ t : Fin (2 * k), ∫ y : Fin M → ℂ, ((2 * k : ℝ)⁻¹) * (Z (f t) y) ^ (2 * k)
              ∂(isoMeas M)
            = ∑ _t : Fin (2 * k), ((2 * k : ℝ)⁻¹) * m2k := Finset.sum_congr rfl fun t _ ↦ by
                rw [integral_const_mul, integral_scaled_norm_sq_sub_one_even_pow hM (f t) k]
          _ = (2 * k : ℝ) * (((2 * k : ℝ)⁻¹) * m2k) := by simp [Nat.cast_mul]
          _ = m2k := by field_simp [hne]
      exact ((integral_mono (hint_f f) (hint_f f).abs fun _ ↦ le_abs_self _).trans h2).trans_eq h3
    have hsum_bound : ∑ f ∈ S,
        ∫ y : Fin M → ℂ, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) ∂(isoMeas M) ≤
        (S.card : ℝ) * (C ^ (2 * k) * m2k) :=
      (Finset.sum_le_sum fun f _ ↦ hterm_le f).trans_eq (by simp)
    have hcard_real : (S.card : ℝ) ≤ (k : ℝ) ^ (2 * k) * (M : ℝ) ^ k := by
      exact_mod_cast card_no_singleton_fiber_le (k := k) hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hpow_simplify : ((M : ℝ)⁻¹) ^ (2 * k) * (M : ℝ) ^ k = (M : ℝ) ^ (-(k : ℝ)) := by
      rw [inv_pow, Real.rpow_neg hMpos.le, Real.rpow_natCast, mul_comm 2 k, pow_mul, sq]
      field_simp [ne_of_gt hMpos]
    calc ((M : ℝ)⁻¹) ^ (2 * k) * ∑ f ∈ S,
          ∫ y : Fin M → ℂ, ∏ t : Fin (2 * k), (hH.eigenvalues (f t) * Z (f t) y) ∂(isoMeas M)
        ≤ ((M : ℝ)⁻¹) ^ (2 * k) * ((S.card : ℝ) * (C ^ (2 * k) * m2k)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ ≤ ((M : ℝ)⁻¹) ^ (2 * k) * (((k : ℝ) ^ (2 * k) * (M : ℝ) ^ k) * (C ^ (2 * k) * m2k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_real (mul_nonneg (by positivity) hm2k_nn))
            (by positivity)
      _ = ((k : ℝ) ^ (2 * k) * m2k) * C ^ (2 * k) * (((M : ℝ)⁻¹) ^ (2 * k) * (M : ℝ) ^ k) := by
          ring
      _ = ((k : ℝ) ^ (2 * k) * m2k) * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ)) := by rw [hpow_simplify]

private lemma integrable_quadForm_sub_trace_pow {M : ℕ} (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) :
    Integrable (fun x : Fin M → ℂ ↦
        ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k)) (isoMeas M) := by
  have hcont : Continuous (fun x : Fin M → ℂ ↦
      ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k)) :=
    (((continuous_quadForm A).sub continuous_const).norm).pow (2 * k)
  have h1 := integrable_quadForm_sub_trace_pow_hermitian hM (hermitianPart_isHermitian A) k
  have h2 := integrable_quadForm_sub_trace_pow_hermitian hM (skewHermitianPart_isHermitian A) k
  refine ((h1.add h2).const_mul ((2 : ℝ) ^ (2 * k))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact quadForm_sub_trace_decomp_pow_le A k x

/-- Even-integer moment bound of the complex Gaussian trace lemma: for every `k : ℕ`, there exists
a universal constant `K ≥ 0` such that for all `M > 0` and all `M × M` complex matrices `A` with
Euclidean operator norm at most `C ≥ 0`,
`∫ x, ‖xᴴ A x - M⁻¹ tr(A)‖ ^ (2 * k) ∂μ_M ≤ K * C ^ (2 * k) * M ^ (-k)`. -/
theorem traceLemma_even_moment_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {M : ℕ}, 0 < M → ∀ (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}, 0 ≤ C →
        (∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) →
        ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k)
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) ≤
          K * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ)) := by
  set m2k : ℝ := ∫ t : ℝ, (t - 1) ^ (2 * k) ∂(expMeasure 1)
  have hm2k_nn : 0 ≤ m2k := integral_nonneg fun t ↦ by rw [pow_mul]; positivity
  refine ⟨2 ^ (2 * k + 1) * ((k : ℝ) ^ (2 * k) * m2k), by positivity, fun {M} hM A {C} hC hA ↦ ?_⟩
  set H₁ := (2⁻¹ : ℂ) • (A + Aᴴ); set H₂ := (-(2⁻¹ : ℂ) * Complex.I) • (A - Aᴴ)
  have h1_int := integrable_quadForm_sub_trace_pow_hermitian hM (hermitianPart_isHermitian A) k
  have h2_int := integrable_quadForm_sub_trace_pow_hermitian hM (skewHermitianPart_isHermitian A) k
  have hb1 := hermitian_even_moment_le hM (hermitianPart_isHermitian A) hC
    (hermitianPart_opNorm_le A hC hA) k
  have hb2 := hermitian_even_moment_le hM (skewHermitianPart_isHermitian A) hC
    (skewHermitianPart_opNorm_le A hC hA) k
  calc ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k) ∂(isoMeas M)
      ≤ ∫ x : Fin M → ℂ, (2 : ℝ) ^ (2 * k) *
          (‖star x ⬝ᵥ (H₁ *ᵥ x) - ((M : ℂ)⁻¹) * H₁.trace‖ ^ (2 * k) +
            ‖star x ⬝ᵥ (H₂ *ᵥ x) - ((M : ℂ)⁻¹) * H₂.trace‖ ^ (2 * k)) ∂(isoMeas M) :=
        integral_mono (integrable_quadForm_sub_trace_pow hM A k)
          ((h1_int.add h2_int).const_mul ((2 : ℝ) ^ (2 * k)))
          (quadForm_sub_trace_decomp_pow_le A k)
    _ = (2 : ℝ) ^ (2 * k) *
          ((∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (H₁ *ᵥ x) - ((M : ℂ)⁻¹) * H₁.trace‖ ^ (2 * k)
              ∂(isoMeas M)) +
            ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (H₂ *ᵥ x) - ((M : ℂ)⁻¹) * H₂.trace‖ ^ (2 * k)
              ∂(isoMeas M)) := by rw [integral_const_mul, integral_add h1_int h2_int]
    _ ≤ (2 : ℝ) ^ (2 * k) *
          (((k : ℝ) ^ (2 * k) * m2k) * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ)) +
            ((k : ℝ) ^ (2 * k) * m2k) * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
    _ = (2 ^ (2 * k + 1) * ((k : ℝ) ^ (2 * k) * m2k)) * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ)) := by
        rw [pow_succ]; ring

/-! ### General real `p`-th moment bound and Big-O formulation -/

private lemma integral_rpow_le_rpow_integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_meas : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) {q : ℕ}
    (hpq : p ≤ (q : ℝ)) (hfq : Integrable (fun ω ↦ f ω ^ q) μ) :
    ∫ ω, f ω ^ p ∂μ ≤ (∫ ω, f ω ^ q ∂μ) ^ (p / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hp hpq
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (by exact_mod_cast hq_pos : 0 < q))
  have hpq_enn : ENNReal.ofReal p ≤ (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast q]; exact ENNReal.ofReal_le_ofReal hpq
  have hlp := MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := μ) hpq_enn
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
        ENNReal.ofReal_ne_top hf_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne (ENNReal.natCast_ne_top q) hf_meas] at hlp
  simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_natCast] at hlp
  have hpow_le := ENNReal.rpow_le_rpow hlp hp.le
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hp),
    ENNReal.rpow_one, one_div_mul_eq_div] at hpow_le
  have hlint_q : ∫⁻ ω, ‖f ω‖ₑ ^ (q : ℝ) ∂μ = ENNReal.ofReal (∫ ω, f ω ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfq
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (hf_nn ω) q)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hq_pos.le,
        Real.rpow_natCast]
  have hfp_int : Integrable (fun ω ↦ f ω ^ p) μ := by
    refine ((integrable_const (1 : ℝ)).add hfq).mono'
      ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable hf_meas)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn ω) p)]; simp only [Pi.add_apply]
    by_cases h1 : f ω ≤ 1
    · linarith [Real.rpow_le_one (hf_nn ω) h1 hp.le, pow_nonneg (hf_nn ω) q]
    · push Not at h1
      have hle := Real.rpow_le_rpow_of_exponent_le h1.le hpq
      rw [Real.rpow_natCast] at hle; linarith
  have hlint_p : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, f ω ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfp_int
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) p)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hp.le]
  rw [hlint_p, hlint_q, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun ω ↦ pow_nonneg (hf_nn ω) q) (by positivity)] at hpow_le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (integral_nonneg fun ω ↦ pow_nonneg (hf_nn ω) q) _)).mp hpow_le

/-- General `p`-th moment bound (`p > 0`) of the complex Gaussian trace lemma: there exists a
constant `K ≥ 0` depending only on `p` such that for all `M > 0` and all `M × M` complex matrices
`A` with Euclidean operator norm at most `C ≥ 0`,
`∫ x, ‖xᴴ A x - M⁻¹ tr(A)‖ ^ p ∂μ_M ≤ K * C ^ p * M ^ (-p / 2)`. -/
theorem traceLemma_moment_bound {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {M : ℕ}, 0 < M → ∀ (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}, 0 ≤ C →
        (∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) →
        ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ p
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) ≤
          K * C ^ p * (M : ℝ) ^ (-p / 2) := by
  let k : ℕ := max 1 ⌈p / 2⌉₊
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hpk : p ≤ ((2 * k : ℕ) : ℝ) := by
    have hle : (⌈p / 2⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 ⌈p / 2⌉₊
    push_cast; linarith [Nat.le_ceil (p / 2)]
  rcases traceLemma_even_moment_le k with ⟨K₂, hK₂_nn, hK₂⟩
  refine ⟨K₂ ^ (p / (2 * k : ℝ)), Real.rpow_nonneg hK₂_nn _, fun {M} hM A {C} hC hA ↦ ?_⟩
  set f : (Fin M → ℂ) → ℝ := fun x ↦ ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖
  have hlp := integral_rpow_le_rpow_integral_pow (μ := isoMeas M) (f := f) (fun _ ↦ norm_nonneg _)
    (((continuous_quadForm A).sub continuous_const).norm).aestronglyMeasurable hp hpk
    (integrable_quadForm_sub_trace_pow hM A k)
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : (∫ x : Fin M → ℂ, f x ^ (2 * k) ∂(isoMeas M)) ^ (p / ((2 * k : ℕ) : ℝ)) ≤
      (K₂ * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ))) ^ (p / (2 * k : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
      (hK₂ hM A hC hA) (by positivity)
  have h2 : (K₂ * C ^ (2 * k) * (M : ℝ) ^ (-(k : ℝ))) ^ (p / (2 * k : ℝ)) =
      K₂ ^ (p / (2 * k : ℝ)) * C ^ p * (M : ℝ) ^ (-p / 2) := by
    rw [Real.mul_rpow (mul_nonneg hK₂_nn (by positivity)) (Real.rpow_nonneg hM_pos.le _),
      Real.mul_rpow hK₂_nn (by positivity)]
    have hC_pow : (C ^ (2 * k)) ^ (p / (2 * k : ℝ)) = C ^ p := by
      rw [← Real.rpow_natCast C (2 * k), ← Real.rpow_mul hC]
      congr 1; push_cast; field_simp [ne_of_gt h2k_pos]
    have hM_pow : ((M : ℝ) ^ (-(k : ℝ))) ^ (p / (2 * k : ℝ)) = (M : ℝ) ^ (-p / 2) := by
      rw [← Real.rpow_mul hM_pos.le]; congr 1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk_pos
      field_simp [hk_ne]
    rw [hC_pow, hM_pow]
  exact (hlp.trans h1).trans_eq h2

/-- Big-O formulation of the complex Gaussian trace lemma moment bound for uniformly
operator-norm-bounded sequences of complex matrices. -/
theorem traceLemma_isBigO_moment {p : ℝ} (hp : 0 < p)
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    (fun M : ℕ ↦
        ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖ ^ p
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) =O[atTop]
      (fun M : ℕ ↦ (M : ℝ) ^ (-p / 2)) := by
  rcases traceLemma_moment_bound hp with ⟨K, _, hK⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨K * C ^ p, Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩⟩
  have hint_nn : 0 ≤ ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖ ^ p
      ∂(isoMeas M) := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
  simpa only [mul_assoc] using hK (lt_of_lt_of_le Nat.zero_lt_one hM) (A M) hC (hA M)

/-! ### Asymptotic consequences: squared difference, in-probability, a.s., and cross form -/

private lemma markov_quadForm_le {M : ℕ} (hM : 0 < M) (A : Matrix (Fin M) (Fin M) ℂ) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (isoMeas M).real {x | ε ≤ ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖} ≤
      (ε ^ (2 * k))⁻¹ *
        ∫ x, ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k) ∂(isoMeas M) := by
  have hsub : {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖} ⊆
      {x : Fin M → ℂ | ε ^ (2 * k) ≤ ‖star x ⬝ᵥ (A *ᵥ x) - ((M : ℂ)⁻¹) * A.trace‖ ^ (2 * k)} :=
    fun _ hx ↦ pow_le_pow_left₀ hε.le hx (2 * k)
  refine (measureReal_mono hsub).trans ((le_inv_mul_iff₀ (pow_pos hε (2 * k))).mpr ?_)
  exact mul_meas_ge_le_integral_of_nonneg (μ := isoMeas M)
    (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) (2 * k))
    (integrable_quadForm_sub_trace_pow hM A k) (ε ^ (2 * k))

/-- Mean-square convergence of the squared quadratic form `(xᴴ A_M x) ^ 2` to
`(M⁻¹ tr A_M) ^ 2` under a uniform Euclidean operator-norm bound. -/
theorem traceLemma_sq_diff_tendsto_zero
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    Tendsto (fun M : ℕ ↦
        ∫ x : Fin M → ℂ,
          ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - (((M : ℂ)⁻¹) * (A M).trace) ^ 2‖ ^ 2
          ∂(properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))))
      atTop (nhds 0) := by
  rcases traceLemma_even_moment_le 1 with ⟨K₁, _, hK₁⟩
  rcases traceLemma_even_moment_le 2 with ⟨K₂, _, hK₂⟩
  have hupper : Tendsto (fun M : ℕ ↦
      2 * (K₂ * C ^ 4 * (M : ℝ) ^ (-(2 : ℝ))) +
        8 * C ^ 2 * (K₁ * C ^ 2 * (M : ℝ) ^ (-(1 : ℝ)))) atTop (nhds 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (K₂ * C ^ 4)
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
      tendsto_natCast_atTop_atTop).const_mul (K₁ * C ^ 2)
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (h1.const_mul 2).add (h2.const_mul (8 * C ^ 2))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩) hupper
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
  set trM : ℂ := ((M : ℂ)⁻¹) * (A M).trace
  have htr_le : ‖trM‖ ≤ C := norm_inv_mul_trace_le_of_opNorm_le (A M) hC (hA M)
  have hcont_lhs : Continuous (fun x : Fin M → ℂ ↦ ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2‖ ^ 2) :=
    ((((continuous_quadForm (A M)).pow 2).sub continuous_const).norm).pow 2
  have hint2 := integrable_quadForm_sub_trace_pow hMpos (A M) 1
  have hint4 := integrable_quadForm_sub_trace_pow hMpos (A M) 2
  have hdom_int : Integrable (fun x : Fin M → ℂ ↦
      2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 4 + 8 * C ^ 2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 2)
      (isoMeas M) := (hint4.const_mul 2).add (hint2.const_mul (8 * C ^ 2))
  have hpw : ∀ x : Fin M → ℂ, ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2‖ ^ 2 ≤
      2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 4 + 8 * C ^ 2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 2 :=
    fun x ↦ by
      set Y : ℂ := star x ⬝ᵥ (A M *ᵥ x) - trM
      have hnorm : ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2‖ ≤ ‖Y‖ ^ 2 + 2 * C * ‖Y‖ := by
        rw [show (star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2 = Y ^ 2 + 2 * trM * Y by simp only [Y]; ring]
        calc ‖Y ^ 2 + 2 * trM * Y‖ ≤ ‖Y ^ 2‖ + ‖2 * trM * Y‖ := norm_add_le _ _
          _ = ‖Y‖ ^ 2 + 2 * ‖trM‖ * ‖Y‖ := by rw [norm_pow, norm_mul, norm_mul]; norm_num
          _ ≤ ‖Y‖ ^ 2 + 2 * C * ‖Y‖ := by gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by nlinarith [sq_nonneg (‖Y‖ ^ 2 - 2 * C * ‖Y‖)])
  have hlhs_int : Integrable (fun x : Fin M → ℂ ↦ ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2‖ ^ 2)
      (isoMeas M) := hdom_int.mono' hcont_lhs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpw x)
  have hb2 : ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 4 ∂(isoMeas M) ≤
      K₂ * C ^ 4 * (M : ℝ) ^ (-(2 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using hK₂ hMpos (A M) hC (hA M)
  have hb1 : ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 2 ∂(isoMeas M) ≤
      K₁ * C ^ 2 * (M : ℝ) ^ (-(1 : ℝ)) := by
    simpa only [Nat.cast_one] using hK₁ hMpos (A M) hC (hA M)
  calc ∫ x : Fin M → ℂ, ‖(star x ⬝ᵥ (A M *ᵥ x)) ^ 2 - trM ^ 2‖ ^ 2 ∂(isoMeas M)
      ≤ ∫ x : Fin M → ℂ, (2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 4 +
          8 * C ^ 2 * ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 2) ∂(isoMeas M) :=
        integral_mono hlhs_int hdom_int hpw
    _ = 2 * (∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 4 ∂(isoMeas M)) +
          8 * C ^ 2 * (∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - trM‖ ^ 2 ∂(isoMeas M)) := by
        rw [integral_add (hint4.const_mul 2) (hint2.const_mul (8 * C ^ 2)),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (K₂ * C ^ 4 * (M : ℝ) ^ (-(2 : ℝ))) +
          8 * C ^ 2 * (K₁ * C ^ 2 * (M : ℝ) ^ (-(1 : ℝ))) := by gcongr

/-- Convergence in probability of the complex Gaussian trace lemma: under a uniform Euclidean
operator-norm bound, `xᴴ A_M x - M⁻¹ tr A_M → 0` in probability as `M → ∞`. -/
theorem traceLemma_tendsto_in_prob
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℕ ↦
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).real
          {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖})
      atTop (nhds 0) := by
  rcases traceLemma_even_moment_le 1 with ⟨K₁, _, hK₁⟩
  have hupper : Tendsto (fun M : ℕ ↦ (ε ^ 2)⁻¹ * (K₁ * C ^ 2 * (M : ℝ) ^ (-(1 : ℝ))))
      atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, mul_zero] using (h1.const_mul (K₁ * C ^ 2)).const_mul (ε ^ 2)⁻¹
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩) hupper
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
  have hb1 : ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖ ^ 2 ∂(isoMeas M) ≤
      K₁ * C ^ 2 * (M : ℝ) ^ (-(1 : ℝ)) := by
    simpa only [Nat.cast_one] using hK₁ hMpos (A M) hC (hA M)
  exact (markov_quadForm_le hMpos (A M) 1 hε).trans (mul_le_mul_of_nonneg_left hb1 (by positivity))

/-- Almost sure convergence of the complex Gaussian trace lemma on the infinite product
probability space `Measure.infinitePi`, proved via the fourth-moment bound and the first
Borel-Cantelli lemma. -/
theorem traceLemma_ae_tendsto
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖) :
    ∀ᵐ ω ∂(Measure.infinitePi fun M : ℕ ↦
        properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))),
      Tendsto (fun M : ℕ ↦ star (ω M) ⬝ᵥ (A M *ᵥ ω M) - ((M : ℂ)⁻¹) * (A M).trace)
        atTop (nhds 0) := by
  set P : Measure (∀ M : ℕ, Fin M → ℂ) := Measure.infinitePi isoMeas
  rcases traceLemma_even_moment_le 2 with ⟨K₂, hK₂_nn, hK₂⟩
  have h_ae_eps : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      ‖star (ω M) ⬝ᵥ (A M *ᵥ ω M) - ((M : ℂ)⁻¹) * (A M).trace‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    set s : ℕ → Set (∀ M : ℕ, Fin M → ℂ) := fun M ↦
      {ω | ε ≤ ‖star (ω M) ⬝ᵥ (A M *ᵥ ω M) - ((M : ℂ)⁻¹) * (A M).trace‖}
    have hPs_le : ∀ M : ℕ, 1 ≤ M →
        P (s M) ≤ ENNReal.ofReal ((ε ^ 4)⁻¹ * (K₂ * C ^ 4 * ((M : ℝ) ^ (2 : ℝ))⁻¹)) := by
      intro M hM
      have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
      have hs_meas : MeasurableSet
          {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖} :=
        (isClosed_le continuous_const
          (((continuous_quadForm (A M)).sub continuous_const).norm)).measurableSet
      have hmap : P (s M) =
          (isoMeas M) {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖} := by
        rw [← Measure.infinitePi_map_eval (μ := isoMeas) M,
          Measure.map_apply (measurable_pi_apply M) hs_meas]; rfl
      have hb2 : ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖ ^ 4
          ∂(isoMeas M) ≤ K₂ * C ^ 4 * ((M : ℝ) ^ (2 : ℝ))⁻¹ := by
        have h := hK₂ hMpos (A M) hC (hA M)
        rw [Real.rpow_neg (Nat.cast_nonneg M)] at h; simpa only [Nat.cast_ofNat] using h
      rw [hmap, ← ofReal_measureReal
        (s := {x | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖})]
      exact ENNReal.ofReal_le_ofReal ((markov_quadForm_le hMpos (A M) 2 hε).trans
        (mul_le_mul_of_nonneg_left hb2 (by positivity)))
    have hsum_ne_top : ∑' M : ℕ, P (s M) ≠ ∞ := by
      have hsumm : Summable (fun M : ℕ ↦ (ε ^ 4)⁻¹ * (K₂ * C ^ 4 * ((M : ℝ) ^ (2 : ℝ))⁻¹)) :=
        ((Real.summable_nat_rpow_inv.mpr one_lt_two).mul_left _).mul_left _
      have hterm_le : ∀ M : ℕ, P (s M) ≤ (if M = 0 then (1 : ℝ≥0∞) else 0) +
            ENNReal.ofReal ((ε ^ 4)⁻¹ * (K₂ * C ^ 4 * ((M : ℝ) ^ (2 : ℝ))⁻¹)) := fun M ↦ by
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · exact prob_le_one.trans (by simp)
        · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hM), zero_add]
          exact hPs_le M hM
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
      rw [CompleteLattice.summable.tsum_add CompleteLattice.summable]
      refine ENNReal.add_ne_top.mpr ⟨by rw [tsum_ite_eq]; exact ENNReal.one_ne_top, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    have hcompl : ∀ᵐ ω ∂P, ω ∉ limsup s atTop := by
      rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero hsum_ne_top
    filter_upwards [hcompl] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with M hM
    simpa only [s, Set.mem_ofPred_eq, not_le] using hM
  filter_upwards [ae_all_iff.mpr h_ae_eps] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hlt : ((n : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hn
  rcases Filter.eventually_atTop.mp (hω n) with ⟨N, hN⟩
  exact ⟨N, fun M hMN ↦ by rw [dist_zero_right]; exact (hN M hMN).trans hlt⟩

private lemma integral_norm_sq_dotProduct_isotropic {M : ℕ} (u : Fin M → ℂ) :
    ∫ x : Fin M → ℂ, ‖star x ⬝ᵥ u‖ ^ 2 ∂(isoMeas M) = ((M : ℝ)⁻¹) * ∑ i : Fin M, ‖u i‖ ^ 2 := by
  have hcomplex : ∀ x : Fin M → ℂ, ((‖star x ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin M, ∑ j : Fin M, (u i * star (u j)) * (x j * star (x i)) := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hint_ij : ∀ i j : Fin M,
      Integrable (fun x : Fin M → ℂ ↦ (u i * star (u j)) * (x j * star (x i))) (isoMeas M) :=
    fun i j ↦ by
      simpa only [Pi.zero_apply, sub_zero] using
        (integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ) _ j i).const_mul _
  have hcomp_int : ∫ x : Fin M → ℂ, ((‖star x ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) ∂(isoMeas M) =
      (((M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hcomplex]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    calc ∑ i : Fin M, ∫ x : Fin M → ℂ,
            ∑ j : Fin M, (u i * star (u j)) * (x j * star (x i)) ∂(isoMeas M)
        = ∑ i : Fin M, ∑ j : Fin M,
            (u i * star (u j)) * ∫ x : Fin M → ℂ, x j * star (x i) ∂(isoMeas M) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
            exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin M, (u i * star (u i)) * ((M : ℝ)⁻¹ : ℂ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hcov : ∀ j : Fin M, ∫ x : Fin M → ℂ, x j * star (x i) ∂(isoMeas M) =
                if j = i then ((M : ℝ)⁻¹ : ℂ) else 0 := fun j ↦ by
              simpa only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                mul_ite, mul_one, mul_zero] using
                integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M → ℂ)
                  (posSemidef_inv_smul_one M) j i
            simp_rw [hcov]; simp
      _ = (((M : ℝ)⁻¹ * ∑ i : Fin M, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [show u i * star (u i) = ((‖u i‖ ^ 2 : ℝ) : ℂ) by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
              mul_comm, Complex.ofReal_pow]
  have hreal_int : Integrable (fun x : Fin M → ℂ ↦ ‖star x ⬝ᵥ u‖ ^ 2) (isoMeas M) := by
    have hcont : Continuous (fun x : Fin M → ℂ ↦ ‖star x ⬝ᵥ u‖ ^ 2) :=
      (show Continuous (fun x : Fin M → ℂ ↦ star x ⬝ᵥ u) by
        simp only [dotProduct, Pi.star_apply]; fun_prop).norm.pow 2
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j).norm.mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← hcomplex x, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hre := congr_arg Complex.re hcomp_int; rw [Complex.ofReal_re] at hre
  have hre_comm := Complex.reCLM.integral_comp_comm hreal_int.ofReal
  simp only [Complex.reCLM_apply] at hre_comm; exact hre_comm.trans hre

private lemma integrable_sum_norm_sq_isotropic (M : ℕ) :
    Integrable (fun x : Fin M → ℂ ↦ ∑ j : Fin M, ‖x j‖ ^ 2) (isoMeas M) :=
  integrable_finsetSum _ fun j _ ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin M → ℂ) _ j

private lemma integrable_row_mulVec_norm_sq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (i : Fin M) :
    Integrable (fun w : Fin M → ℂ ↦ ‖(A *ᵥ w) i‖ ^ 2) (isoMeas M) := by
  have hcont : Continuous (fun w : Fin M → ℂ ↦ ‖(A *ᵥ w) i‖ ^ 2) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  refine ((integrable_sum_norm_sq_isotropic M).const_mul (∑ j : Fin M, ‖A i j‖ ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : ‖(A *ᵥ w) i‖ ≤ ∑ j : Fin M, ‖A i j‖ * ‖w j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖w j‖))

private lemma integrable_cross_norm_sq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Integrable (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2)
      ((isoMeas M).prod (isoMeas M)) := by
  have hcont : Continuous (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2) :=
    (show Continuous (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star p.1 ⬝ᵥ (A *ᵥ p.2)) by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]; fun_prop).norm.pow 2
  have hint2 : Integrable (fun w : Fin M → ℂ ↦ ∑ i : Fin M, ‖(A *ᵥ w) i‖ ^ 2) (isoMeas M) :=
    integrable_finsetSum _ fun i _ ↦ integrable_row_mulVec_norm_sq A i
  refine ((integrable_sum_norm_sq_isotropic M).mul_prod hint2).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ≤ ∑ i : Fin M, ‖p.1 i‖ * ‖(A *ᵥ p.2) i‖ := by
    simp only [dotProduct, Pi.star_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖p.1 i‖) (fun i ↦ ‖(A *ᵥ p.2) i‖))

/-- Exact second moment of the independent complex Gaussian cross quadratic form `xᴴ A w`:
`∫ ‖xᴴ A w‖ ^ 2 ∂(μ_M × μ_M) = M⁻² ∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem traceLemma_cross_l2_eq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ p : (Fin M → ℂ) × (Fin M → ℂ), ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) =
      ((M : ℝ)⁻¹) ^ 2 * ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
  rw [MeasureTheory.integral_prod_symm _ (integrable_cross_norm_sq A)]
  simp_rw [integral_norm_sq_dotProduct_isotropic]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_row_mulVec_norm_sq A i]
  have hrow_eq : ∀ i : Fin M,
      ∫ w : Fin M → ℂ, ‖(A *ᵥ w) i‖ ^ 2 ∂(isoMeas M) =
        ((M : ℝ)⁻¹) * ∑ j : Fin M, ‖A i j‖ ^ 2 := fun i ↦ by
    have hrew : ∀ w : Fin M → ℂ, ‖(A *ᵥ w) i‖ ^ 2 = ‖star w ⬝ᵥ (fun j ↦ star (A i j))‖ ^ 2 :=
      fun w ↦ by
        rw [← show star (star w ⬝ᵥ (fun j ↦ star (A i j))) = (A *ᵥ w) i by
          simp [dotProduct, Matrix.mulVec, mul_comm], norm_star]
    simp_rw [hrew]; rw [integral_norm_sq_dotProduct_isotropic]; simp only [norm_star]
  simp_rw [hrow_eq, ← Finset.mul_sum]; ring

/-- Second-moment bound for the independent complex Gaussian cross quadratic form `xᴴ A w`:
if `A` has Euclidean operator norm at most `C ≥ 0`, then
`∫ ‖xᴴ A w‖ ^ 2 ∂(μ_M × μ_M) ≤ C ^ 2 / M`. -/
theorem traceLemma_cross_l2_le {M : ℕ} (hM : 0 < M) (A : Matrix (Fin M) (Fin M) ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (hA : ∀ v : EuclideanSpace ℂ (Fin M), ‖Matrix.toEuclideanLin A v‖ ≤ C * ‖v‖) :
    ∫ p : (Fin M → ℂ) × (Fin M → ℂ), ‖star p.1 ⬝ᵥ (A *ᵥ p.2)‖ ^ 2
      ∂((properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ)
          (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))) ≤
      C ^ 2 / (M : ℝ) := by
  rw [traceLemma_cross_l2_eq]
  have hfrob : ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 ≤ (M : ℝ) * C ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ sum_norm_sq_row_le_of_opNorm_le A hC hA i).trans_eq (by simp)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  calc ((M : ℝ)⁻¹) ^ 2 * ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2
      ≤ ((M : ℝ)⁻¹) ^ 2 * ((M : ℝ) * C ^ 2) := mul_le_mul_of_nonneg_left hfrob (by positivity)
    _ = C ^ 2 / (M : ℝ) := by field_simp [hMne]

/-- Convergence in probability of independent complex Gaussian cross quadratic forms `xᴴ A_M w`
to `0` under a uniform Euclidean operator-norm bound. -/
theorem traceLemma_cross_tendsto_in_prob
    (A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)), ‖Matrix.toEuclideanLin (A M) v‖ ≤ C * ‖v‖)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M : ℕ ↦
        ((properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).prod
          (properComplexGaussianMeasure (0 : Fin M → ℂ)
            (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))).real
          {p : (Fin M → ℂ) × (Fin M → ℂ) | ε ≤ ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖})
      atTop (nhds 0) := by
  have hupper : Tendsto (fun M : ℕ ↦ (ε ^ 2)⁻¹ * (C ^ 2 / (M : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, mul_assoc] using (h1.const_mul (C ^ 2)).const_mul (ε ^ 2)⁻¹
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩) hupper
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one hM
  have hsub : {p : (Fin M → ℂ) × (Fin M → ℂ) | ε ≤ ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖} ⊆
      {p : (Fin M → ℂ) × (Fin M → ℂ) | ε ^ 2 ≤ ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖ ^ 2} :=
    fun _ hp ↦ pow_le_pow_left₀ hε.le hp 2
  have hle : ((isoMeas M).prod (isoMeas M)).real
      {p | ε ^ 2 ≤ ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖ ^ 2} ≤
      (ε ^ 2)⁻¹ * ∫ p, ‖star p.1 ⬝ᵥ (A M *ᵥ p.2)‖ ^ 2 ∂((isoMeas M).prod (isoMeas M)) := by
    rw [le_inv_mul_iff₀ (pow_pos hε 2)]
    exact mul_meas_ge_le_integral_of_nonneg (μ := (isoMeas M).prod (isoMeas M))
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 2)
      (integrable_cross_norm_sq (A M)) (ε ^ 2)
  exact ((measureReal_mono hsub).trans hle).trans
    (mul_le_mul_of_nonneg_left (traceLemma_cross_l2_le hMpos (A M) hC (hA M)) (by positivity))

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: a concrete sequence of non-scalar, non-Hermitian diagonal complex matrices
(entries alternating between `1` and `i`) with uniform Euclidean operator norm bound `C = 1`,
satisfying the trace lemma convergence in probability. -/
theorem exists_complexGaussianTraceLemma_witness :
    ∃ A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ,
      (∀ M : ℕ, 2 ≤ M → ∀ c : ℂ, A M ≠ c • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
      (∀ M : ℕ, 2 ≤ M → ¬ (A M).IsHermitian) ∧
      (∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)),
        ‖Matrix.toEuclideanLin (A M) v‖ ≤ (1 : ℝ) * ‖v‖) ∧
      (∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun M : ℕ ↦
            (properComplexGaussianMeasure (0 : Fin M → ℂ)
                (((M : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).real
              {x : Fin M → ℂ | ε ≤ ‖star x ⬝ᵥ (A M *ᵥ x) - ((M : ℂ)⁻¹) * (A M).trace‖})
          atTop (nhds 0)) := by
  let A : ∀ M : ℕ, Matrix (Fin M) (Fin M) ℂ := fun M ↦
    Matrix.diagonal fun j : Fin M ↦ if Even j.val then (1 : ℂ) else Complex.I
  have hA_op : ∀ (M : ℕ) (v : EuclideanSpace ℂ (Fin M)),
      ‖Matrix.toEuclideanLin (A M) v‖ ≤ (1 : ℝ) * ‖v‖ := fun M v ↦ by
    rw [one_mul]
    have hsq : ‖Matrix.toEuclideanLin (A M) v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (Matrix.toEuclideanLin (A M) v) j =
          (if Even j.val then (1 : ℂ) else Complex.I) * v j := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
        simp [A, Matrix.diagonal_apply]
      rw [hj, norm_mul]; split_ifs <;> simp
    nlinarith [norm_nonneg (Matrix.toEuclideanLin (A M) v), norm_nonneg v]
  refine ⟨A, ?_, ?_, hA_op, fun hε ↦ traceLemma_tendsto_in_prob A zero_le_one hA_op hε⟩
  · intro M hM c heq
    have h0 : (1 : ℂ) = c := by
      simpa [A] using congr_fun (congr_fun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    have h1 : Complex.I = c := by
      simpa [A] using congr_fun (congr_fun heq ⟨1, by omega⟩) ⟨1, by omega⟩
    have him := congr_arg Complex.im (h0.trans h1.symm); norm_num at him
  · intro M hM hH
    have h1 : -Complex.I = Complex.I := by
      simpa [A, Matrix.conjTranspose_apply] using
        congr_fun (congr_fun hH.eq ⟨1, by omega⟩) ⟨1, by omega⟩
    have him := congr_arg Complex.im h1; norm_num at him

end ProbabilityTheory
