module

public import PaperLib.Probability.Gaussian.ComplexGaussianMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.InverseGamma.Moments

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Complex Wishart Gram Invertibility and Zero-Forcing Inverse-Gram Moments

This module develops the deterministic linear-algebraic structure and exact Gaussian moment
theory for zero-forcing combining on complex Gaussian channel matrices (all public declarations
live in `namespace PaperLib.ProbabilityTheory`):

1. **Subspace nullity, orthogonal projection Gamma law, and inverse-norm mean**:
   `measure_submodule_isotropicComplexGaussian_eq_zero` shows that every proper complex subspace
   has zero measure under any nondegenerate isotropic proper complex Gaussian law.
   `hasLaw_norm_sq_starProjection_orthogonal` proves that under
   `isotropicComplexGaussian (Fin N) 1`, the squared norm of the orthogonal projection onto `Wᗮ`
   has law `gammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1` (and scaled chi-squared law
   `hasLaw_norm_sq_starProjection_orthogonal_chiSquared` for arbitrary `W`), yielding the exact
   inverse-norm moment `integral_inv_norm_sq_starProjection_isotropicComplexGaussian` equal to
   `((N - Module.finrank ℂ W - 1 : ℕ) : ℝ)⁻¹` whenever `Module.finrank ℂ W + 2 ≤ N`.
2. **Deterministic zero-forcing combining vector and orthogonal projection identity**:
   `zfCombVec` defines the zero-forcing vector `(γ k : ℂ) • (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ Pi.single k 1))`.
   When the columns of `A` are linearly independent,
   `posDef_conjTranspose_mul_self_of_linearIndependent` establishes positive definiteness of the
   Gram matrix `Aᴴ * A`, `dotProduct_star_zfCombVec` proves biorthogonality,
   `sum_norm_sq_zfCombVec` identifies the squared Euclidean norm with
   `(γ k) ^ 2 * (((Aᴴ * A)⁻¹) k k).re`, and
   `inv_gram_diag_re_eq_mul_inv_norm_sq_starProjection` expresses the inverse Gram diagonal entry
   via the orthogonal projection onto `(zfRestSubmodule A k)ᗮ`.
3. **Almost-sure full column rank and exact inverse-Gram moments**:
   `ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian` and
   `ae_posDef_conjTranspose_mul_self_of_iIndepFun_isotropicComplexGaussian` establish almost-sure
   full column rank and Gram positive definiteness for independent proper complex Gaussian columns
   when `p ≤ N`. When `q + 2 ≤ N`, Fubini decomposition across column `k` and the remaining `q`
   columns yields the exact inverse-Gram diagonal mean `integral_inv_gram_diag_re`, the
   combining-vector norm-squared mean `integral_norm_sq_zfCombVec`, and the independent
   inner-product second moment `integral_norm_sq_inner_zfCombVec_indep`.

## Main declarations (in `PaperLib.ProbabilityTheory`)

- `measure_submodule_isotropicComplexGaussian_eq_zero`,
  `hasLaw_mulVec_isotropicComplexGaussian`,
  `integrable_norm_sq_star_dotProduct_isotropicComplexGaussian`,
  `integral_norm_sq_star_dotProduct_isotropicComplexGaussian`,
  `hasLaw_norm_sq_starProjection_orthogonal_chiSquared`,
  `hasLaw_norm_sq_starProjection_orthogonal`,
  `integrable_inv_norm_sq_starProjection_isotropicComplexGaussian`,
  `integral_inv_norm_sq_starProjection_isotropicComplexGaussian`.
- `zfCombVec`, `zfCombVec_def`, `zfRestSubmodule`, `zfRestSubmodule_def`,
  `posDef_conjTranspose_mul_self_of_linearIndependent`,
  `isUnit_det_conjTranspose_mul_self_of_linearIndependent`,
  `dotProduct_star_zfCombVec`, `dotProduct_star_zfCombVec_self`,
  `dotProduct_star_zfCombVec_of_ne`, `sum_norm_sq_zfCombVec`,
  `toLp_zfCombVec_mem_orthogonal_zfRestSubmodule`,
  `toLp_zfCombVec_eq_smul_starProjection`,
  `sum_norm_sq_zfCombVec_eq_div_norm_sq_starProjection`,
  `inv_gram_diag_re_eq_mul_inv_norm_sq_starProjection`.
- `ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian`,
  `ae_posDef_conjTranspose_mul_self_of_iIndepFun_isotropicComplexGaussian`,
  `integrable_inv_gram_diag_re`, `integral_inv_gram_diag_re`,
  `integrable_norm_sq_zfCombVec`, `integral_norm_sq_zfCombVec`,
  `integrable_norm_sq_inner_zfCombVec_indep`,
  `integral_norm_sq_inner_zfCombVec_indep`.
-/

public section

noncomputable section

open MeasureTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Subspace nullity, subspace projection Gamma law, and inverse-norm mean -/

section SubspaceProjectionLaw

/-- Every proper `ℂ`-submodule of `ι → ℂ` has measure zero under `isotropicComplexGaussian ι v`
when `0 < v`. -/
theorem measure_submodule_isotropicComplexGaussian_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ} (hv : 0 < v)
    (W : Submodule ℂ (ι → ℂ)) (hW : W ≠ ⊤) :
    isotropicComplexGaussian ι v (W : Set (ι → ℂ)) = 0 := by
  rw [isotropicComplexGaussian_def,
    properComplexGaussianMeasure_eq_withDensity 0 (posDef_smul_one_complex hv)]
  have hW_real : W.restrictScalars ℝ ≠ ⊤ := by
    intro h
    apply hW
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : x ∈ W.restrictScalars ℝ := by rw [h]; exact Submodule.mem_top
    exact hx
  exact withDensity_absolutelyContinuous volume _
    (Measure.addHaar_submodule volume (W.restrictScalars ℝ) hW_real)

/-- Left multiplication by a matrix `U` with orthonormal rows (`U * Uᴴ = 1`) maps
`isotropicComplexGaussian ι v` to `isotropicComplexGaussian κ v`. -/
theorem hasLaw_mulVec_isotropicComplexGaussian
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {v : ℝ} (hv : 0 ≤ v) (U : Matrix κ ι ℂ) (hU : U * Uᴴ = 1) :
    HasLaw (fun z : ι → ℂ ↦ U *ᵥ z) (isotropicComplexGaussian κ v)
      (isotropicComplexGaussian ι v) := by
  refine ⟨by fun_prop, ?_⟩
  rw [isotropicComplexGaussian_def, isotropicComplexGaussian_def]
  have hUU : v • (U * Uᴴ) = v • (1 : Matrix κ κ ℂ) := by rw [hU]
  simpa [hUU] using
    map_affine_properComplexGaussianMeasure (0 : ι → ℂ) (posSemidef_smul_one_complex hv) U 0

private theorem star_dotProduct_norm_sq_eq_sum {ι : Type*} [Fintype ι] (w z : ι → ℂ) :
    ((‖∑ i : ι, star (w i) * z i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : ι, ∑ j : ι, (star (w i) * w j) * (z i * star (z j)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply, star_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_mul, star_star]
  ring

/-- The squared modulus `‖∑ i : ι, star (w i) * z i‖ ^ 2` of a deterministic Hermitian inner
product is integrable under `isotropicComplexGaussian ι v`. -/
theorem integrable_norm_sq_star_dotProduct_isotropicComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ) (w : ι → ℂ) :
    Integrable (fun z : ι → ℂ ↦ ‖∑ i : ι, star (w i) * z i‖ ^ 2)
      (isotropicComplexGaussian ι v) := by
  have hterm (i j : ι) :
      Integrable (fun z : ι → ℂ ↦ (star (w i) * w j) * (z i * star (z j)))
        (isotropicComplexGaussian ι v) :=
    (integrable_mul_conj_eval_isotropicComplexGaussian v i j).const_mul (star (w i) * w j)
  have hsum :
      Integrable (fun z : ι → ℂ ↦ ((‖∑ i : ι, star (w i) * z i‖ ^ 2 : ℝ) : ℂ))
        (isotropicComplexGaussian ι v) := by
    simp_rw [star_dotProduct_norm_sq_eq_sum]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hsum.re

/-- For `0 ≤ v` and deterministic `w : ι → ℂ`, the expected squared modulus of the Hermitian inner
product `∑ i : ι, star (w i) * z i` under `isotropicComplexGaussian ι v` equals
`v * ∑ i : ι, ‖w i‖ ^ 2`. -/
theorem integral_norm_sq_star_dotProduct_isotropicComplexGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) (w : ι → ℂ) :
    ∫ z : ι → ℂ, ‖∑ i : ι, star (w i) * z i‖ ^ 2 ∂isotropicComplexGaussian ι v =
      v * ∑ i : ι, ‖w i‖ ^ 2 := by
  let μ := isotropicComplexGaussian ι v
  have hint := integrable_norm_sq_star_dotProduct_isotropicComplexGaussian v w
  have hcast :
      ((∫ z : ι → ℂ, ‖∑ i : ι, star (w i) * z i‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ z : ι → ℂ, ((‖∑ i : ι, star (w i) * z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint).symm
  have hterm (i j : ι) :
      Integrable (fun z : ι → ℂ ↦ (star (w i) * w j) * (z i * star (z j))) μ :=
    (integrable_mul_conj_eval_isotropicComplexGaussian v i j).const_mul (star (w i) * w j)
  have hinner_int (i : ι) :
      ∫ z : ι → ℂ, (∑ j : ι, (star (w i) * w j) * (z i * star (z j))) ∂μ =
        ∑ j : ι, (star (w i) * w j) * (if i = j then (v : ℂ) else 0) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_conj_eval_isotropicComplexGaussian hv]
  have hcomplex :
      ((∫ z : ι → ℂ, ‖∑ i : ι, star (w i) * z i‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((v * ∑ i : ι, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hcast]
    simp_rw [star_dotProduct_norm_sq_eq_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
    simp_rw [hinner_int]
    have hinner (i : ι) :
        (∑ j : ι, (star (w i) * w j) * if i = j then (v : ℂ) else 0) =
          (v : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have hite (j : ι) :
          (star (w i) * w j) * (if i = j then (v : ℂ) else 0) =
            if j = i then (star (w i) * w i) * (v : ℂ) else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
      ring
    simp_rw [hinner, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  exact Complex.ofReal_inj.mp hcomplex

private theorem hasLaw_sum_norm_sq_isotropicComplexGaussian_one (d : ℕ) :
    HasLaw (fun z : Fin d → ℂ ↦ ∑ j : Fin d, ‖z j‖ ^ 2)
      ((chiSquaredMeasure (2 * d)).map ((1 / 2 : ℝ) * ·))
      (isotropicComplexGaussian (Fin d) 1) := by
  let μ := isotropicComplexGaussian (Fin d) 1
  let φ := TauCeti.complexToRealPi (Fin d)
  let S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := (2⁻¹ : ℝ) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin d) (Fin d) ℂ) = S := by
    ext (a | a) (b | b) <;> by_cases h : a = b <;> simp [S, h]
  have hEuc :
      HasLaw (TauCeti.complexToRealEuclidean (Fin d)) (multivariateGaussian 0 S) μ := by
    refine ⟨(TauCeti.complexToRealEuclidean (Fin d)).continuous.measurable.aemeasurable, ?_⟩
    simp [μ, isotropicComplexGaussian_def, hcov]
  have hGauss : HasGaussianLaw (fun z : Fin d → ℂ ↦ fun k : Fin d ⊕ Fin d ↦ φ z k) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun φ.toContinuousLinearMap
  have hInd : iIndepFun (fun k (z : Fin d → ℂ) ↦ φ z k) μ := by
    refine hGauss.iIndepFun_of_covariance_eq_zero fun k₁ k₂ hk ↦ ?_
    have hcomp (k : Fin d ⊕ Fin d) :
        (fun z : Fin d → ℂ ↦ φ z k) =
          (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ x k) ∘
            TauCeti.complexToRealEuclidean (Fin d) := by
      funext z; simp [φ]
    rw [hcomp k₁, hcomp k₂, ← covariance_map (by fun_prop) (by fun_prop) hEuc.aemeasurable,
      hEuc.map_eq, covariance_eval_multivariateGaussian hS k₁ k₂]
    simp [S, Matrix.one_apply_ne hk]
  have hMarg (k : Fin d ⊕ Fin d) :
      HasLaw (fun z : Fin d → ℂ ↦ φ z k) (gaussianReal 0 (1 / 2 : ℝ≥0)) μ := by
    have hmp := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))) hS (i := k)).hasLaw.comp hEuc
    have hnn : (S k k).toNNReal = (1 / 2 : ℝ≥0) := by ext; simp [S]
    simpa [Function.comp_def, φ, hnn] using hmp
  have hPi : HasLaw φ (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 (1 / 2 : ℝ≥0)) μ :=
    hInd.hasLaw_pi hMarg
  have hSum :
      HasLaw (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2)
        ((chiSquaredMeasure (2 * d)).map ((1 / 2 : ℝ) * ·))
        (Measure.pi fun _ : Fin d ⊕ Fin d ↦ gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    have hmeas : Measurable (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2) := by fun_prop
    refine ⟨hmeas.aemeasurable, ?_⟩
    have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp [two_mul]
    simpa [hcard] using
      TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d ⊕ Fin d) (1 / 2 : ℝ≥0)
  have hEq :
      (fun z : Fin d → ℂ ↦ ∑ j : Fin d, ‖z j‖ ^ 2) =
        (fun y : Fin d ⊕ Fin d → ℝ ↦ ∑ k, y k ^ 2) ∘ φ := by
    funext z
    simp only [Function.comp_apply, Fintype.sum_sum_type, φ, TauCeti.complexToRealPi_apply,
      Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hEq]
  exact hSum.comp hPi

/-- For any deterministic complex subspace `W` of `EuclideanSpace ℂ (Fin N)`, the squared norm
`‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2` under `isotropicComplexGaussian (Fin N) 1` has the
scaled chi-squared law `(chiSquaredMeasure (2 * Module.finrank ℂ Wᗮ)).map ((1 / 2 : ℝ) * ·)`. -/
theorem hasLaw_norm_sq_starProjection_orthogonal_chiSquared
    {N : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :
    HasLaw (fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)
      ((chiSquaredMeasure (2 * Module.finrank ℂ Wᗮ)).map ((1 / 2 : ℝ) * ·))
      (isotropicComplexGaussian (Fin N) 1) := by
  let d : ℕ := Module.finrank ℂ Wᗮ
  let b : OrthonormalBasis (Fin d) ℂ Wᗮ := stdOrthonormalBasis ℂ Wᗮ
  let U : Matrix (Fin d) (Fin N) ℂ :=
    Matrix.of fun j i ↦ star (((b j : Wᗮ) : EuclideanSpace ℂ (Fin N)) i)
  have hU : U * Uᴴ = 1 := by
    ext j k
    have hinner :
        (U * Uᴴ) j k =
          inner ℂ ((b j : Wᗮ) : EuclideanSpace ℂ (Fin N))
            ((b k : Wᗮ) : EuclideanSpace ℂ (Fin N)) := by
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [U, mul_comm]
    rw [hinner]
    change inner ℂ (b j) (b k) = (1 : Matrix (Fin d) (Fin d) ℂ) j k
    rw [(orthonormal_iff_ite.mp b.orthonormal) j k, Matrix.one_apply]
  have hMul := hasLaw_mulVec_isotropicComplexGaussian (v := 1) zero_le_one U hU
  have hComp := (hasLaw_sum_norm_sq_isotropicComplexGaussian_one d).comp hMul
  have hEq :
      (fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2) =
        (fun w : Fin d → ℂ ↦ ∑ j : Fin d, ‖w j‖ ^ 2) ∘ (fun z : Fin N → ℂ ↦ U *ᵥ z) := by
    funext z
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 z
    let y : Wᗮ := Wᗮ.orthogonalProjectionOnto x
    have hy_coe : (y : EuclideanSpace ℂ (Fin N)) = Wᗮ.starProjection x := rfl
    change ‖Wᗮ.starProjection x‖ ^ 2 = (fun w : Fin d → ℂ ↦ ∑ j : Fin d, ‖w j‖ ^ 2) (U *ᵥ z)
    rw [← hy_coe]
    change ‖y‖ ^ 2 = ∑ j : Fin d, ‖(U *ᵥ z) j‖ ^ 2
    rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply, Submodule.coe_inner, hy_coe,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (b j).2,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [U, x, mul_comm]
  rwa [hEq]

/-- For any deterministic proper complex subspace `W` of `EuclideanSpace ℂ (Fin N)` (`W ≠ ⊤`), the
squared norm `‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2` under `isotropicComplexGaussian (Fin N) 1`
has law `gammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1`. -/
theorem hasLaw_norm_sq_starProjection_orthogonal
    {N : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : W ≠ ⊤) :
    HasLaw (fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)
      (gammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1)
      (isotropicComplexGaussian (Fin N) 1) := by
  have hd_pos : 0 < Module.finrank ℂ Wᗮ := by
    by_contra h
    have hd0 : Module.finrank ℂ Wᗮ = 0 := Nat.eq_zero_of_not_pos h
    have hbot : Wᗮ = ⊥ := Submodule.finrank_eq_zero.mp hd0
    apply hW
    rw [← Submodule.orthogonal_orthogonal W]
    ext x
    refine ⟨fun _ ↦ trivial, fun _ y hy ↦ ?_⟩
    rw [hbot, Submodule.mem_bot] at hy
    subst hy
    simp
  have h2d : (0 : ℝ) < (2 : ℝ) * (Module.finrank ℂ Wᗮ : ℝ) := by positivity
  have hlaw := hasLaw_norm_sq_starProjection_orthogonal_chiSquared W
  have hshape : ((2 : ℝ) * (Module.finrank ℂ Wᗮ : ℝ)) / 2 = (Module.finrank ℂ Wᗮ : ℝ) := by
    ring
  have hrate : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
  rw [chiSquaredMeasure_eq_gammaMeasure h2d, hshape,
    gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 1 / 2), hrate] at hlaw
  exact hlaw

private lemma hasLaw_inv_norm_sq_starProjection_orthogonal
    {N : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : Module.finrank ℂ W + 2 ≤ N) :
    2 ≤ Module.finrank ℂ Wᗮ ∧
      HasLaw (fun z : Fin N → ℂ ↦ (‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)⁻¹)
        (inverseGammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1)
        (isotropicComplexGaussian (Fin N) 1) := by
  have hsum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hd2 : 2 ≤ Module.finrank ℂ Wᗮ := by omega
  have hWne : W ≠ ⊤ := by
    intro h
    subst h
    have hbot : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N)))ᗮ = ⊥ := by
      ext y
      rw [Submodule.mem_bot]
      refine ⟨fun hy ↦ inner_self_eq_zero.mp (hy y trivial), fun hy ↦ ?_⟩
      rw [hy]
      exact Submodule.zero_mem _
    rw [hbot, finrank_bot] at hd2
    omega
  have hX := hasLaw_norm_sq_starProjection_orthogonal W hWne
  have hd_pos : (0 : ℝ) < Module.finrank ℂ Wᗮ := by positivity
  have hmap :
      HasLaw (Inv.inv : ℝ → ℝ) (inverseGammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1)
        (gammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1) :=
    ⟨measurable_inv.aemeasurable, (inverseGammaMeasure_of_pos hd_pos zero_lt_one).symm⟩
  exact ⟨hd2, hmap.comp hX⟩

/-- When `Module.finrank ℂ W + 2 ≤ N`, the inverse squared norm
`(‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)⁻¹` is integrable under
`isotropicComplexGaussian (Fin N) 1`. -/
theorem integrable_inv_norm_sq_starProjection_isotropicComplexGaussian
    {N : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : Module.finrank ℂ W + 2 ≤ N) :
    Integrable (fun z : Fin N → ℂ ↦ (‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)⁻¹)
      (isotropicComplexGaussian (Fin N) 1) := by
  obtain ⟨hd2, hinv⟩ := hasLaw_inv_norm_sq_starProjection_orthogonal W hW
  have hd_pos : (0 : ℝ) < Module.finrank ℂ Wᗮ := by positivity
  have hint : Integrable (fun x : ℝ ↦ x) (inverseGammaMeasure (Module.finrank ℂ Wᗮ : ℝ) 1) := by
    simpa using (integrable_pow_inverseGammaMeasure_iff hd_pos zero_lt_one 1).2
      (by norm_num; exact_mod_cast (by omega : 1 < Module.finrank ℂ Wᗮ))
  exact hinv.integrable_fun_comp hint

/-- When `Module.finrank ℂ W + 2 ≤ N`, the expected inverse squared norm
`∫ z, (‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)⁻¹ ∂(isotropicComplexGaussian (Fin N) 1)`
equals `((N - Module.finrank ℂ W - 1 : ℕ) : ℝ)⁻¹`. -/
theorem integral_inv_norm_sq_starProjection_isotropicComplexGaussian
    {N : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : Module.finrank ℂ W + 2 ≤ N) :
    ∫ z : Fin N → ℂ, (‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2)⁻¹
        ∂isotropicComplexGaussian (Fin N) 1 =
      ((N - Module.finrank ℂ W - 1 : ℕ) : ℝ)⁻¹ := by
  have hsum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = N := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  obtain ⟨hd2, hinv⟩ := hasLaw_inv_norm_sq_starProjection_orthogonal W hW
  rw [hinv.integral_eq,
    integral_id_inverseGammaMeasure zero_lt_one
      (by exact_mod_cast (by omega : 1 < Module.finrank ℂ Wᗮ)),
    one_div]
  have hsub : Module.finrank ℂ Wᗮ - 1 = N - Module.finrank ℂ W - 1 := by omega
  rw [← hsub, Nat.cast_sub (by omega : 1 ≤ Module.finrank ℂ Wᗮ), Nat.cast_one]

end SubspaceProjectionLaw

/-! ### 2. Deterministic zero-forcing combining vector and orthogonal projection identity -/

section DeterministicZeroForcing

/-- The zero-forcing combining vector for user `k` associated with channel matrix
`A : Matrix (Fin N) (Fin p) ℂ` and column power scale `γ : Fin p → ℝ`. -/
def zfCombVec {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℂ) (γ : Fin p → ℝ) (k : Fin p) :
    Fin N → ℂ :=
  (γ k : ℂ) • (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ Pi.single k (1 : ℂ)))

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.zfCombVec`. -/
theorem zfCombVec_def {N p : ℕ} (A : Matrix (Fin N) (Fin p) ℂ) (γ : Fin p → ℝ) (k : Fin p) :
    zfCombVec A γ k = (γ k : ℂ) • (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ Pi.single k (1 : ℂ))) := by
  rfl

/-- The complex Euclidean subspace spanned by all columns of `A : Matrix (Fin N) (Fin (q + 1)) ℂ`
except column `k`. -/
def zfRestSubmodule {N q : ℕ} (A : Matrix (Fin N) (Fin (q + 1)) ℂ) (k : Fin (q + 1)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (fun i ↦ A i (k.succAbove r)))

/-- Unfolding lemma for `PaperLib.ProbabilityTheory.zfRestSubmodule`. -/
theorem zfRestSubmodule_def {N q : ℕ} (A : Matrix (Fin N) (Fin (q + 1)) ℂ) (k : Fin (q + 1)) :
    zfRestSubmodule A k =
      Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (fun i ↦ A i (k.succAbove r))) := by
  rfl

/-- If the columns of `A : Matrix (Fin N) (Fin p) ℂ` are `ℂ`-linearly independent, then the
Gram matrix `Aᴴ * A` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_self_of_linearIndependent
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j)) :
    (Aᴴ * A).PosDef := by
  refine Matrix.PosDef.conjTranspose_mul_self A fun x y hxy ↦ ?_
  have hsub : A *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hcomb : (∑ j : Fin p, (x - y) j • fun i : Fin N ↦ A i j) = 0 := by
    ext i
    have hi := congrFun hsub i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  have hzero : x - y = 0 := funext (Fintype.linearIndependent_iff.1 hA (x - y) hcomb)
  exact sub_eq_zero.mp hzero

/-- If the columns of `A : Matrix (Fin N) (Fin p) ℂ` are `ℂ`-linearly independent, then
`(Aᴴ * A).det` is a unit. -/
theorem isUnit_det_conjTranspose_mul_self_of_linearIndependent
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j)) :
    IsUnit (Aᴴ * A).det :=
  isUnit_iff_ne_zero.mpr (posDef_conjTranspose_mul_self_of_linearIndependent hA).det_pos.ne'

/-- Biorthogonality of the zero-forcing combining vector `zfCombVec A γ k` against column `ℓ` of
`A`: the Hermitian inner product `star (zfCombVec A γ k) ⬝ᵥ (fun i ↦ A i ℓ)` equals
`if k = ℓ then (γ k : ℂ) else 0`. -/
theorem dotProduct_star_zfCombVec
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j))
    (γ : Fin p → ℝ) (k ℓ : Fin p) :
    (star (zfCombVec A γ k) ⬝ᵥ fun i ↦ A i ℓ) = if k = ℓ then (γ k : ℂ) else 0 := by
  have hunit := isUnit_det_conjTranspose_mul_self_of_linearIndependent hA
  have h1 : Aᴴ *ᵥ (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ Pi.single k (1 : ℂ))) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  have hmul : Aᴴ *ᵥ zfCombVec A γ k = (γ k : ℂ) • Pi.single k (1 : ℂ) := by
    rw [zfCombVec_def, Matrix.mulVec_smul, h1]
  have hstar :
      (star (zfCombVec A γ k) ⬝ᵥ fun i ↦ A i ℓ) = star ((Aᴴ *ᵥ zfCombVec A γ k) ℓ) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum,
      star_mul, star_star]
  rw [hstar, hmul, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  by_cases hk : k = ℓ
  · subst hk; simp
  · have hlk : ℓ ≠ k := Ne.symm hk
    simp [hk, hlk]

/-- Diagonal biorthogonality of `zfCombVec A γ k`. -/
@[simp]
theorem dotProduct_star_zfCombVec_self
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j))
    (γ : Fin p → ℝ) (k : Fin p) :
    (star (zfCombVec A γ k) ⬝ᵥ fun i ↦ A i k) = (γ k : ℂ) := by
  rw [dotProduct_star_zfCombVec hA]; simp

/-- Off-diagonal biorthogonality of `zfCombVec A γ k` for `k ≠ ℓ`. -/
theorem dotProduct_star_zfCombVec_of_ne
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j))
    (γ : Fin p → ℝ) {k ℓ : Fin p} (hk : k ≠ ℓ) :
    (star (zfCombVec A γ k) ⬝ᵥ fun i ↦ A i ℓ) = 0 := by
  rw [dotProduct_star_zfCombVec hA]; simp [hk]

/-- Squared Euclidean norm identity for `zfCombVec A γ k`: when the columns of `A` are linearly
independent, `∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 = (γ k) ^ 2 * (((Aᴴ * A)⁻¹) k k).re`. -/
theorem sum_norm_sq_zfCombVec
    {N p : ℕ} {A : Matrix (Fin N) (Fin p) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ A i j))
    (γ : Fin p → ℝ) (k : Fin p) :
    ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 = (γ k) ^ 2 * (((Aᴴ * A)⁻¹) k k).re := by
  let w : Fin N → ℂ := zfCombVec A γ k
  let u : Fin p → ℂ := (Aᴴ * A)⁻¹ *ᵥ Pi.single k (1 : ℂ)
  have hnormC : ((∑ i : Fin N, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    rw [Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply,
      mul_comm]
  have hw_eq : w = (γ k : ℂ) • (A *ᵥ u) := rfl
  have hdot : star w ⬝ᵥ w = (γ k : ℂ) ^ 2 * ((Aᴴ * A)⁻¹) k k := by
    nth_rw 2 [hw_eq]
    rw [dotProduct_smul, smul_eq_mul]
    have hmul : star w ⬝ᵥ (A *ᵥ u) = ∑ ℓ : Fin p, (star w ⬝ᵥ fun i ↦ A i ℓ) * u ℓ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hdot_k : ∀ ℓ : Fin p, (star w ⬝ᵥ fun i ↦ A i ℓ) = if k = ℓ then (γ k : ℂ) else 0 :=
      dotProduct_star_zfCombVec hA γ k
    rw [hmul]
    simp_rw [hdot_k]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have huk : u k = ((Aᴴ * A)⁻¹) k k := by simp [u]
    rw [huk]
    ring
  have hre := congrArg Complex.re (hnormC.trans hdot)
  have hsqC : (γ k : ℂ) ^ 2 = ((γ k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.ofReal_re, hsqC, Complex.re_ofReal_mul] at hre
  exact hre

/-- The lifted zero-forcing combining vector `WithLp.toLp 2 (zfCombVec A γ k)` lies in the
orthogonal complement `(zfRestSubmodule A k)ᗮ`. -/
theorem toLp_zfCombVec_mem_orthogonal_zfRestSubmodule
    {N q : ℕ} {A : Matrix (Fin N) (Fin (q + 1)) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ A i j))
    (γ : Fin (q + 1) → ℝ) (k : Fin (q + 1)) :
    WithLp.toLp 2 (zfCombVec A γ k) ∈ (zfRestSubmodule A k)ᗮ := by
  rw [zfRestSubmodule_def, Submodule.mem_orthogonal]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩
    rw [inner_eq_zero_symm, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact dotProduct_star_zfCombVec_of_ne hA γ (Fin.succAbove_ne k r).symm
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]

/-- Orthogonal projection representation of `zfCombVec A γ k` onto `(zfRestSubmodule A k)ᗮ` and the
exact scalar normalization identity `star c * ‖p‖ ^ 2 = γ k`. -/
theorem toLp_zfCombVec_eq_smul_starProjection
    {N q : ℕ} {A : Matrix (Fin N) (Fin (q + 1)) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ A i j))
    (γ : Fin (q + 1) → ℝ) (k : Fin (q + 1)) :
    let p := (zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))
    let c : ℂ := (γ k : ℂ) * ((Aᴴ * A)⁻¹) k k
    WithLp.toLp 2 (zfCombVec A γ k) = c • p ∧
      star c * ((‖p‖ ^ 2 : ℝ) : ℂ) = (γ k : ℂ) := by
  intro p c
  let w : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (zfCombVec A γ k)
  let ak : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i ↦ A i k)
  let ar : Fin q → EuclideanSpace ℂ (Fin N) :=
    fun r ↦ WithLp.toLp 2 (fun i ↦ A i (k.succAbove r))
  let u : Fin (q + 1) → ℂ := (Aᴴ * A)⁻¹ *ᵥ Pi.single k (1 : ℂ)
  have huk : u k = ((Aᴴ * A)⁻¹) k k := by simp [u]
  have hdecomp : w - c • ak = ∑ r : Fin q, ((γ k : ℂ) * u (k.succAbove r)) • ar r := by
    ext i
    have hmul :
        (A *ᵥ u) i = u k * A i k + ∑ r : Fin q, u (k.succAbove r) * A i (k.succAbove r) := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using
        (Fin.sum_univ_succAbove (fun ℓ : Fin (q + 1) ↦ u ℓ * A i ℓ) k)
    have hw_i : w.ofLp i = (γ k : ℂ) * (A *ᵥ u) i := by simp [w, zfCombVec_def, u, smul_eq_mul]
    have hsum_eq :
        (γ k : ℂ) * ∑ r : Fin q, u (k.succAbove r) * A i (k.succAbove r) =
          ∑ r : Fin q, ((γ k : ℂ) * u (k.succAbove r)) * A i (k.succAbove r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ak, ar, c]
    rw [hw_i, hmul, huk, mul_add, hsum_eq]
    ring
  have hv_mem : c • ak - w ∈ zfRestSubmodule A k := by
    have hw_mem : w - c • ak ∈ zfRestSubmodule A k := by
      rw [hdecomp]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [← neg_sub w (c • ak)]; exact Submodule.neg_mem _ hw_mem
  have hw_orth : w ∈ (zfRestSubmodule A k)ᗮ := toLp_zfCombVec_mem_orthogonal_zfRestSubmodule hA γ k
  have hv_orth : c • ak - w ∈ (zfRestSubmodule A k)ᗮᗮ := Submodule.le_orthogonal_orthogonal _ hv_mem
  have hw_eq : w = c • p := by
    have hproj : (zfRestSubmodule A k)ᗮ.starProjection (c • ak) = w :=
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_orth
        fun z hz ↦ inner_eq_zero_symm.mp (hv_orth z hz)
    simpa only [map_smul] using hproj.symm
  refine ⟨hw_eq, ?_⟩
  have hinner1 : inner ℂ w ak = (γ k : ℂ) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact dotProduct_star_zfCombVec_self hA γ k
  have hinner2 : inner ℂ w ak = star c * ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw_eq, inner_smul_left]
    congr 1
    have hp_orth : p ∈ (zfRestSubmodule A k)ᗮ :=
      Submodule.coe_mem ((zfRestSubmodule A k)ᗮ.orthogonalProjectionOnto ak)
    have hsub_orth : ak - p ∈ (zfRestSubmodule A k)ᗮᗮ :=
      Submodule.sub_starProjection_mem_orthogonal ak
    have hak_split : p + (ak - p) = ak := add_sub_cancel p ak
    have h1 : inner ℂ p (p + (ak - p)) = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_right, hsub_orth p hp_orth, add_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    rwa [hak_split] at h1
  exact hinner2.symm.trans hinner1

/-- Orthogonal projection formula for the squared Euclidean norm of `zfCombVec A γ k`: when the
columns of `A` are linearly independent and `∀ j, 0 < γ j`, `∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2`
equals `(γ k) ^ 2 / ‖(zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))‖ ^ 2`. -/
theorem sum_norm_sq_zfCombVec_eq_div_norm_sq_starProjection
    {N q : ℕ} {A : Matrix (Fin N) (Fin (q + 1)) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ A i j))
    {γ : Fin (q + 1) → ℝ} (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 =
      (γ k) ^ 2 / ‖(zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))‖ ^ 2 := by
  obtain ⟨hw_eq, hsc⟩ := toLp_zfCombVec_eq_smul_starProjection hA γ k
  set p := (zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))
  set c : ℂ := (γ k : ℂ) * ((Aᴴ * A)⁻¹) k k
  have hnorm_mul : ‖c‖ * ‖p‖ ^ 2 = γ k := by
    have h := congrArg norm hsc
    simpa [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hγ k).le] using h
  have hp_ne : ‖p‖ ≠ 0 := by
    intro hp0
    rw [hp0, sq, mul_zero, mul_zero] at hnorm_mul
    linarith [hγ k]
  have hw_norm_sq : ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 = ‖c‖ ^ 2 * ‖p‖ ^ 2 := by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ ‖v‖ ^ 2) hw_eq
    rw [EuclideanSpace.norm_sq_eq, norm_smul, mul_pow] at h
    simpa using h
  have hpow : ‖c‖ ^ 2 * ‖p‖ ^ 4 = γ k ^ 2 := by
    have h1 : ‖c‖ ^ 2 * ‖p‖ ^ 4 = (‖c‖ * ‖p‖ ^ 2) ^ 2 := by ring
    rw [h1, hnorm_mul]
  rw [hw_norm_sq]
  field_simp [hp_ne]
  exact hpow

/-- Orthogonal projection identity for the inverse Gram diagonal entry `(((Aᴴ * A)⁻¹) k k).re`:
when the columns of `A` are linearly independent and `∀ j, 0 < γ j`,
`(((Aᴴ * A)⁻¹) k k).re = (γ k)⁻¹ * (‖(zfRestSubmodule A k)ᗮ.starProjection ...‖ ^ 2)⁻¹`. -/
theorem inv_gram_diag_re_eq_mul_inv_norm_sq_starProjection
    {N q : ℕ} {A : Matrix (Fin N) (Fin (q + 1)) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ A i j))
    {γ : Fin (q + 1) → ℝ} (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    (((Aᴴ * A)⁻¹) k k).re =
      (γ k)⁻¹ *
        (‖(zfRestSubmodule A k)ᗮ.starProjection
          (WithLp.toLp 2 (fun i ↦ (Real.sqrt (γ k))⁻¹ • A i k))‖ ^ 2)⁻¹ := by
  have h1 := sum_norm_sq_zfCombVec hA γ k
  have h2 := sum_norm_sq_zfCombVec_eq_div_norm_sq_starProjection hA hγ k
  have hγ_pos : 0 < γ k := hγ k
  have hγ_ne : γ k ≠ 0 := hγ_pos.ne'
  have hdiag :
      (((Aᴴ * A)⁻¹) k k).re =
        (‖(zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))‖ ^ 2)⁻¹ := by
    have hsq : (γ k) ^ 2 * (((Aᴴ * A)⁻¹) k k).re =
        (γ k) ^ 2 *
          (‖(zfRestSubmodule A k)ᗮ.starProjection (WithLp.toLp 2 (fun i ↦ A i k))‖ ^ 2)⁻¹ := by
      rw [← h1, h2, div_eq_mul_inv]
    exact mul_left_cancel₀ (pow_ne_zero 2 hγ_ne) hsq
  have hscale :
      WithLp.toLp 2 (fun i ↦ (Real.sqrt (γ k))⁻¹ • A i k) =
        (((Real.sqrt (γ k))⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun i ↦ A i k) := by
    ext i; simp [smul_eq_mul]
  rw [hdiag, hscale, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (γ k))), mul_pow, inv_pow,
    Real.sq_sqrt hγ_pos.le, mul_inv, inv_inv]
  field_simp [hγ_ne]

/-- The dimension of `zfRestSubmodule A k` is at most `q`. -/
theorem finrank_zfRestSubmodule_le
    {N q : ℕ} (A : Matrix (Fin N) (Fin (q + 1)) ℂ) (k : Fin (q + 1)) :
    Module.finrank ℂ (zfRestSubmodule A k) ≤ q := by
  rw [zfRestSubmodule_def]
  let f : Fin q → EuclideanSpace ℂ (Fin N) :=
    fun r ↦ WithLp.toLp 2 (fun i ↦ A i (k.succAbove r))
  exact (finrank_span_le_card _).trans
    (by simpa [f] using Finset.card_image_le (f := f) (s := Finset.univ))

private lemma linearIndependent_toLp {N q : ℕ} {u : Fin q → Fin N → ℂ}
    (hu : LinearIndependent ℂ u) :
    LinearIndependent ℂ (fun r : Fin q ↦ (WithLp.toLp 2 (u r) : EuclideanSpace ℂ (Fin N))) :=
  ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap.linearIndependent_iff
    (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.ker).2 hu

/-- When the columns of `A : Matrix (Fin N) (Fin (q + 1)) ℂ` are linearly independent,
`zfRestSubmodule A k` has dimension `q`. -/
theorem finrank_zfRestSubmodule_eq
    {N q : ℕ} {A : Matrix (Fin N) (Fin (q + 1)) ℂ}
    (hA : LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ A i j))
    (k : Fin (q + 1)) :
    Module.finrank ℂ (zfRestSubmodule A k) = q := by
  rw [zfRestSubmodule_def]
  exact (finrank_span_eq_card
    (linearIndependent_toLp (hA.comp k.succAbove k.succAbove_right_injective))).trans
    (Fintype.card_fin q)

end DeterministicZeroForcing

/-! ### 3. Almost-sure full column rank and exact inverse-Gram moments -/

section RandomZeroForcingMoments

private lemma continuous_matrix_det {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (Matrix.det : Matrix n n ℂ → ℂ) := by
  have hdet : (Matrix.det : Matrix n n ℂ → ℂ) =
      fun A ↦ ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, A (σ i) i :=
    funext Matrix.det_apply
  rw [hdet]
  fun_prop

private lemma measurable_matrix_inv {n : Type*} [Fintype n] [DecidableEq n] :
    Measurable (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine (measurable_inv.comp continuous_matrix_det.measurable).mul ?_
  have hadj : Continuous (fun M : Matrix n n ℂ ↦ M.adjugate i j) := by
    have hadj_eq : (fun M : Matrix n n ℂ ↦ M.adjugate i j) =
        fun M ↦ (M.updateRow j (Pi.single i 1)).det :=
      funext fun M ↦ Matrix.adjugate_apply M i j
    rw [hadj_eq]
    refine continuous_matrix_det.comp (continuous_pi fun r ↦ continuous_pi fun s ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [hr, ne_eq, not_false_eq_true, Matrix.updateRow_ne]
      exact (continuous_apply s).comp (continuous_apply r)
  exact hadj.measurable

private lemma measurable_gram_inv {N p : ℕ} :
    Measurable (fun A : Matrix (Fin N) (Fin p) ℂ ↦ (Aᴴ * A)⁻¹) := by
  refine measurable_matrix_inv.comp ?_
  rw [Matrix.measurable_iff]
  intro a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun m _ ↦
    (continuous_star.measurable.comp (Matrix.measurable_apply (i := m) (j := a))).mul
      (Matrix.measurable_apply (i := m) (j := b))

private lemma measurable_zfCombVec {N p : ℕ} (γ : Fin p → ℝ) (k : Fin p) (i : Fin N) :
    Measurable (fun A : Matrix (Fin N) (Fin p) ℂ ↦ zfCombVec A γ k i) := by
  simp only [zfCombVec_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  refine (Matrix.measurable_apply (i := i) (j := r)).mul ?_
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  exact ((Matrix.measurable_apply (i := r) (j := s)).comp measurable_gram_inv).mul measurable_const

private lemma measurable_sum_norm_sq_zfCombVec {N p : ℕ} (γ : Fin p → ℝ) (k : Fin p) :
    Measurable (fun A : Matrix (Fin N) (Fin p) ℂ ↦ ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.pow_const (continuous_norm.measurable.comp (measurable_zfCombVec γ k i)) 2

private def leftInvProj {N q : ℕ} (u : Fin q → Fin N → ℂ) (v : Fin N → ℂ) : Fin N → ℂ :=
  let A : Matrix (Fin N) (Fin q) ℂ := Matrix.of fun i r ↦ u r i
  v - A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v))

private lemma measurable_leftInvProj (N q : ℕ) :
    Measurable (fun p : (Fin q → Fin N → ℂ) × (Fin N → ℂ) ↦ leftInvProj p.1 p.2) := by
  let fst : (Fin q → Fin N → ℂ) × (Fin N → ℂ) → (Fin q → Fin N → ℂ) := Prod.fst
  let snd : (Fin q → Fin N → ℂ) × (Fin N → ℂ) → (Fin N → ℂ) := Prod.snd
  have hfst : Measurable fst := measurable_fst
  have hsnd : Measurable snd := measurable_snd
  have hA : Measurable (fun u : Fin q → Fin N → ℂ ↦ (Matrix.of fun i r ↦ u r i)) := by
    rw [Matrix.measurable_iff]
    intro i r
    exact (measurable_pi_apply i).comp (measurable_pi_apply r)
  have hinv : Measurable (fun u : Fin q → Fin N → ℂ ↦
      ((Matrix.of fun i r ↦ u r i)ᴴ * (Matrix.of fun i r ↦ u r i))⁻¹) :=
    measurable_gram_inv.comp hA
  rw [measurable_pi_iff]
  intro i
  simp only [leftInvProj, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  refine ((measurable_pi_apply i).comp hsnd).sub ?_
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  refine ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp hfst)).mul ?_
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  refine ((Matrix.measurable_apply (i := r) (j := s)).comp (hinv.comp hfst)).mul ?_
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  exact (continuous_star.measurable.comp
    ((measurable_pi_apply m).comp ((measurable_pi_apply s).comp hfst))).mul
    ((measurable_pi_apply m).comp hsnd)

private lemma leftInvProj_eq_zero_iff {N q : ℕ} {u : Fin q → Fin N → ℂ}
    (hu : LinearIndependent ℂ u) (v : Fin N → ℂ) :
    leftInvProj u v = 0 ↔ v ∈ Submodule.span ℂ (Set.range u) := by
  let A : Matrix (Fin N) (Fin q) ℂ := Matrix.of fun i r ↦ u r i
  have hA : LinearIndependent ℂ (fun r : Fin q ↦ fun i : Fin N ↦ A i r) := hu
  have hunit := isUnit_det_conjTranspose_mul_self_of_linearIndependent hA
  constructor
  · intro hv
    have hveq : v = A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v)) := sub_eq_zero.mp hv
    rw [hveq]
    have hcomb :
        A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v)) =
          ∑ r : Fin q, (((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v)) r) • u r := by
      ext i; simp [A, Matrix.mulVec, dotProduct, mul_comm]
    rw [hcomb]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro hv
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
    obtain ⟨c, rfl⟩ := hv
    have hsum_eq : (c.sum fun r a ↦ a • u r) = ∑ r : Fin q, c r • u r :=
      Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul ℂ _)
    have hveq : (∑ r : Fin q, c r • u r) = A *ᵥ c := by
      ext i; simp [A, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum_eq, hveq]
    have h1 : Aᴴ *ᵥ (A *ᵥ c) = (Aᴴ * A) *ᵥ c := by rw [Matrix.mulVec_mulVec]
    have h2 : (Aᴴ * A)⁻¹ *ᵥ ((Aᴴ * A) *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    change A *ᵥ c - A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ (A *ᵥ c))) = 0
    rw [h1, h2, sub_self]

private lemma toLp_leftInvProj_eq_starProjection {N q : ℕ} {u : Fin q → Fin N → ℂ}
    (hu : LinearIndependent ℂ u) (v : Fin N → ℂ) :
    WithLp.toLp 2 (leftInvProj u v) =
      (Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (u r)))ᗮ.starProjection
        (WithLp.toLp 2 v) := by
  let A : Matrix (Fin N) (Fin q) ℂ := Matrix.of fun i r ↦ u r i
  have hA : LinearIndependent ℂ (fun r : Fin q ↦ fun i : Fin N ↦ A i r) := hu
  have hunit := isUnit_det_conjTranspose_mul_self_of_linearIndependent hA
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
    Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (u r))
  let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  let p : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (leftInvProj u v)
  have hp_orth : p ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, rfl⟩
      rw [inner_eq_zero_symm, EuclideanSpace.inner_toLp_toLp]
      have h1 : Aᴴ *ᵥ (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v))) = Aᴴ *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
          Matrix.one_mulVec]
      have hAh : Aᴴ *ᵥ leftInvProj u v = 0 := by
        change Aᴴ *ᵥ (v - A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v))) = 0
        rw [Matrix.mulVec_sub, h1, sub_self]
      have hr := congrFun hAh r
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrArg star hr
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a _ _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hsub_mem : x - p ∈ W := by
    have hsub_eq : x - p = WithLp.toLp 2 (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v))) := by
      ext i
      dsimp only [x, p, leftInvProj, A]
      simp only [PiLp.sub_apply, Pi.sub_apply, sub_sub_cancel]
    have hcomb :
        WithLp.toLp 2 (A *ᵥ ((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v))) =
          ∑ r : Fin q, (((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ v)) r) •
            (WithLp.toLp 2 (u r) : EuclideanSpace ℂ (Fin N)) := by
      ext i; simp [A, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsub_eq, hcomb]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hsub_orth : x - p ∈ Wᗮᗮ := Submodule.le_orthogonal_orthogonal W hsub_mem
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_orth
    fun w hw ↦ inner_eq_zero_symm.mp (hsub_orth w hw)).symm

private lemma linearIndependent_iff_det_conjTranspose_mul_self_ne_zero
    {N q : ℕ} (u : Fin q → Fin N → ℂ) :
    LinearIndependent ℂ u ↔
      ((Matrix.of fun i r ↦ u r i)ᴴ * (Matrix.of fun i r ↦ u r i)).det ≠ 0 := by
  let A : Matrix (Fin N) (Fin q) ℂ := Matrix.of fun i r ↦ u r i
  refine ⟨fun hu ↦ (isUnit_det_conjTranspose_mul_self_of_linearIndependent hu).ne_zero,
    fun hdet ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : A *ᵥ c = 0 := by
    ext i; simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  have hgram : (Aᴴ * A) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  have hunit : IsUnit (Aᴴ * A).det := isUnit_iff_ne_zero.mpr hdet
  have hc_eq : c = (Aᴴ * A)⁻¹ *ᵥ ((Aᴴ * A) *ᵥ c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  intro i
  rw [hc_eq, hgram, Matrix.mulVec_zero, Pi.zero_apply]

private lemma measurableSet_linearIndependent (N q : ℕ) :
    MeasurableSet {u : Fin q → Fin N → ℂ | LinearIndependent ℂ u} := by
  simp_rw [linearIndependent_iff_det_conjTranspose_mul_self_ne_zero]
  have hcont : Continuous (fun u : Fin q → Fin N → ℂ ↦
      ((Matrix.of fun i r ↦ u r i)ᴴ * (Matrix.of fun i r ↦ u r i)).det) := by
    refine continuous_matrix_det.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    fun_prop
  exact (isOpen_ne.preimage hcont).measurableSet

private lemma indepFun_precomp_singleton_of_iIndepFun
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {X : ι → Ω → E}
    (hind : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    {f : κ → ι} {k : ι} (hfk : ∀ r, f r ≠ k) :
    IndepFun (fun ω r ↦ X (f r) ω) (X k) P := by
  have hdisj : Disjoint (Set.range f) ({k} : Set ι) := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨r, hr⟩
    exact hfk r hr
  have hset := hind.indepFun_set (Set.range f) ({k} : Set ι) hdisj hX_meas
  exact hset.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (⟨f r, ⟨r, rfl⟩⟩ : _))
    (measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : _))

private lemma ae_linearIndependent_of_measurable_columns
    {N : ℕ} : ∀ {p : ℕ}, p ≤ N →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {X : Fin p → Ω → (Fin N → ℂ)} {γ : Fin p → ℝ},
      iIndepFun X P → (∀ j, Measurable (X j)) →
      (∀ j, HasLaw (X j) (isotropicComplexGaussian (Fin N) (γ j)) P) →
      (∀ j, 0 < γ j) →
      ∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin p ↦ X j ω)
  | 0, _, _, _, _, _, _, _, _, _, _ => ae_of_all _ fun _ ↦ linearIndependent_empty_type
  | q + 1, hq1, Ω, _, P, X, γ, hind, hX_meas, hX, hγ => by
    have : IsProbabilityMeasure P := hind.isProbabilityMeasure
    let X_init : Fin q → Ω → (Fin N → ℂ) := fun r ↦ X r.castSucc
    let Y_init : Ω → (Fin q → Fin N → ℂ) := fun ω r ↦ X_init r ω
    let X_last : Ω → (Fin N → ℂ) := X (Fin.last q)
    have h_init : ∀ᵐ ω ∂P, LinearIndependent ℂ (Y_init ω) :=
      ae_linearIndependent_of_measurable_columns (Nat.le_of_succ_le hq1)
        (hind.precomp (@Fin.castSucc_injective q))
        (fun r ↦ hX_meas r.castSucc) (fun r ↦ hX r.castSucc) (fun r ↦ hγ r.castSucc)
    have hind_pair : IndepFun Y_init X_last P :=
      indepFun_precomp_singleton_of_iIndepFun hind hX_meas fun r ↦ (Fin.castSucc_lt_last r).ne
    have hY_meas : Measurable Y_init := measurable_pi_iff.mpr fun r ↦ hX_meas r.castSucc
    let S_bad : Set ((Fin q → Fin N → ℂ) × (Fin N → ℂ)) := {p | leftInvProj p.1 p.2 = 0}
    have hS_bad : MeasurableSet S_bad :=
      (measurableSet_singleton (0 : Fin N → ℂ)).preimage (measurable_leftInvProj N q)
    let μ_init : Measure (Fin q → Fin N → ℂ) := P.map Y_init
    let μ_last : Measure (Fin N → ℂ) := isotropicComplexGaussian (Fin N) (γ (Fin.last q))
    have hμ_init_li : ∀ᵐ u ∂μ_init, LinearIndependent ℂ u :=
      (ae_map_iff hY_meas.aemeasurable (measurableSet_linearIndependent N q)).2 h_init
    have h_prod_null : (μ_init.prod μ_last) S_bad = 0 := by
      rw [Measure.prod_apply hS_bad]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hμ_init_li] with u hu
      have hpre : Prod.mk u ⁻¹' S_bad = (Submodule.span ℂ (Set.range u) : Set (Fin N → ℂ)) := by
        ext v; exact leftInvProj_eq_zero_iff hu v
      have hne_top : Submodule.span ℂ (Set.range u) ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = q :=
          (finrank_span_eq_card hu).trans (Fintype.card_fin q)
        have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = N := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        omega
      rw [hpre]
      exact measure_submodule_isotropicComplexGaussian_eq_zero (hγ (Fin.last q)) _ hne_top
    have h_pair_map : P.map (fun ω ↦ (Y_init ω, X_last ω)) = μ_init.prod μ_last := by
      rw [hind_pair.map_prod_eq_prod_map_map hY_meas.aemeasurable
        (hX_meas (Fin.last q)).aemeasurable, (hX (Fin.last q)).map_eq]
    have h_bad_ae : ∀ᵐ ω ∂P, leftInvProj (Y_init ω) (X_last ω) ≠ 0 := by
      simp only [ae_iff, Classical.not_not]
      have hmeas_comp : Measurable (fun ω ↦ (Y_init ω, X_last ω)) :=
        hY_meas.prodMk (hX_meas (Fin.last q))
      have hpre_eq :
          {ω | leftInvProj (Y_init ω) (X_last ω) = 0} =
            (fun ω ↦ (Y_init ω, X_last ω)) ⁻¹' S_bad := rfl
      rw [hpre_eq, ← Measure.map_apply hmeas_comp hS_bad, h_pair_map, h_prod_null]
    filter_upwards [h_init, h_bad_ae] with ω hω_init hω_bad
    have hnot_mem : X_last ω ∉ Submodule.span ℂ (Set.range (Y_init ω)) := by
      rwa [← leftInvProj_eq_zero_iff hω_init]
    have hsnoc : Fin.snoc (Y_init ω) (X_last ω) = fun j : Fin (q + 1) ↦ X j ω :=
      Fin.snoc_init_self (fun j ↦ X j ω)
    rw [← hsnoc]
    exact hω_init.finSnoc hnot_mem

/-- When `p ≤ N`, an `N × p` complex random matrix `Z` whose columns are mutually independent
with laws `isotropicComplexGaussian (Fin N) (γ j)` (`∀ j, 0 < γ j`) has `ℂ`-linearly independent
columns almost surely. -/
theorem ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N p : ℕ} (hp : p ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin p) ℂ} {γ : Fin p → ℝ}
    (hind : iIndepFun (fun j : Fin p ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin p, HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin p, 0 < γ j) :
    ∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin p ↦ fun i : Fin N ↦ Z ω i j) := by
  let X : Fin p → Ω → (Fin N → ℂ) := fun j ↦ (hZ j).aemeasurable.mk (fun ω i ↦ Z ω i j)
  have hae : ∀ j : Fin p, (fun ω i ↦ Z ω i j) =ᵐ[P] X j := fun j ↦ (hZ j).aemeasurable.ae_eq_mk
  have hX_li : ∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin p ↦ X j ω) :=
    ae_linearIndependent_of_measurable_columns hp (hind.congr hae)
      (fun j ↦ (hZ j).aemeasurable.measurable_mk) (fun j ↦ (hZ j).congr (hae j).symm) hγ
  have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin p, (fun i ↦ Z ω i j) = X j ω := ae_all_iff.mpr hae
  filter_upwards [hX_li, hae_all] with ω hω_li hω_eq
  simpa [funext hω_eq] using hω_li

/-- When `p ≤ N`, the Gram matrix `(Z ω)ᴴ * Z ω` of an `N × p` matrix with independent proper
complex Gaussian columns (`∀ j, 0 < γ j`) is Hermitian positive definite almost surely. -/
theorem ae_posDef_conjTranspose_mul_self_of_iIndepFun_isotropicComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N p : ℕ} (hp : p ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin p) ℂ} {γ : Fin p → ℝ}
    (hind : iIndepFun (fun j : Fin p ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin p, HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin p, 0 < γ j) :
    ∀ᵐ ω ∂P, ((Z ω)ᴴ * Z ω).PosDef := by
  filter_upwards [ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian
    hp hind hZ hγ] with ω hω
  exact posDef_conjTranspose_mul_self_of_linearIndependent hω

private lemma hasLaw_inv_sqrt_smul_isotropicComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Ω → Fin N → ℂ} {v : ℝ}
    (hY : HasLaw Y (isotropicComplexGaussian (Fin N) v) P) (hv : 0 < v) :
    HasLaw (fun ω i ↦ (Real.sqrt v)⁻¹ • Y ω i) (isotropicComplexGaussian (Fin N) 1) P := by
  let L : Matrix (Fin N) (Fin N) ℂ := (((Real.sqrt v)⁻¹ : ℝ) : ℂ) • 1
  have hcov : L * ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Lᴴ =
      ((1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp only [L, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq : (Real.sqrt v)⁻¹ * (v * (Real.sqrt v)⁻¹) = 1 := by
      calc
        (Real.sqrt v)⁻¹ * (v * (Real.sqrt v)⁻¹) =
            (Real.sqrt v)⁻¹ * (Real.sqrt v ^ 2 * (Real.sqrt v)⁻¹) := by rw [Real.sq_sqrt hv.le]
        _ = 1 := by field_simp [hs]
    rw [hsq, Complex.ofReal_one]
  rw [isotropicComplexGaussian_def] at hY
  have haff := hY.affine_properComplexGaussianMeasure (posSemidef_smul_one_complex hv.le) L 0
  have hfun : (fun ω ↦ L *ᵥ Y ω + 0) = fun ω i ↦ (Real.sqrt v)⁻¹ • Y ω i := by
    funext ω i; simp [L, Matrix.smul_mulVec]
  rwa [hfun, Matrix.mulVec_zero, zero_add, hcov, ← isotropicComplexGaussian_def] at haff

private lemma integrable_and_integral_inv_gram_diag_re_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    Integrable (fun ω ↦ (((Z ω)ᴴ * Z ω)⁻¹ k k).re) P ∧
      ∫ ω, (((Z ω)ᴴ * Z ω)⁻¹ k k).re ∂P = (γ k * ((N - (q + 1) : ℕ) : ℝ))⁻¹ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X : Fin (q + 1) → Ω → (Fin N → ℂ) := fun j ↦ (hZ j).aemeasurable.mk (fun ω i ↦ Z ω i j)
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ (hZ j).aemeasurable.measurable_mk
  have hae : ∀ j : Fin (q + 1), (fun ω i ↦ Z ω i j) =ᵐ[P] X j :=
    fun j ↦ (hZ j).aemeasurable.ae_eq_mk
  let Y_rest : Ω → (Fin q → Fin N → ℂ) := fun ω r ↦ X (k.succAbove r) ω
  let Y_k : Ω → (Fin N → ℂ) := fun ω i ↦ (((Real.sqrt (γ k))⁻¹ : ℝ) : ℂ) * X k ω i
  have hY_rest_meas : Measurable Y_rest := measurable_pi_iff.mpr fun r ↦ hX_meas (k.succAbove r)
  have hY_k_meas : Measurable Y_k :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp (hX_meas k))
  have hind_pair : IndepFun Y_rest Y_k P :=
    (indepFun_precomp_singleton_of_iIndepFun (hind.congr hae) hX_meas (Fin.succAbove_ne k)).comp
      measurable_id (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hY_k_law : HasLaw Y_k (isotropicComplexGaussian (Fin N) 1) P := by
    have h0 := hasLaw_inv_sqrt_smul_isotropicComplexGaussian ((hZ k).congr (hae k).symm) (hγ k)
    simpa [Y_k, Complex.real_smul] using h0
  let μ_rest : Measure (Fin q → Fin N → ℂ) := P.map Y_rest
  let μ_k : Measure (Fin N → ℂ) := isotropicComplexGaussian (Fin N) 1
  have h_prod : P.map (fun ω ↦ (Y_rest ω, Y_k ω)) = μ_rest.prod μ_k :=
    (hind_pair.map_prod_eq_prod_map_map hY_rest_meas.aemeasurable hY_k_meas.aemeasurable).trans
      (by rw [hY_k_law.map_eq])
  let g : (Fin q → Fin N → ℂ) × (Fin N → ℂ) → ℝ :=
    fun p ↦ (∑ i : Fin N, ‖leftInvProj p.1 p.2 i‖ ^ 2)⁻¹
  have hg_meas : Measurable g :=
    Measurable.inv <| Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.pow_const (continuous_norm.measurable.comp
        ((measurable_pi_apply i).comp (measurable_leftInvProj N q))) 2
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h_rest_li : ∀ᵐ u ∂μ_rest, LinearIndependent ℂ u := by
    have hP_li : ∀ᵐ ω ∂P, LinearIndependent ℂ (Y_rest ω) :=
      ae_linearIndependent_of_measurable_columns (by omega : q ≤ N)
        ((hind.congr hae).precomp k.succAbove_right_injective)
        (fun r ↦ hX_meas (k.succAbove r)) (fun r ↦ (hZ (k.succAbove r)).congr (hae _).symm)
        (fun r ↦ hγ (k.succAbove r))
    exact (ae_map_iff hY_rest_meas.aemeasurable (measurableSet_linearIndependent N q)).2 hP_li
  have h_inner_eq :
      ∀ u : Fin q → Fin N → ℂ, LinearIndependent ℂ u → ∀ v : Fin N → ℂ,
        g (u, v) =
          (‖(Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (u r)))ᗮ.starProjection
            (WithLp.toLp 2 v)‖ ^ 2)⁻¹ := by
    intro u hu v
    have hp := toLp_leftInvProj_eq_starProjection hu v
    have hnorm := congrArg (fun x : EuclideanSpace ℂ (Fin N) ↦ ‖x‖ ^ 2) hp
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [g, hnorm]
  have h_inner_int :
      ∀ u : Fin q → Fin N → ℂ, LinearIndependent ℂ u →
        ∫ v, g (u, v) ∂μ_k = ((N - (q + 1) : ℕ) : ℝ)⁻¹ := by
    intro u hu
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (u r))
    have hW_fin : Module.finrank ℂ W = q :=
      (finrank_span_eq_card (linearIndependent_toLp hu)).trans (Fintype.card_fin q)
    have hint := integral_inv_norm_sq_starProjection_isotropicComplexGaussian W (by omega)
    have hsub : N - Module.finrank ℂ W - 1 = N - (q + 1) := by omega
    rw [hsub] at hint
    simpa [h_inner_eq u hu] using hint
  have h_lint :
      ∫⁻ p, ENNReal.ofReal (g p) ∂(μ_rest.prod μ_k) =
        ENNReal.ofReal (((N - (q + 1) : ℕ) : ℝ)⁻¹) := by
    rw [lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable]
    have hae_lint :
        (fun u ↦ ∫⁻ v, ENNReal.ofReal (g (u, v)) ∂μ_k) =ᵐ[μ_rest]
          fun _ ↦ ENNReal.ofReal (((N - (q + 1) : ℕ) : ℝ)⁻¹) := by
      filter_upwards [h_rest_li] with u hu
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
        Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (u r))
      have hW_fin : Module.finrank ℂ W = q :=
        (finrank_span_eq_card (linearIndependent_toLp hu)).trans (Fintype.card_fin q)
      have hint_u : Integrable (fun v ↦ g (u, v)) μ_k := by
        simpa [h_inner_eq u hu] using
          integrable_inv_norm_sq_starProjection_isotropicComplexGaussian W (by omega)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun v ↦ hg_nonneg (u, v)),
        h_inner_int u hu]
    rw [lintegral_congr_ae hae_lint, lintegral_const, measure_univ, mul_one]
  have hg_int : Integrable g (μ_rest.prod μ_k) := by
    refine ⟨hg_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm g).2 ?_⟩
    have h_enorm : (fun p ↦ ENNReal.ofReal ‖g p‖) = fun p ↦ ENNReal.ofReal (g p) := by
      funext p; rw [Real.norm_of_nonneg (hg_nonneg p)]
    rw [h_enorm, h_lint]
    exact ENNReal.ofReal_lt_top
  have hg_integral : ∫ p, g p ∂(μ_rest.prod μ_k) = ((N - (q + 1) : ℕ) : ℝ)⁻¹ := by
    rw [integral_prod g hg_int]
    have hae_int : (fun u ↦ ∫ v, g (u, v) ∂μ_k) =ᵐ[μ_rest] fun _ ↦ ((N - (q + 1) : ℕ) : ℝ)⁻¹ := by
      filter_upwards [h_rest_li] with u hu; exact h_inner_int u hu
    rw [integral_congr_ae hae_int, integral_const]; simp
  have hmeas_pair : AEMeasurable (fun ω ↦ (Y_rest ω, Y_k ω)) P :=
    (hY_rest_meas.prodMk hY_k_meas).aemeasurable
  have h_pull_int : Integrable (fun ω ↦ (γ k)⁻¹ * g (Y_rest ω, Y_k ω)) P :=
    ((integrable_map_measure hg_meas.aestronglyMeasurable hmeas_pair).mp
      (h_prod ▸ hg_int)).const_mul (γ k)⁻¹
  have h_pull_val :
      ∫ ω, (γ k)⁻¹ * g (Y_rest ω, Y_k ω) ∂P = (γ k * ((N - (q + 1) : ℕ) : ℝ))⁻¹ := by
    rw [integral_const_mul, ← integral_map hmeas_pair hg_meas.aestronglyMeasurable,
      h_prod, hg_integral, mul_inv]
  have hZ_li : ∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin (q + 1) ↦ fun i : Fin N ↦ Z ω i j) :=
    ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian (by omega : q + 1 ≤ N)
      hind hZ hγ
  have hae_all : ∀ᵐ ω ∂P, ∀ j : Fin (q + 1), (fun i ↦ Z ω i j) = X j ω := ae_all_iff.mpr hae
  have hae_eq :
      (fun ω ↦ (γ k)⁻¹ * g (Y_rest ω, Y_k ω)) =ᵐ[P] fun ω ↦ (((Z ω)ᴴ * Z ω)⁻¹ k k).re := by
    filter_upwards [hZ_li, hae_all] with ω hω_li hω_eq
    have hW_eq :
        zfRestSubmodule (Z ω) k =
          Submodule.span ℂ (Set.range fun r : Fin q ↦ WithLp.toLp 2 (Y_rest ω r)) := by
      rw [zfRestSubmodule_def]
      congr 1; ext x; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩; exact ⟨r, congrArg (WithLp.toLp 2) (hω_eq (k.succAbove r)).symm⟩
      · rintro ⟨r, rfl⟩; exact ⟨r, congrArg (WithLp.toLp 2) (hω_eq (k.succAbove r))⟩
    have hYk_eq : (fun i ↦ (Real.sqrt (γ k))⁻¹ • Z ω i k) = Y_k ω := by
      ext i; simp [Y_k, Complex.real_smul, ← hω_eq k]
    have hrest_li : LinearIndependent ℂ (Y_rest ω) := by
      have hsub : LinearIndependent ℂ (fun r : Fin q ↦ fun i : Fin N ↦ Z ω i (k.succAbove r)) :=
        hω_li.comp k.succAbove k.succAbove_right_injective
      simpa only [Y_rest, ← hω_eq] using hsub
    rw [inv_gram_diag_re_eq_mul_inv_norm_sq_starProjection hω_li hγ k, hW_eq, hYk_eq,
      h_inner_eq (Y_rest ω) hrest_li (Y_k ω)]
  exact ⟨h_pull_int.congr hae_eq, (integral_congr_ae hae_eq.symm).trans h_pull_val⟩

/-- When `q + 2 ≤ N`, the inverse Gram diagonal entry `(((Z ω)ᴴ * Z ω)⁻¹ k k).re` is integrable
under `P`. -/
theorem integrable_inv_gram_diag_re
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    Integrable (fun ω ↦ (((Z ω)ᴴ * Z ω)⁻¹ k k).re) P :=
  (integrable_and_integral_inv_gram_diag_re_aux hq hind hZ hγ k).1

/-- When `q + 2 ≤ N`, the expected inverse Gram diagonal entry `∫ ω, (((Z ω)ᴴ * Z ω)⁻¹ k k).re ∂P`
equals `(γ k * ((N - (q + 1) : ℕ) : ℝ))⁻¹`. -/
theorem integral_inv_gram_diag_re
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    ∫ ω, (((Z ω)ᴴ * Z ω)⁻¹ k k).re ∂P = (γ k * ((N - (q + 1) : ℕ) : ℝ))⁻¹ :=
  (integrable_and_integral_inv_gram_diag_re_aux hq hind hZ hγ k).2

/-- When `q + 2 ≤ N`, the squared Euclidean norm `∑ i : Fin N, ‖zfCombVec (Z ω) γ k i‖ ^ 2` is
integrable under `P`. -/
theorem integrable_norm_sq_zfCombVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    Integrable (fun ω ↦ ∑ i : Fin N, ‖zfCombVec (Z ω) γ k i‖ ^ 2) P := by
  have hint := (integrable_inv_gram_diag_re hq hind hZ hγ k).const_mul ((γ k) ^ 2)
  refine hint.congr ?_
  filter_upwards [ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian
    (by omega : q + 1 ≤ N) hind hZ hγ] with ω hω
  exact (sum_norm_sq_zfCombVec hω γ k).symm

/-- When `q + 2 ≤ N`, the expected squared Euclidean norm of the zero-forcing combining vector
`∫ ω, ∑ i : Fin N, ‖zfCombVec (Z ω) γ k i‖ ^ 2 ∂P` equals `γ k / ((N - (q + 1) : ℕ) : ℝ)`. -/
theorem integral_norm_sq_zfCombVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j) (k : Fin (q + 1)) :
    ∫ ω, ∑ i : Fin N, ‖zfCombVec (Z ω) γ k i‖ ^ 2 ∂P = γ k / ((N - (q + 1) : ℕ) : ℝ) := by
  have hae :
      (fun ω ↦ ∑ i : Fin N, ‖zfCombVec (Z ω) γ k i‖ ^ 2) =ᵐ[P]
        fun ω ↦ (γ k) ^ 2 * (((Z ω)ᴴ * Z ω)⁻¹ k k).re := by
    filter_upwards [ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian
      (by omega : q + 1 ≤ N) hind hZ hγ] with ω hω
    exact sum_norm_sq_zfCombVec hω γ k
  rw [integral_congr_ae hae, integral_const_mul, integral_inv_gram_diag_re hq hind hZ hγ k]
  have hγ_ne : γ k ≠ 0 := (hγ k).ne'
  field_simp [hγ_ne]

private lemma integrable_and_integral_norm_sq_inner_zfCombVec_indep_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    {E : Ω → Fin N → ℂ} {vE : ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j)
    (hE : HasLaw E (isotropicComplexGaussian (Fin N) vE) P) (hvE : 0 ≤ vE)
    (hZE : IndepFun Z E P) (k : Fin (q + 1)) :
    Integrable (fun ω ↦ ‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2) P ∧
      ∫ ω, ‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2 ∂P =
        vE * γ k / ((N - (q + 1) : ℕ) : ℝ) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Z' : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ :=
    Matrix.of fun ω i j ↦ (hZ j).aemeasurable.mk (fun ω i ↦ Z ω i j) ω i
  let E' : Ω → Fin N → ℂ := hE.aemeasurable.mk E
  have hZ'_meas : Measurable Z' :=
    Measurable.of_eval_matrix Z' fun i j ↦
      (measurable_pi_apply i).comp (hZ j).aemeasurable.measurable_mk
  have hE'_meas : Measurable E' := hE.aemeasurable.measurable_mk
  have hae_col : ∀ j : Fin (q + 1), (fun ω i ↦ Z ω i j) =ᵐ[P] fun ω i ↦ Z' ω i j :=
    fun j ↦ (hZ j).aemeasurable.ae_eq_mk
  have hae_Z : Z =ᵐ[P] Z' := by
    filter_upwards [ae_all_iff.mpr hae_col] with ω hω
    ext i j; exact congrFun (hω j) i
  have hae_E : E =ᵐ[P] E' := hE.aemeasurable.ae_eq_mk
  have hind' : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z' ω i j) P := hind.congr hae_col
  have hZ' : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z' ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P :=
    fun j ↦ (hZ j).congr (hae_col j).symm
  have hE' : HasLaw E' (isotropicComplexGaussian (Fin N) vE) P := hE.congr hae_E.symm
  have hZE' : IndepFun Z' E' P := hZE.congr hae_Z hae_E
  let μZ : Measure (Matrix (Fin N) (Fin (q + 1)) ℂ) := P.map Z'
  let μE : Measure (Fin N → ℂ) := isotropicComplexGaussian (Fin N) vE
  have h_prod : P.map (fun ω ↦ (Z' ω, E' ω)) = μZ.prod μE :=
    (hZE'.map_prod_eq_prod_map_map hZ'_meas.aemeasurable hE'_meas.aemeasurable).trans
      (by rw [hE'.map_eq])
  let Φ : Matrix (Fin N) (Fin (q + 1)) ℂ × (Fin N → ℂ) → ℝ :=
    fun p ↦ ‖∑ i : Fin N, star (zfCombVec p.1 γ k i) * p.2 i‖ ^ 2
  have hΦ_meas : Measurable Φ :=
    Measurable.pow_const (continuous_norm.measurable.comp <|
      Finset.measurable_sum Finset.univ fun i _ ↦
        (continuous_star.measurable.comp
          ((measurable_zfCombVec γ k i).comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd)) 2
  have hΦ_nonneg : ∀ p, 0 ≤ Φ p := fun p ↦ sq_nonneg _
  have hmeas_norm := measurable_sum_norm_sq_zfCombVec (N := N) γ k
  have hZ_norm_int : Integrable (fun A : Matrix (Fin N) (Fin (q + 1)) ℂ ↦
      ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2) μZ :=
    (integrable_map_measure hmeas_norm.aestronglyMeasurable hZ'_meas.aemeasurable).2
      (integrable_norm_sq_zfCombVec hq hind' hZ' hγ k)
  have hZ_norm_val :
      ∫ A : Matrix (Fin N) (Fin (q + 1)) ℂ, (∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2) ∂μZ =
        γ k / ((N - (q + 1) : ℕ) : ℝ) := by
    rw [integral_map hZ'_meas.aemeasurable hmeas_norm.aestronglyMeasurable]
    exact integral_norm_sq_zfCombVec hq hind' hZ' hγ k
  have h_lint :
      ∫⁻ p, ENNReal.ofReal (Φ p) ∂(μZ.prod μE) =
        ENNReal.ofReal (vE * (γ k / ((N - (q + 1) : ℕ) : ℝ))) := by
    rw [lintegral_prod _ hΦ_meas.ennreal_ofReal.aemeasurable]
    have h_inner (A : Matrix (Fin N) (Fin (q + 1)) ℂ) :
        ∫⁻ e, ENNReal.ofReal (Φ (A, e)) ∂μE =
          ENNReal.ofReal (vE * ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_sq_star_dotProduct_isotropicComplexGaussian vE (zfCombVec A γ k))
        (ae_of_all _ fun e ↦ hΦ_nonneg (A, e)),
        integral_norm_sq_star_dotProduct_isotropicComplexGaussian hvE (zfCombVec A γ k)]
    simp_rw [h_inner]
    have h_nonneg_Z : ∀ᵐ A ∂μZ, 0 ≤ vE * ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 :=
      ae_of_all _ fun A ↦ mul_nonneg hvE (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ_norm_int.const_mul vE) h_nonneg_Z,
      integral_const_mul, hZ_norm_val]
  have hΦ_int : Integrable Φ (μZ.prod μE) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Φ).2 ?_⟩
    have h_enorm : (fun p ↦ ENNReal.ofReal ‖Φ p‖) = fun p ↦ ENNReal.ofReal (Φ p) := by
      funext p; rw [Real.norm_of_nonneg (hΦ_nonneg p)]
    rw [h_enorm, h_lint]
    exact ENNReal.ofReal_lt_top
  have hΦ_val : ∫ p, Φ p ∂(μZ.prod μE) = vE * γ k / ((N - (q + 1) : ℕ) : ℝ) := by
    have h_inner_val (A : Matrix (Fin N) (Fin (q + 1)) ℂ) :
        ∫ e, Φ (A, e) ∂μE = vE * ∑ i : Fin N, ‖zfCombVec A γ k i‖ ^ 2 :=
      integral_norm_sq_star_dotProduct_isotropicComplexGaussian hvE (zfCombVec A γ k)
    rw [integral_prod Φ hΦ_int]
    simp_rw [h_inner_val]
    rw [integral_const_mul, hZ_norm_val, mul_div_assoc']
  have hmeas_pair : AEMeasurable (fun ω ↦ (Z' ω, E' ω)) P :=
    (hZ'_meas.prodMk hE'_meas).aemeasurable
  have hP'_int : Integrable (fun ω ↦ Φ (Z' ω, E' ω)) P :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable hmeas_pair).mp (h_prod ▸ hΦ_int)
  have hP'_val : ∫ ω, Φ (Z' ω, E' ω) ∂P = vE * γ k / ((N - (q + 1) : ℕ) : ℝ) := by
    rw [← integral_map hmeas_pair hΦ_meas.aestronglyMeasurable, h_prod, hΦ_val]
  have hae_Φ : (fun ω ↦ Φ (Z' ω, E' ω)) =ᵐ[P]
      fun ω ↦ ‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2 := by
    filter_upwards [hae_Z, hae_E] with ω hωZ hωE
    dsimp only [Φ]; rw [hωZ, hωE]
  exact ⟨hP'_int.congr hae_Φ, (integral_congr_ae hae_Φ.symm).trans hP'_val⟩

/-- When `q + 2 ≤ N`, `0 ≤ vE`, and `E ~ isotropicComplexGaussian (Fin N) vE` is independent of `Z`,
the squared inner product `‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2` is
integrable under `P`. -/
theorem integrable_norm_sq_inner_zfCombVec_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    {E : Ω → Fin N → ℂ} {vE : ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j)
    (hE : HasLaw E (isotropicComplexGaussian (Fin N) vE) P) (hvE : 0 ≤ vE)
    (hZE : IndepFun Z E P) (k : Fin (q + 1)) :
    Integrable (fun ω ↦ ‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2) P :=
  (integrable_and_integral_norm_sq_inner_zfCombVec_indep_aux hq hind hZ hγ hE hvE hZE k).1

/-- When `q + 2 ≤ N`, `0 ≤ vE`, and `E ~ isotropicComplexGaussian (Fin N) vE` is independent of
`Z`, the expected squared modulus of the inner product
`∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i` equals
`vE * γ k / ((N - (q + 1) : ℕ) : ℝ)`. -/
theorem integral_norm_sq_inner_zfCombVec_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N q : ℕ} (hq : q + 2 ≤ N)
    {Z : Ω → Matrix (Fin N) (Fin (q + 1)) ℂ} {γ : Fin (q + 1) → ℝ}
    {E : Ω → Fin N → ℂ} {vE : ℝ}
    (hind : iIndepFun (fun j : Fin (q + 1) ↦ fun ω i ↦ Z ω i j) P)
    (hZ : ∀ j : Fin (q + 1),
      HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin N) (γ j)) P)
    (hγ : ∀ j : Fin (q + 1), 0 < γ j)
    (hE : HasLaw E (isotropicComplexGaussian (Fin N) vE) P) (hvE : 0 ≤ vE)
    (hZE : IndepFun Z E P) (k : Fin (q + 1)) :
    ∫ ω, ‖∑ i : Fin N, star (zfCombVec (Z ω) γ k i) * E ω i‖ ^ 2 ∂P =
      vE * γ k / ((N - (q + 1) : ℕ) : ℝ) :=
  (integrable_and_integral_norm_sq_inner_zfCombVec_indep_aux hq hind hZ hγ hE hvE hZE k).2

/-! ### 4. Low-dimensional non-vacuity witnesses -/

/-- Deterministic non-vacuity witness on `Fin 3 × Fin 2`: a non-orthogonal channel matrix `A` with
linearly independent columns and unequal power weights `![2, 3]` satisfies Gram positive
definiteness, biorthogonality, and exact inverse-Gram / orthogonal-projection identities. -/
private theorem exists_fin_three_two_zfCombVec_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℂ) (γ : Fin 2 → ℝ),
      LinearIndependent ℂ (fun j : Fin 2 ↦ fun i : Fin 3 ↦ A i j) ∧
      (Aᴴ * A).PosDef ∧
      (star (zfCombVec A γ 0) ⬝ᵥ fun i ↦ A i 0) = (2 : ℂ) ∧
      (star (zfCombVec A γ 0) ⬝ᵥ fun i ↦ A i 1) = 0 ∧
      (∑ i : Fin 3, ‖zfCombVec A γ 0 i‖ ^ 2) = 8 / 3 ∧
      (((Aᴴ * A)⁻¹) 0 0).re = 2 / 3 := by
  let A : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 1, 1; 0, 1]
  let γ : Fin 2 → ℝ := ![2, 3]
  have hA : LinearIndependent ℂ (fun j : Fin 2 ↦ fun i : Fin 3 ↦ A i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply, mul_one, mul_zero, add_zero] at h0 h2
    intro j
    fin_cases j
    · simpa using h0
    · simpa using h2
  have hPos : (Aᴴ * A).PosDef := posDef_conjTranspose_mul_self_of_linearIndependent hA
  have hGram : Aᴴ * A = !![(2 : ℂ), 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hDet : (!![(2 : ℂ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ).det = 3 := by
    rw [Matrix.det_fin_two]; norm_num
  have hInv00 : ((Aᴴ * A)⁻¹) 0 0 = (2 / 3 : ℂ) := by
    rw [Matrix.inv_def, hGram, hDet, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
      Ring.inverse_eq_inv']
    norm_num
  have hNormSq := sum_norm_sq_zfCombVec hA γ 0
  rw [hInv00] at hNormSq
  have hNormSqVal : (∑ i : Fin 3, ‖zfCombVec A γ 0 i‖ ^ 2) = 8 / 3 := by
    rw [hNormSq]; norm_num [γ]
  have hInvRe : (((Aᴴ * A)⁻¹) 0 0).re = 2 / 3 := by rw [hInv00]; norm_num
  exact ⟨A, γ, hA, hPos, dotProduct_star_zfCombVec_self hA γ 0,
    dotProduct_star_zfCombVec_of_ne hA γ (by decide), hNormSqVal, hInvRe⟩

private def zfWitnessMeasures : Fin 3 → Measure (Fin 3 → ℂ) :=
  ![isotropicComplexGaussian (Fin 3) 2,
    isotropicComplexGaussian (Fin 3) 3,
    isotropicComplexGaussian (Fin 3) 5]

private instance (i : Fin 3) : IsProbabilityMeasure (zfWitnessMeasures i) := by
  fin_cases i <;> exact isProbabilityMeasure_isotropicComplexGaussian _ _

/-- Probabilistic non-vacuity witness on `Fin 3 × Fin 2`: an independent `3 × 2` proper complex
Gaussian channel matrix `Z` with column variances `![2, 3]` and an independent noise vector `E` of
variance `5` satisfy almost-sure full column rank, Gram positive definiteness, inverse-Gram
diagonal expectation `1 / 2`, zero-forcing combining norm-squared expectation `2`, and
independent inner-product second moment `10`. -/
private theorem exists_fin_three_two_zf_moment_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Ω → Matrix (Fin 3) (Fin 2) ℂ) (E : Ω → Fin 3 → ℂ),
      IsProbabilityMeasure P ∧
      iIndepFun (fun j : Fin 2 ↦ fun ω i ↦ Z ω i j) P ∧
      (∀ j : Fin 2, HasLaw (fun ω i ↦ Z ω i j) (isotropicComplexGaussian (Fin 3) (![2, 3] j)) P) ∧
      HasLaw E (isotropicComplexGaussian (Fin 3) 5) P ∧
      IndepFun Z E P ∧
      (∀ᵐ ω ∂P, LinearIndependent ℂ (fun j : Fin 2 ↦ fun i : Fin 3 ↦ Z ω i j)) ∧
      (∀ᵐ ω ∂P, ((Z ω)ᴴ * Z ω).PosDef) ∧
      ∫ ω, (((Z ω)ᴴ * Z ω)⁻¹ 0 0).re ∂P = 1 / 2 ∧
      ∫ ω, (∑ i : Fin 3, ‖zfCombVec (Z ω) ![2, 3] 0 i‖ ^ 2) ∂P = 2 ∧
      ∫ ω, ‖∑ i : Fin 3, star (zfCombVec (Z ω) ![2, 3] 0 i) * E ω i‖ ^ 2 ∂P = 10 := by
  let Ω := Fin 3 → (Fin 3 → ℂ)
  let P : Measure Ω := Measure.pi zfWitnessMeasures
  let Z : Ω → Matrix (Fin 3) (Fin 2) ℂ := fun ω ↦ Matrix.of fun i (j : Fin 2) ↦ ω j.castSucc i
  let E : Ω → Fin 3 → ℂ := fun ω ↦ ω 2
  have hind_all : iIndepFun (fun (k : Fin 3) (ω : Ω) ↦ ω k) P :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hind : iIndepFun (fun j : Fin 2 ↦ fun ω i ↦ Z ω i j) P :=
    hind_all.precomp (@Fin.castSucc_injective 2)
  have hZ : ∀ j : Fin 2,
      HasLaw (fun ω i ↦ Z ω i j)
        (isotropicComplexGaussian (Fin 3) ((![2, 3] : Fin 2 → ℝ) j)) P := by
    intro j; fin_cases j
    · exact (measurePreserving_eval zfWitnessMeasures 0).hasLaw
    · exact (measurePreserving_eval zfWitnessMeasures 1).hasLaw
  have hE : HasLaw E (isotropicComplexGaussian (Fin 3) 5) P :=
    (measurePreserving_eval zfWitnessMeasures 2).hasLaw
  have hZE : IndepFun Z E P := by
    have hdisj : Disjoint ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by simp
    have hset := hind_all.indepFun_set ({0, 1} : Set (Fin 3)) ({2} : Set (Fin 3))
      hdisj (fun k ↦ measurable_pi_apply k)
    let fZ : (∀ k : ({0, 1} : Set (Fin 3)), Fin 3 → ℂ) → Matrix (Fin 3) (Fin 2) ℂ :=
      fun z ↦ Matrix.of fun i (j : Fin 2) ↦ z ⟨j.castSucc, by fin_cases j <;> simp⟩ i
    have hfZ : Measurable fZ :=
      Measurable.of_eval_matrix fZ fun i j ↦ (measurable_pi_apply i).comp (measurable_pi_apply _)
    exact hset.comp hfZ (measurable_pi_apply ⟨2, by simp⟩)
  have hγ : ∀ j : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) j := by intro j; fin_cases j <;> norm_num
  have hLI := ae_linearIndependent_columns_of_iIndepFun_isotropicComplexGaussian
    (by decide : 2 ≤ 3) hind hZ hγ
  have hPD := ae_posDef_conjTranspose_mul_self_of_iIndepFun_isotropicComplexGaussian
    (by decide : 2 ≤ 3) hind hZ hγ
  have hInv := integral_inv_gram_diag_re (by decide : 1 + 2 ≤ 3) hind hZ hγ 0
  have hNorm := integral_norm_sq_zfCombVec (by decide : 1 + 2 ≤ 3) hind hZ hγ 0
  have hInner := integral_norm_sq_inner_zfCombVec_indep (by decide : 1 + 2 ≤ 3)
    hind hZ hγ hE (by norm_num) hZE 0
  norm_num at hInv hNorm hInner
  exact ⟨Ω, inferInstance, P, Z, E, inferInstance, hind, hZ, hE, hZE, hLI, hPD, hInv, hNorm, hInner⟩

end RandomZeroForcingMoments

end PaperLib.ProbabilityTheory
